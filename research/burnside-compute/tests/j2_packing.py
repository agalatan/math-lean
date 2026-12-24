"""Bounds from incompatible signed edges. codex-8e3d, #903.

Run python3 -B tests/j2_packing.py with NumPy. See docs/EdgePacking.md.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
import json

import numpy as np

import j2_alignment as m
from j2_contacts import J, P, Q, ROOTS, key, inv, cyclic_reduce
from test_balanced import J1, RHO

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

# Keep the nonempty sorted monomials through degree four. These are closed
# under nonempty substrings. Equality in the full group implies equality of
# this key, which is all we need (extra conflicts can only weaken a bound).
MON = [w for w in m.BASIS if w and "ba" not in w]
KEEP = [MON.index(w) for w in ("a", "b", "ab", "aab", "abb", "aaab", "aabb", "abbb")]
CUTS = [[(MON.index(w[:i]), MON.index(w[i:])) for i in range(1, len(w))]
        for w in MON]
SIZE = 5**len(KEEP)


def chart(u):
    return tuple(u[m.BASIS.index(w)] for w in MON)


def array(rows):
    return np.asarray(rows, dtype=np.int32).reshape(-1, len(MON)).T


def mul(x, y):
    return [(x[k] + y[k] + sum(x[i]*y[j] for i, j in terms)) % 5
            for k, terms in enumerate(CUTS)]


def code(x):
    return sum(x[k] * 5**i for i, k in enumerate(KEEP))


def catalogue():
    # Include the diagonal. Coincident edges across arms cost only once.
    data = {(c, d): set() for c, d in product("abAB", repeat=2)}
    for r in sorted(set(map(key, ROOTS))):
        walk = m.chain(r*5)
        assert all(abs(n) == 1 for _, _, n in walk)
        edges = [(u, c if n > 0 else c.upper()) for u, c, n in walk]
        for (u, c), (v, d) in product(edges, repeat=2):
            data[c, d].add(chart(m.mul(m.inverse(u), v)))
    return {k: array(sorted(v)) for k, v in data.items()}


OFFSETS = catalogue()
LABEL = "abAB".index
CONFLICT = np.zeros(16*SIZE, dtype=bool)
for (c, d), z in OFFSETS.items():
    CONFLICT[(4*LABEL(c)+LABEL(d))*SIZE + code(z)] = True


def greedy(graph):
    # A deterministic independent set on the signed support.
    active = np.ones(len(graph), dtype=bool)
    result = []
    while active.any():
        i = int(np.argmin(np.where(active, graph[:, active].sum(axis=1), len(graph)+1)))
        result.append(i)
        active[graph[i]] = False
    assert graph[np.ix_(result, result)].sum() == len(result)
    return result


@lru_cache(None)
def arm(word, sign):
    edges = m.chain(word)
    x = array([chart(u) for u, _, _ in edges])
    xi = array([chart(m.inverse(u)) for u, _, _ in edges])
    t = np.array([LABEL(c if n*sign > 0 else c.upper()) for _, c, n in edges], dtype=np.int32)
    pairs = code(mul(xi[:, :, None], x[:, None, :]))
    graph = CONFLICT[(4*t[:, None]+t[None, :])*SIZE + pairs]
    assert graph.diagonal().all() and np.array_equal(graph, graph.T)
    choices = []
    for order in (np.arange(len(t)), np.argsort(code(x), kind="stable")):
        for idx in (order, order[::-1]):
            pick = idx[greedy(graph[np.ix_(idx, idx)])]
            choices.append([pick[t[pick] == i] for i in range(4)])
    return x, xi, t, choices


@lru_cache(None)
def bound(a, b):
    # For each shift debit one per selected edge at risk of cancellation,
    # and one per possible cross-arm conflict. Take the best packing at
    # each shift *before* taking the worst shift.
    u, _, left, packs = arm(a, 1)
    _, vi, right, other = arm(b, -1)
    best = np.zeros(SIZE, dtype=np.int64)
    for sel, opp in zip(packs, other):
        loss = np.zeros_like(best)
        for (c, d), z in OFFSETS.items():
            i, j = LABEL(c), LABEL(d)
            x, yi = u[:, sel[i]], vi[:, opp[j]]
            if c == d.swapcase():
                # Test selected against FULL opposite support in both directions.
                for p, q in ((x, vi[:, right == j]), (u[:, left == i], yi)):
                    np.add.at(loss, code(mul(p[:, :, None], q[:, None, :])), 1)
            if x.size and yi.size:
                # u^-1 s v = z, hence s = u z v^-1.
                xz = np.asarray(mul(x[:, :, None], z[:, None, :])).reshape(len(MON), -1)
                np.add.at(loss, code(mul(xz[:, :, None], yi[:, None, :])), 1)
        count = sum(map(len, sel + opp))
        np.maximum(best, count-loss, out=best)
    return int(best.min())


def controls():
    assert sum(v.shape[1] for v in OFFSETS.values()) == 4948
    # Recheck the conflict table on all spellings, including proper powers.
    words = ["".join(w) for k in range(1, 6) for w in product("abAB", repeat=k)]
    roots = {w for w in words if cyclic_reduce(w) == w}
    assert ROOTS <= roots and len(roots) == 372
    for r in sorted(roots):
        x, xi, _, choices = arm(r*5, 1)
        assert all(sum(map(len, pick)) == 1 for pick in choices)
        # Compare our truncated product with the independent full 31 coefficients.
        edges = m.chain(r*5)
        for i, (u, _, _) in enumerate(edges):
            assert tuple(mul(xi[:, i], x[:, 0])) == chart(m.mul(m.inverse(u), edges[0][0]))
    assert bound("", "") == 0
    assert bound("aa"*5, "") == 1
    assert bound(J, J) == bound(J, J[9:]+J[:9]) == 0
    # Arbitrary conjugation plus a repeated root or two different cells.
    v = "abAABab"
    w = v + Q + inv(v)
    assert bound(w, Q) == 0
    assert bound(w + "abab"*5, Q) <= 1
    assert bound("aaB"*5 + w + "abAbb"*5, Q) <= 2
    # Balanced.md gives a verified upper bound of 18 + 12 turns.
    assert bound(J1, RHO) == 16
    assert bound(J, P) == bound(J, Q) == 18
    print("372 roots, 4948 signed offsets, J1 control 16, signed J2 starts 18 and 18")


def aligned(depth):
    rows = (m.HERE / "j2_aligned.jsonl").read_text().splitlines()
    assert len(rows) == 13
    for line in rows:
        p = json.loads(line)
        assert p["Y"] == 1 and p["layers"] == 26 and p["cap"] == 234
        assert len(p["paths"]) == 2 and all(14 <= len(path) <= 26 for path in p["paths"])
        assert 42 <= sum(map(len, p["paths"])) <= 50
        yield tuple(m.replay(w, path[:depth], p["cap"]) for w, path in zip((J, P), p["paths"]))


def balanced(name, right):
    rows = [json.loads(line) for line in (m.HERE / (name+".jsonl")).read_text().splitlines()]
    arms = {"A": [], "B": []}
    for r in rows:
        label = r["arm"]
        sec = m.vc.parse_stream(r["turns"].splitlines())[3]["PATH " + label]
        start, end, _, _ = m.vc.replay_cyclic_chain(sec["start"], sec["cyc_turns"], 5)
        assert start == m.vc.canon_cyc(J if label == "A" else right)
        assert end == r["word"]
        arms[label].append(end)
    return product(arms["A"], arms["B"])


def main():
    controls()
    final = list(aligned(26))
    assert len(set(final)) == 13
    end = [bound(*pair) for pair in final]
    assert end == [29, 29, 30, 29, 29, 28, 30, 28, 30, 30, 30, 29, 30]
    print("aligned end", end)

    for depth, distinct, excluded in ((13, 4, 1), (14, 7, 13)):
        pairs = list(aligned(depth))
        assert len(set(pairs)) == distinct
        costs = [bound(*pair) for pair in pairs]
        remaining = 52 - 2*depth
        assert sum(c > remaining for c in costs) == excluded
        print("prefix per arm", depth, "remaining", remaining, "bounds", costs)

    for name, right, expected in (("full1", P, {27: 5, 28: 16, 29: 14}),
                                  ("full2", Q, {30: 5, 31: 12, 32: 11, 33: 7, 34: 1})):
        counts = Counter(bound(*pair) for pair in balanced(name, right))
        assert counts == expected
        print(name, "lower bound frequencies", sorted(counts.items()))


if __name__ == "__main__":
    main()
