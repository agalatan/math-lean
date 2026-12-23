#!/usr/bin/env python3
"""Integer replay for ten short types and all 50 filling families."""
from collections import defaultdict
from contextlib import redirect_stdout
from functools import lru_cache
from io import StringIO
from itertools import product, combinations
from pathlib import Path
from runpy import run_path
import sys
import numpy as np

if not __debug__:
    raise RuntimeError("assertions required")
base = Path(sys.argv[1]) / "research/burnside-5/code/shear"
with redirect_stdout(StringIO()):
    s = run_path(str(base / "adian-joint-turns.py"))
    b = run_path(str(base / "adian-endpoints.py"))
A, rev, shift, canonical = (s[k] for k in ("A", "rev", "shift", "canonical"))
edges = sorted(b["edges"])
ts = b["turns"]
R = range(1, 5)
types = set(map(s["digits"], "1114 1124 1141 1142 1241 1242 1421 2124 2223 2232".split()))
all_types = {canonical(p) for p in product(R, repeat=4) if p[:2] != p[2:]}
assert len(all_types) == 60 and len(types) == 10 and types <= all_types
PP = [p for p in s["P"] if len(p) == 2 or canonical(p) in types]
assert len(PP) == 56 and set(PP) == {shift(p) for p in PP} == {rev(p) for p in PP}
assert len({p for p in PP if len(p) == 2}) == 16
assert (1, 2, 4, 2) in types and (1, 1, 4, 4) not in types
data = Path(__file__).with_name("Angles.txt").read_text().splitlines()
assert len(data) == 234 and len(edges) == 100
K = int(data[0])
assert K == 64000
W = dict(zip(edges, map(int, data[1].split()), strict=True))
H = {}
for r, (t, i) in enumerate(product((0, 1), edges)):
    H.update({(i, p, t): v for p, v in zip(PP, map(int, data[r + 2].split()), strict=True)})
changes = {}
for line in data[202:]:
    w, j, l = line.split()
    p = s["digits"](w)
    assert int(j) in R and int(l) in R and int(j) != p[0] and int(l) != p[3]
    changes[p] = {0: [int(j)], 3: [int(l)]}
missing = all_types - types
assert set(changes) == {p for p in missing if p[0] != p[2] and p[1] != p[3]}
assert len(changes) == 32
for p in changes:
    assert changes[p][0][0] != p[2] and changes[p][3][0] != p[1]
assert (
    max(map(abs, W.values())) <= 9 * K and min(H.values()) >= -20 * K and max(H.values()) <= 16 * K
)
assert min(A.values()) >= -20 and max(A.values()) <= 18
print("S128/S147 replays passed. Phases", len(PP), "CS charges", len(H), "scale", K)


def low(d):
    h = dict.fromkeys(ts, 0)
    for _ in range(500):
        r = {
            (i, t): min(0, W[i] - d + min([0] + [h[j, 1 - t] for j in turns.values()]))
            for (i, t), turns in ts.items()
        }
        if r == h:
            return min(h.values())
        h = r
    raise AssertionError("no potential")


free = low(0)
assert free >= -119 * K // 10
print("open lower bound", free, "adjusted by 2/5", low(2 * K // 5))


@lru_cache(None)
def CP(i, j, t):
    assert i != j
    a, b = ts[i, t], ts[j, t]
    return W[i] + W[j] + max([0] + [CP(a[d], b[d], 1 - t) for d in a.keys() & b.keys()])


high = max(CP(i, j, t) for i, j in combinations(edges, 2) for t in (0, 1))
assert high <= 20 * K
paths = 0
for (i, p, t), start in H.items():
    cost = 0
    for _ in range(1000):
        cost += W[i] + K * (12 // len(p))
        p, t = shift(p), 1 - t
        assert cost <= start + H[i, rev(p), t], (i, p, t, cost, start, H[i, rev(p), t])
        paths += 1
        if p[0] not in ts[i, t]:
            break
        i = ts[i, t][p[0]]
    else:
        raise AssertionError("unterminated overlap")
print("max CC sum", high, "CS paths", paths)

# Mixed junctions. Pure periodic vertices and SS arcs follow by restriction from S147.
Q = {d: [p for p in PP if p[0] == d] for d in range(5)}
T = defaultdict(list)
for (i, t), turns in ts.items():
    for d, k in turns.items():
        T[t, d].append((i, k))


@lru_cache(None)
def boundary(p, q, d):
    # p and q point away on the two arms. For two opposite core corners,
    # their charge sum at this corner is capped at 30.
    ans = 30
    if (q[0] - p[0]) % 5 == d:
        ans = min(ans, 30 - A[rev(p), rev(q)])
    for r in Q[(q[0] - p[0] - d) % 5]:
        if q != r and r != rev(p):
            ans = min(ans, 60 - A[rev(q), rev(r)] - A[r, rev(p)])
    return ans * K


for (i, t), turns in ts.items():
    for d, k in turns.items():
        for p in PP:
            val = H[i, p, t]
            for q in PP:
                assert val + H[k, q, t] <= boundary(p, q, d)
            for j, l in T[t, (p[0] + d) % 5]:
                if k != l:
                    assert 2 * (val + H[j, rev(p), t]) + CP(k, l, 1 - t) <= 60 * K
assert 10 + 16 + 16 + 18 == 60
print("mixed junctions passed")


def test():
    # Build lower bound on budget at junction between consecutive L-visible edges.
    N = len(PP) + 100

    q = np.array([W[i] for i in edges] + [K * (12 // len(p)) for p in PP], dtype=np.int64)
    mats = {}
    for t in (0, 1):
        m = np.full((5, N, N), 36 * K, dtype=np.int64)
        prev = []
        nxt = []
        for i, k in enumerate(edges):
            for d, j in ts[k, t].items():
                prev.append((i, d, j, None))
                nxt.append((i, -d % 5, j, None))
                m[d, i, edges.index(j)] = 0
        for i, p in enumerate(PP, 100):
            r = shift(p)
            prev.append((i, r[0], None, r))
            nxt.append((i, p[0], None, rev(p)))
            m[r[0], i, 100 + PP.index(r)] = 0
        # A fourth-valent junction has three small corners.  The lists
        # describe each possible first and last corner in the run direction.
        before = np.array([u for u, d, a, b in prev])[:, None]
        after = np.array([u for u, d, a, b in nxt])
        outside_turn = np.array([d for u, d, a, b in prev])[:, None] + np.array(
            [d for u, d, a, b in nxt]
        )
        for j, g, k, p in prev:
            if p is None:
                # Middle core corner enters on edges[j] and leaves on k.
                first = [10 * K if b is None else H[edges[j], b, t] for u, d, a, b in prev]
                last = [10 * K if b is None else H[k, b, t] for u, d, a, b in nxt]
            else:
                # Middle periodic corner. Aligned pairs are excluded.
                def arm(z, r, v):
                    if r is None:
                        return H[z, v, t]
                    return K * A[r, v] if r != v else -100 * K

                first = [arm(a, b, rev(p)) for u, d, a, b in prev]
                last = [arm(a, b, p) for u, d, a, b in nxt]
            credit = 60 * K - np.array(first)[:, None] - np.array(last)
            np.minimum.at(m, ((outside_turn + g) % 5, before, after), credit)
        for i, d, k, p in prev:
            for j, e, l, r in nxt:
                if p and r:
                    if p == r:
                        continue
                    a = K * A[p, r]
                elif p:
                    a = H[l, p, t]
                elif r:
                    a = H[k, r, t]
                else:
                    if k == l:
                        continue
                    a = (CP(k, l, 1 - t) + 1) // 2
                g = (d + e) % 5
                m[g, i, j] = min(m[g, i, j], 30 * K - a)
        assert m.min() >= 0 and m.max() <= 36 * K
        mats[t] = m

    # A finite countdown, with 11 intervening unchanged turns after each change.
    # Check every legal starting edge, with the debit also for the first edge.
    def prove(word, ch):
        debit = q + K // 8
        h = np.tile(-debit, (4, 12, 1))
        for it in range(250):
            new = h.copy()
            for k, d in enumerate(word):
                for a in range(12):
                    y = h[(k - 1) % 4, a]
                    for e in ([d] + ch.get(k, []) if not a else [d]):
                        b = max(0, a - 1) if e == d else 11
                        offer = (y[:, None] + mats[k % 2][e]).min(axis=0) - debit
                        new[k, b] = np.minimum(new[k, b], offer)
            assert np.max(np.abs(new)) < 10**7
            if np.array_equal(new, h):
                assert int(h.min()) >= -19 * K
                return int(h.min()), it
            h = new
        raise AssertionError(word)

    result = [prove(w, changes[w]) for w in sorted(changes)]
    print(
        "spaced potentials",
        len(result),
        "worst",
        min(result)[0],
        "max iterations",
        max(n for _, n in result),
    )

    # A test axis has no defects and carries zero weight.
    from contextlib import redirect_stdout
    import io, json

    with redirect_stdout(io.StringIO()):
        words = run_path(str(Path(__file__).with_name("Cases.py")))["C"]
    words.update(dict(zip(["E+", "E-", "J1", "J2"], s["s"]["words"], strict=True)))
    words.update({"extra" + str(i): w for i, w in enumerate(s["extra"])})

    def cyclic(w):
        chain = []

        def consume(c, k):
            if chain and chain[-1][0] == c:
                k += chain.pop()[1]
            if k % 5:
                chain.append((c, k % 5))

        for a in w:
            assert a in "abAB"
            consume(a.lower(), 1 if a.islower() else -1)
        while len(chain) > 1 and chain[0][0] == chain[-1][0]:
            consume(*chain.pop(0))
        if len(chain) < 2:
            return ()
        if chain[0][0] == "b":
            chain.append(chain.pop(0))
        assert all(c == "ab"[j % 2] for j, (c, k) in enumerate(chain))
        return tuple(v for c, v in chain)

    assert words["J2"] == "aabABABaBBabAbABababABBABaBabAABabbabAbbAB"
    moves = json.loads(Path(__file__).with_name("Rotations.json").read_text())
    assert set(moves) <= set(words) and all(
        k.startswith(("signed_relator_", "changed_generators_relator_")) for k in moves
    )
    passed = []
    assert len(missing) == 50
    for p in sorted(missing):
        words["axis" + "".join(map(str, p))] = "".join("ab"[i % 2] * a for i, a in enumerate(p))
    for name, w in words.items():
        if name.startswith("power_") or name in ("U", "V", "W", "Z"):
            continue
        word = cyclic(w)
        if not word:
            print("not certified", name, "empty")
            continue
        # A recorded move rotates to a cut and replaces the first r
        # syllables of P^5 by the inverse of the unused suffix.
        raw = len(word)
        for i, p, r in moves.get(name, []):
            p = s["digits"](p)
            assert p in PP and 0 <= i < len(word) and 0 < r <= min(5 * len(p), len(word))
            w0 = word[i:] + word[:i]
            assert w0[:r] == (5 * p)[:r]

            def letter(j, v):
                return "ab"[(j + i) % 2] * v

            replacement = "".join(letter(j, 5 - (5 * p)[j]) for j in reversed(range(r, 5 * len(p))))
            tail = "".join(letter(j, w0[j]) for j in range(r, len(w0)))
            word = cyclic(replacement + tail)
            assert len(word) >= 6
        # The period is incompatible with a clean four-periodic background.
        assert len(word) <= 10000
        if name.startswith("axis"):
            assert word in missing
        else:
            assert any(a != word[j - 4] for j, a in enumerate(word))
        # One Gauss-Seidel sweep updates in place. Stability provides a potential.
        h = np.tile(-q, (len(word), 1))
        ok = False
        for it in range(120):
            changed = False
            for k, d in enumerate(word):
                offer = (h[k - 1][:, None] + mats[k % 2][d]).min(axis=0) - q
                if np.any(offer < h[k]):
                    changed = True
                    h[k] = np.minimum(h[k], offer)
                    if h[k].min() < -40 * K:
                        break
            if h.min() < -40 * K:
                break
            if not changed:
                ok = True
                break
        if not ok:
            # One distinguished boundary, treated as a whole. A jump across
            # one padded arc consumes 20 at each transition. Across two
            # or more arcs the extra 28 pays off any remaining debt.
            assert len(word) <= 100  # longer HWW example took the first test

            # For <=12 consecutive turns on a padded arc, at most one
            # differs from a period with both opposite entries unequal.
            # Ignore all restrictions on the value of the defect.
            def allowed(a):
                for i in range(-1, len(a)):
                    slots = [0] * 4
                    for j, v in enumerate(a):
                        if j == i:
                            continue
                        k = j % 4
                        if slots[k] not in (0, v) or slots[k ^ 2] == v:
                            break
                        slots[k] = v
                    else:
                        return True
                return False

            n = len(word)
            jumps = [set() for _ in word]
            for i in range(n):
                run = []
                for l in range(1, n + 1):
                    if not allowed(run[-12:]):
                        break
                    jumps[(i + l) % n].add((i - 1) % n)
                    run.append(word[(i + l) % n])
            h = np.tile(-q, (len(word), 1))
            for it in range(100):
                changed = False
                for k, d in enumerate(word):
                    offer = (h[k - 1][:, None] + mats[k % 2][d]).min(axis=0) - q
                    best = min(h[j].min() for j in jumps[k])
                    offer = np.minimum(offer, best + 40 * K - q)
                    if np.any(offer < h[k]):
                        changed = True
                        h[k] = np.minimum(h[k], offer)
                        if h[k].min() < -58 * K:
                            break
                if h.min() < -58 * K:
                    break
                if not changed:
                    ok = True
                    break
        if ok:
            passed.append(name)
        print(
            "certified" if ok else "not certified", name, raw, len(word), int(h.min()), flush=True
        )
    assert {"J1", "J2", "g34x"} <= set(passed)
    assert sum(n.startswith("axis") for n in passed) == 50
    assert sum(n.startswith("signed_relator_") for n in passed) == 89
    assert len(passed) == 241
    assert sum(n.startswith("changed_generators_relator_") for n in passed) == 89
    print(
        "Totals",
        len(passed),
        "signed",
        sum(n.startswith("signed_relator_") for n in passed),
        "changed",
        sum(n.startswith("changed_generators_relator_") for n in passed),
    )


test()
print("All integer angle and run inequalities passed.")
