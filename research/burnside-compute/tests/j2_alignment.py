"""Replay shared central values and bound remaining work. codex-8e3d, #861.

Run from burnside-compute with python3 -B tests/j2_alignment.py.
Requires Node for the independent central collector.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
import json
from pathlib import Path
import subprocess

from j2_bridge_cost import catalogue, LEE
from j2_contacts import J, ROOTS, inv
from j2_guide import LEFT, CASES
from balanced_audit import vc

HERE = Path(__file__).parent
if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def collect(words):
    source = (HERE.resolve().parents[1] / "burnside-joint/code/Central.mjs").as_uri()
    js = f"""import {{coords}} from {json.dumps(source)}
console.log(JSON.stringify(JSON.parse(process.argv[1]).map(coords)))"""
    to_xy = str.maketrans("abAB", "xyXY")
    raw = subprocess.check_output(["node", "--input-type=module", "-e", js,
                                   json.dumps([w.translate(to_xy) for w in words])], text=True)
    return json.loads(raw.splitlines()[-1])


def target_cost(x, y, goal, table):
    """Minimum total number of light moves reaching the same low slots,
    with high slots prescribed, ignoring contact and length constraints."""
    def arms(z):
        for r, base, _ in table:
            low = tuple((a+b) % 5 for a, b in zip(z[:13], r))
            high_cost = sum(LEE[(goal[i]-z[i]-r[i]) % 5] for i in range(13, 23))
            yield low, base + high_cost

    def gap(a, b):
        return sum(LEE[(s-t) % 5] for s, t in zip(a, b))

    left, right = list(arms(x)), list(arms(y))
    best = min(c+d+gap(a, b) for a, c in left for b, d in right)
    costs = [min(c+gap(a, goal[:13]) for a, c in arm) for arm in (left, right)]
    assert sum(costs) == best
    return costs


# Degree-four Magnus expansion over F5. The positive edge (u,i) goes
# from u to u*(1+X_i). Store signed multiplicities, including repeats.
BASIS = ["".join(w) for k in range(5) for w in product("ab", repeat=k)]
SPLITS = [[(BASIS.index(w[:i]), BASIS.index(w[i:])) for i in range(len(w)+1)]
          for w in BASIS]
ONE = (1,) + (0,)*(len(BASIS)-1)


def mul(a, b):
    return tuple(sum(a[i]*b[j] for i, j in terms) % 5 for terms in SPLITS)


@lru_cache(None)
def inverse(u):
    r = [1]
    for terms in SPLITS[1:]:
        r.append(-sum(u[i]*r[j] for i, j in terms[1:]) % 5)
    result = tuple(r)
    assert mul(u, result) == ONE == mul(result, u)
    return result


@lru_cache(None)
def chain(w):
    edges = Counter()
    u = ONE
    for letter in w:
        c = letter.lower()
        g = tuple(int(s in ("", c)) for s in BASIS)
        if c == letter:
            edges[u, c] += 1
            u = mul(u, g)
        else:
            u = mul(u, inverse(g))
            edges[u, c] -= 1
    assert u == ONE
    return [(u, c, n) for (u, c), n in edges.items() if n]


def bridge(a, b):
    # At translate s, the edge at v on the right can cancel one at u
    # on the left exactly when s = u v^{-1}, with matching label and sign.
    x, y = chain(a), chain(b)
    overlap = Counter()
    for u, c, n in x:
        for v, d, m in y:
            if c == d and n*m > 0:
                overlap[mul(u, inverse(v))] += min(abs(n), abs(m))
    return sum(abs(n) for _, _, n in x+y) - 2*max(overlap.values(), default=0)


def replay(w, path, cap):
    cur = vc.canon_cyc(w)
    for k, root in path:
        assert root in ROOTS and 0 <= k < len(cur)
        rot = cur[k:] + cur[:k]
        assert rot.startswith(root[:1 if len(root) < 3 else 2])
        fifth = root*5
        assert rot[-1] != root[-1] or rot.startswith(fifth) or fifth.startswith(rot)
        cur = vc.canon_cyc(inv(root)*5 + rot)
        assert len(cur) <= cap
    return cur


def main():
    seeds = [J] + [case[0] for case in CASES]
    assert collect(seeds) == [LEFT] + [case[1] for case in CASES]
    table = list(catalogue())
    for (_, right, goal), expected in zip(CASES, [[10, 10], [13, 14]]):
        assert target_cost(list(map(int, LEFT)), list(map(int, right)),
                           list(map(int, goal)), table) == expected
        print(goal, "central model optimum with high slots fixed", expected)

    labels, words, gaps = [], [], []
    for line in (HERE / "j2_aligned.jsonl").read_text().splitlines():
        p = json.loads(line)
        assert p["Y"] == 1 and p["guide"] == CASES[0][2]
        assert (p["layers"], p["beam"], p["cap"]) == (26, 32, 234)
        paths = p["paths"]
        assert len(paths) == 2 and max(map(len, paths)) <= p["layers"] and sum(map(len, paths)) >= 42
        a, b = [replay(w, path, p["cap"]) for w, path in zip(seeds, paths)]
        assert a != b
        words.extend([a, b])
        labels.append(p["z"])
        gaps.append(bridge(a, b))
    assert collect(words) == [z for z in labels for _ in range(2)]
    assert len(set(labels)) == len(labels) == 13
    assert all(z[13:23] == CASES[0][2][13:] for z in labels)
    assert sum(z[:23] == CASES[0][2] for z in labels) == 1
    assert gaps == [352, 371, 361, 360, 362, 351, 353, 358, 365, 365, 360, 359, 367]
    assert all(14*25 < d <= 15*25 for d in gaps)
    print(len(labels), "distinct aligned pairs, minimum edge distances", gaps)
    print("lower bounds on additional factors", [(d+24)//25 for d in gaps])


if __name__ == "__main__":
    main()
