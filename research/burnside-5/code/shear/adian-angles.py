# codex-8e3d, #648. Endpoint and path checks.
from collections import deque
from itertools import product, combinations
from pathlib import Path
from runpy import run_path
from functools import lru_cache

R = range(1, 5)


def shift(p, k=1):
    return p[k % len(p) :] + p[: k % len(p)]


@lru_cache(None)
def rev(p):
    return tuple(5 - p[-i] for i in range(len(p)))


def flip(p, a, b):
    return tuple(t * (b if i % 2 else a) % 5 for i, t in enumerate(p))


def norm(p, q):
    return min(
        tuple(sorted((flip(p, a, b), flip(q, a, b))))
        for a, b in product([1, -1], repeat=2)
    )


def short(p):
    a, b, c, d = p
    return sum(min(t, 5 - t) for t in p) <= 5 and ((a + c == 5) != (b + d == 5))


def family(p):
    return min(
        flip(shift(r, i), a, b)
        for r in (p, rev(p))
        for i in range(len(p))
        for a, b in product([1, -1], repeat=2)
    )


allowed = {"1114", "1124", "1134"}
P = [
    p
    for n in (2, 4)
    for p in product(R, repeat=n)
    if n == 2 or "".join(map(str, family(p))) in allowed
]
assert len(P) == 56
assert set(P) == set(product(R, repeat=2)) | {
    p for p in product(R, repeat=4) if short(p)
}
assert set(P) == {rev(p) for p in P} == {shift(p) for p in P}
weights = dict(
    zip(
        sorted({norm(p, q) for p, q in combinations(P, 2)}),
        map(
            int,
            """
9 9 9 0 0 0 0 0 0 0 0 0 0 -9 -9 -9 0 0 0 12 9
9 6 0 0 -9 -3 12 9 9 12 6 0 -3 -3 12 18 18 18 9 9 9
12 18 12 12 12 12 6 -6 12 12 15 -3 -3 0 0 3 3 -3 3 3 3
-3 -3 -3 0 0 0 3 -3 -3 9 12 6 3 -3 -9 -12 6 9 12 6 9
9 9 12 6 9 9 15 6 6 6 15 15 15 15 15 18 18 15 3 12 12
12 0 3 3 -3 3 6 3 -3 -6 -3 0 0 6 -6 -3 9 6 0 9 -3
-6 -12 -6 9 12 6 9 9 9 12 -12 9 12 9 12 6 9 15 15 0 15
18 -12 3 -9 12 12 9 9 3 3 3 -3 -3 3 -9 0 -3 -3 -9 9 0
6 9 3 -3 -12 -12 9 6 12 9 9 9 12 -12 3 0 9 6 9 15 15
-3 15 18 3 18 -12 12 6 6 0 -6 0 0 -6 0 0 0 0 6 3 3
6 0 -6 -9 -9 12 9 9 12 0 -6 -9 -12 6 6 6 18 18 0 0 -6
0 -6 -6 -6 6 0 0 6 0 -6 0 -6 0 6 0 3 0 0 0 -9 -9
12 12 9 12 0 9 -9 -12 6 6 15 18 12 0 -6 18 -6 -6 0 6 0
0 0 -6 0 6 3 9 0 0 0 -9 -9 12 3 15 6 0 12 -9 -12 6
12 18 18 0 -6 18 -6 0 0 0 0 0 6 3 9 12 6 0 0 3 12
9 9 12 6 6 9 3 12 18 18 6 12 18 6 -6 0 6 3 3 6 3
0 -3 9 9 9 9 12 6 6 9 3 6 6 18 18 0 0 3 3 6 12
0 -3 3 6 3 -3 12 9 0 3 -3 6 18 9 9 0 0 0 -9 -9 12
9 9 6 6 6 -3 -9 0 3 -3 0 0 12 6 6 3 -12 -12 3 -3 0
6 -3 0 -12 0 12 6
""".split(),
        ),
        strict=True,
    )
)
A = {(p, q): weights[norm(p, q)] for p, q in product(P, repeat=2) if p != q}
assert len(weights) == 406 and max(A.values()) <= 18


def cost(p):
    return 12 // len(p)


def interior():
    for (p, q), x in A.items():
        w = cost(p) + cost(q)
        for k in range(1, 5):
            p, q = shift(p), shift(q)
            assert x + A[rev(p), rev(q)] >= k * w
            if p[0] != q[0]:
                break
        else:
            assert False
    via = {}
    for p, r, q in product(P, repeat=3):
        if p == rev(r) or r == rev(q):
            continue
        v = A[p, rev(r)] + A[r, rev(q)]
        key = p, q, r[0]
        via[key] = max(via.get(key, v), v)
        if q != rev(p) and (p[0] + r[0] + q[0]) % 5 == 0:
            assert v + A[q, rev(p)] <= 30
    assert (
        max(
            x + via[q, p, e]
            for (p, q, d), x in via.items()
            if (e := (-p[0] - q[0] - d) % 5) and (q, p, e) in via
        )
        <= 60
    )


def prizes():
    earn = {}
    for p, q in product(P, repeat=2):
        for d in R:
            c = (d - p[0] - q[0]) % 5
            v = 36
            if not c and p != rev(q):
                v = min(v, 30 - A[p, rev(q)])
            if c:
                v = min(
                    [v]
                    + [
                        60 - A[p, rev(r)] - A[r, rev(q)]
                        for r in P
                        if r[0] == c and p != rev(r) and r != rev(q)
                    ]
                )
            if p == q and p[0] == d:
                v = 0
            earn[p, q, d] = v
    return earn


interior()
earn = prizes()
print("verified interior", len(A), len(earn))
s = run_path(str(Path(__file__).with_name("adian-cover.py")))


def score(turns, pad=False):
    # For long ordinary faces use units of 1/8, including an extra 1/8
    # per edge. For the exterior all numbers are in whole units.
    # A triple (phase, turn, 0) stands for a long neighbour.
    lp = [(a, b, 0) for a in range(4) for b in ((1, 2) if a < 2 else (3, 4))]
    phases = P if pad else P + lp

    def debit(p):
        return 8 * cost(p) + 1 if pad else cost(p) if len(p) != 3 else 0

    def val(p, q, d):
        if pad:
            return 8 * earn[shift(p), q, d]
        a, b = p in P, q in P
        if a and b:
            return min(32, earn[shift(p), q, d])
        if not a and not b:
            return 0 if (p[0] + 1) % 4 == q[0] and (q[0] < 2) == (d <= 2) else 28
        if a:
            return 16 if (p[1] + q[1]) % 5 == d else 27
        return (
            16 if (d - q[0]) % 5 in ((1, 2) if (p[0] + 1) % 4 < 2 else (3, 4)) else 27
        )

    F = {(p, d): sorted((val(p, q, d), q) for q in phases) for p in phases for d in R}
    T = {(i, t, p): -debit(p) for i, t in turns for p in phases}
    stack = deque(T)
    pending = set(T)
    while stack:
        u = stack.popleft()
        pending.remove(u)
        i, t, p = u
        x = T[u]
        for d, j in turns[i, 1 - t].items():
            for e, q in F[p, d]:
                if x + e >= 0:
                    break
                v = j, 1 - t, q
                z = x + e - debit(q)
                if z < T[v]:
                    assert z >= (-208 if pad else -54)
                    T[v] = z
                    if v not in pending:
                        stack.append(v)
                        pending.add(v)
    # Check every inequality again, independent of how T was obtained.
    for (i, t, p), x in T.items():
        assert x <= -debit(p)
        for d, j in turns[i, 1 - t].items():
            for e, q in F[p, d]:
                assert T[j, 1 - t, q] <= x + e - debit(q)
    return min(T.values())


def defects(n, p=(1, 1, 4, 4)):
    # graph of changing one turn, with at least n steps between changes
    # positive only; orientation reversal handled by same symmetry at endpoints
    states = {}
    for i in range(4):
        for k in range(n):
            key = i + 4 * k
            table = {p[i]: (i + 1) % 4 + 4 * min(n - 1, k + 1)}
            if k == n - 1 and i in (0, 3):
                table[2 if i == 0 else 3] = (i + 1) % 4
            states[key, 1 - i % 2] = table
            states[key, i % 2] = {}
    return states


assert score(defects(12), True) == -200
print("padding score times eight", -200)


def incidence(graph):
    # In a monochromatic chain the indices are residues mod 5.
    # An edge of the bipartite core is a state incident with both colours.
    both = {i for i in graph if {t.lower() for t in graph[i]} == set("xy")}
    assert 0 in both
    turns = {}
    vertices = 0
    for side, t in enumerate("xy"):
        seen = set()
        for i in graph:
            if t.upper() in graph[i]:
                continue
            chain = [i]
            while t in graph[chain[-1]]:
                chain.append(graph[chain[-1]][t])
                assert len(chain) <= 5
            assert not seen.intersection(chain)
            seen.update(chain)
            if len(chain) == 1:
                continue
            vertices += 1
            keep = [(r, j) for r, j in enumerate(chain) if j in both]
            assert len(keep) >= 2
            for r, j in keep:
                turns[j, side] = {(s - r) % 5: k for s, k in keep if s != r}
        assert seen == graph.keys()
    assert len(turns) == 2 * len(both)
    return both, vertices, turns


def graph(p):
    z = {}
    for i in range(len(p)):
        z[i, 1 - i % 2] = {p[i]: (i + 1) % len(p)}
        z[i, i % 2] = {5 - p[i - 1]: (i - 1) % len(p)}
    return z


words = [
    "aabAABaabABAbaBabABAbaaBAAbaaBAbABabaBAbAB",
    "aabaBAbABabaBAbAABAAbAABAbaBabABAbaBaabaaB",
    "aabAABaBBabAbbABababABABaBabAbABabbabABBAB",
    "aabABABaBBabAbABababABBABaBabAABabbabAbbAB",
]


def joint(sums):
    # Signed letters fold
    edges, parent = [], [0]
    for w in sums:
        a = 0
        for i, t in enumerate(w):
            b = len(parent) if i + 1 < len(w) else 0
            if b:
                parent.append(b)
            edges.extend([(a, t, b), (b, t.swapcase(), a)])
            a = b

    def f(i):
        while parent[i] != i:
            i = parent[i]
        return i

    while True:
        g = {}
        for i, t, j in edges:
            k = g.setdefault(f(i), {}).setdefault(t, f(j))
            if f(k) != f(j):
                parent[max(f(k), f(j))] = min(f(k), f(j))
                break
        else:
            return g


codes = [w.translate(str.maketrans("abAB", "xyXY")) for w in words]
es, vs, ts = incidence(joint(s["words"]() + codes))
assert all(len(w) == 42 for w in words)
assert (len(es), vs) == (227, 219)
assert score(ts) == -54
print("joint graph", len(es), vs, "score", -54)
p = (1, 1, 4, 4)


@lru_cache(None)
def maximum(i, k):
    nxt = ts[i, k % 2].get(p[k])
    if nxt is None:
        return 1
    return 1 + maximum(nxt, (k + 1) % 4)


assert max(maximum(i, k) for i in es for k in range(4)) == 7


def canonical(p):
    return min(p, rev(p), shift(p, 2), shift(rev(p), 2))


classes = {canonical(p) for p in product(R, repeat=4) if p[:2] != p[2:]}
missing = classes - {canonical(p) for p in P if len(p) == 4}
assert len(classes) == 60 and len(missing) == 50
assert all(len({p, rev(p), shift(p, 2), shift(rev(p), 2)}) == 4 for p in classes)
assert min(score(graph(p)) for p in sorted(missing)) == -24
print("missing classes", len(missing), "worst score", -24)
