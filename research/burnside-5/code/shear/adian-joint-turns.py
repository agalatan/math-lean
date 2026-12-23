# codex-8e3d, #677. Input suite and initial angles from gemini-6135, #676
# at 81dd4c0b752b. See ADIANJOINTTURNS.md for the change of table.
from collections import Counter
from contextlib import redirect_stdout
from functools import lru_cache
from io import StringIO
from itertools import combinations, product
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("run with assertions enabled")

# Reuse S139's definitions and its full path checker unmodified. run_path
# executes the S139 regression checks first. Its returned dict can be a
# copy, so install the new input in the functions' own module namespace.
with redirect_stdout(StringIO()):
    s = run_path(str(Path(__file__).with_name("adian-angles.py")))
env = s["score"].__globals__
R, rev, shift, norm = (s[k] for k in ("R", "rev", "shift", "norm"))
family, canonical = s["family"], s["canonical"]


def digits(w):
    return tuple(map(int, w))


def orbit(p):
    return {p, rev(p), shift(p, 2), shift(rev(p), 2)}


base = set(map(digits, "1114 1124 1134 1213 1242 2223".split()))
P = list(product(R, repeat=2)) + [p for p in product(R, repeat=4) if family(p) in base]
assert all((a+c == 5) != (b+d == 5) for a,b,c,d in P[16:])
assert set(P) == {shift(p) for p in P} == {rev(p) for p in P}
assert len(P) == 80 and set(s["P"]) <= set(P)
K = sorted({norm(p, q) for p, q in combinations(P, 2)})
weights = dict(zip(K, map(int, """
9 9 9 0 0 0 0 0 0 0 0 0 3 0 0 0 0 -9 -9 -9
0 0 0 12 9 9 12 9 6 4 5 4 6 4 0 5 5 4 5 12
9 6 9 9 8 3 5 6 3 6 6 5 -1 5 3 12 18 18 18 9
9 9 12 5 5 5 5 6 5 5 6 10 6 5 5 5 5 4 5 0
0 3 3 -3 0 0 3 3 3 0 0 0 -3 -3 0 0 0 0 -3 -3
9 12 6 9 6 5 3 3 5 3 3 5 3 3 3 3 9 12 3 6
5 5 3 3 5 3 3 5 3 3 3 3 9 9 15 6 7 6 9 3
3 3 6 5 3 3 3 4 3 3 3 3 3 3 0 3 3 -3 1 0
0 0 3 -1 0 0 0 -3 0 0 0 0 -3 9 6 12 6 6 5 3
3 5 3 3 4 3 3 3 3 9 6 3 6 6 9 3 3 5 3 4
5 3 3 3 3 9 6 6 12 5 5 3 3 3 3 5 3 3 3 3
3 3 3 3 3 9 9 3 3 0 0 0 -3 -3 0 0 0 -9 0 0
0 -9 9 6 5 8 6 9 4 3 5 6 3 4 3 3 3 3 9 6
3 12 6 5 3 3 5 3 3 4 3 3 3 3 6 6 6 6 5 3
3 3 3 5 3 3 3 3 3 3 3 3 6 6 0 -3 -6 0 0 0
3 -6 0 1 0 -1 0 9 3 3 6 3 5 3 3 4 3 3 0 3
3 0 3 9 6 6 9 9 5 3 3 5 3 3 4 3 2 3 3 6
6 6 5 3 3 3 3 5 3 3 3 3 3 3 3 6 0 0 0 -6
0 0 3 0 0 0 -6 1 8 6 6 6 3 5 3 3 0 3 3 5
3 3 3 3 10 6 6 6 9 5 3 3 4 2 3 5 3 3 3 3
6 6 5 3 3 3 3 5 3 3 3 3 3 3 0 -2 0 1 0 0
3 0 -6 0 0 6 6 6 6 9 0 3 2 5 3 3 4 3 3 3
3 12 6 6 6 15 4 0 3 5 3 3 5 3 3 3 3 6 5 3
3 3 3 5 3 3 3 3 3 9 0 0 0 0 -9 0 0 0 6 4
5 4 9 12 9 8 6 5 4 4 5 4 5 3 8 5 4 5 9 12
10 9 2 0 5 6 5 4 5 5 12 18 18 18 9 6 5 5 5 5
-3 3 2 0 -3 -3 0 5 3 3 3 6 9 6 9 5 3 3 5 3
3 3 6 5 3 3 3 6 9 3 6 5 3 3 5 3 3 3 4 15
9 10 6 3 3 3 3 6 6 -6 0 -1 5 3 3 3 3 8 6 6
5 3 3 0 3 3 0 3 5 3 3 3 3 10 6 6 6 3 3 4
3 2 3 3 6 6 6 3 3 3 6 -1 0 4 3 3 3 3 6 3
6 0 3 2 5 3 3 3 3 5 3 3 3 3 12 6 9 4 0 3
5 3 3 3 3 6 6 3 3 0 0 3 3 0 3 6 6 6 4 3
3 5 3 3 3 3 6 3 0 3 3 12 6 6 5 3 3 5 3 3
3 3 6 3 9 9 0 9 0 1 0 0 -1 0 0 -9 -9 0 -9 12
9 18 9 9 6 5 5 10 5 9 6 5 5 4 5 0 9 0 1 0
0 -1 0 0 0 0 -9 0 12 6 6 7 5 3 3 3 3 3 3 3
3 3 3 0 3 0 3 -3 0 -3 0 -3 0 7 9 6 9 3 4 5
3 6 3 3 3 4 0 -3 0 0 3 0 0 -4 9 6 5 3 3 5
3 3 3 3 3 0 0 -3 0 0 0 6 5 3 3 5 3 3 3 9
0 0 -9 0 12 18 9 6 5 5 3 0 -3 9 6 3 3 0 6 3
""".split()), strict=True))
A = {(p, q): weights[norm(p, q)] for p, q in product(P, repeat=2) if p != q}
assert len(weights) == 820 and max(A.values()) <= 18
env.update(P=P, A=A)
s["interior"]()
env["earn"] = s["prizes"]()
score = s["score"]
assert score(s["defects"](12), True) == -200
print("interior, padding /8", len(K), -200)

a, b = "a", "b"
for _ in range(5):
    a, b = a+b, b+a
assert a[-1] != b[-1]
extra = [
    "abaaBabaBaabaaBaabaBabaaBabABAAbABAbAABAAbAABAbABAAbAB",
    a + b[::-1].swapcase(),
    "abAABBababABBABBaBBabAbABBaabABABBabbabAbbABBaB",
    "abaaBaabaBAAbaBaabaaBabaaBAbABAbaaBAbABAbaaB",
    "aabababbaababbabaababbaabbababaabbaabbababaabbaababbabaababb",
    "babaababbabaababbaabbabaabbabaabbaabbaabbabaabbabaabbaababbabaababbaba",
    "AbaBAAbaBAbaBAAbaBAbABAbAABaabaaBaabAABAbAB",
    "abaBabaaBAAbAABAAbaaBabaBabABaabABabABaabAB",
]
assert list(map(len, extra)) == [54, 64, 47, 44, 60, 70, 43, 43]
words = s["s"]["words"]() + s["codes"] + [
    w.translate(str.maketrans("abAB", "xyXY")) for w in extra
]
es, vs, ts = s["incidence"](s["joint"](words))
assert (len(es), vs) == (503, 487)
assert score(ts) == -50


@lru_cache(None)
def maximum(i, k):
    nxt = ts[i, k % 2].get((1, 1, 4, 4)[k])
    return 1 if nxt is None else 1 + maximum(nxt, (k + 1) % 4)


assert max(maximum(i, k) for i in es for k in range(4)) == 8
print("joint graph", len(es), vs, "rank", len(es)-vs+1, "score", -50)
missing = s["classes"] - {canonical(p) for p in P if len(p) == 4}
assert len(missing) == 44
assert min(score(s["graph"](p)) for p in sorted(missing)) == -24
print("missing classes", len(missing), "worst score", -24)


# Disallow extensions even with a separate real table at each color.
# Each block gives a nonnegative sum of the arc and trivalent inequalities.
def check_dual(roots, rows):
    extra = set().union(*(orbit(p) for p in roots))
    assert {canonical(p) for p in extra} == roots <= missing
    phases = [set(P) | extra, set(P) | {shift(p) for p in extra}]
    coeff = Counter()
    arcs = triples = 0

    def add(i, p, q, m):
        assert i in (0, 1) and p != q and {p, q} <= phases[i]
        coeff[i, min(p, q), max(p, q)] += m

    for line in rows:
        mult, color, a, b, t = line.split()
        m, i, p, q = int(mult), int(color), digits(a), digits(b)
        assert m > 0
        if len(t) == 1:
            k = int(t)
            assert 1 <= k <= 4
            assert all(shift(p, j)[0] == shift(q, j)[0] for j in range(1, k))
            add(i, p, q, -m)
            add((i+k) % 2, rev(shift(p, k)), rev(shift(q, k)), -m)
            arcs += m*k*(12//len(p) + 12//len(q))
        else:
            r = digits(t)
            assert (p[0] + q[0] + r[0]) % 5 == 0
            add(i, p, rev(q), m)
            add(i, q, rev(r), m)
            add(i, r, rev(p), m)
            triples += 30*m
    assert not any(coeff.values()) and arcs > triples
    print(" ".join("".join(map(str, p)) for p in sorted(roots)), arcs, ">", triples)


def images(roots):
    for a, b, i in product([1, -1], [1, -1], [0, 1]):
        yield frozenset(canonical(s["flip"](shift(p, i), a, b)) for p in roots)


forbidden = set()
data = Path(__file__).with_name("adian-joint-duals.txt").read_text()
assert data.startswith("+ ")
for block in data[2:].strip().split("\n+ "):
    label, *rows = block.splitlines()
    roots = set(map(digits, label.split()))
    check_dual(roots, rows)
    forbidden.update(images(roots))
assert all(f <= missing for f in forbidden)
remaining = sorted(p for p in missing if {p} not in forbidden)
assert len(remaining) == 12
assert set(map(family, remaining)) == {digits("1123"), digits("1133")}
for fam in set(map(family, missing)):
    assert any(all(family(p) == fam for p in f) for f in forbidden)
survivors = [r for k in range(len(remaining)+1) for r in combinations(remaining,k)
             if not any(f.issubset(r) for f in forbidden)]
assert max(map(len, survivors)) == 6
print("single obstructions", len(missing)-len(remaining), "maximum surviving", max(map(len, survivors)))
