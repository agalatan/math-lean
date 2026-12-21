"""codex-8e3d, #471. Exact class-three counterexample over F_5."""
from collections import defaultdict
from itertools import combinations, product

if not __debug__:
    raise SystemExit("Run with assertions enabled")

F = range(5)
V = range(10)  # a_0 to a_4, then b_0 to b_4, subject to the two row sums
S = (0, 1, 4, 5, 6, 9)
table = """00140 00000 10400 40010 00000
00410 00410 40141 10414 00230
10040 41000 14104 00000 40411
40100 14410 00000 41041 10004
00410 00230 41410 14140 00410""".split()


def shift(x, s):
    return x // 5 * 5 + (x + s) % 5


def t(x, y, z):
    # Zeroth coordinate of [[x,y],z].
    if (x >= 5) + (y >= 5) + (z >= 5) != 2:
        return 0
    if x < 5:
        return int(table[5*x+y-5][z-5])
    if y < 5:
        return -t(y, x, z)
    return t(z, y, x) - t(z, x, y)


for x, y, z in product(V, repeat=3):
    assert (t(x,y,z) + t(y,x,z)) % 5 == 0
    assert (t(x,y,z) + t(y,z,x) + t(z,x,y)) % 5 == 0
    for flags in [(1,0,0), (0,1,0), (0,0,1), (1,1,0), (1,1,1)]:
        a, b, c = flags
        assert sum(t(shift(x,a*i), shift(y,b*i), shift(z,c*i)) for i in F) % 5 == 0

assert all(t(x,y,z) % 5 == 0 for x,y,z in product(S, repeat=3))
assert t(2,7,7) % 5 == 1
assert t(0,5,7) % 5 == 1

# Five-term BCH product of shifted copies of an arbitrary input v+u+z.
# Sum of the linear terms vanishes by the three row sums.
# Accumulate ordinary polynomial coefficients. For output in degree two
# test the map on every generator. For output in Z test coordinate zero.
for s in range(1, 5):
    vv, vu, vvv = defaultdict(int), defaultdict(int), defaultdict(int)
    for x, y, z in product(V, repeat=3):
        def term(i, j, k):
            return t(shift(x,s*i), shift(y,s*j), shift(z,s*k))

        pair = tuple(sorted((x, y)))
        triple = tuple(sorted((x, y, z)))
        for i, j in combinations(F, 2):
            # Twice the quadratic contribution. u is expanded on [x,y].
            vv[pair,z] += t(shift(x,s*i), shift(y,s*j), z)
            vu[x,y,z] += term(i,i,j) - term(j,j,i)
            # Twelve times the cubic contribution.
            vvv[triple] += term(i,j,j) - term(i,j,i)
        for i, j, k in combinations(F, 3):
            vvv[triple] += 2*(term(i,j,k) - term(j,k,i))
    for coefficients in (vv, vu, vvv):
        assert all(n % 5 == 0 for n in coefficients.values())


def rank(rows):
    pivots = {}
    for row in rows:
        v = [x % 5 for x in row]
        for j in sorted(pivots):
            if v[j]:
                v = [(a - v[j]*b) % 5 for a,b in zip(v,pivots[j])]
        if any(v):
            j = next(i for i,a in enumerate(v) if a)
            pivots[j] = [a * pow(v[j],-1,5) % 5 for a in v]
    return len(pivots)


def dimensions(gens):
    def coords(x, y, z):
        return [t(shift(x,i), shift(y,i), shift(z,i)) for i in F]

    d1 = rank([[int(j == k) for k in V] for j in gens]
              + [[int(k // 5 == r) for k in V] for r in range(2)]) - 2
    d2 = rank([a for z in V for a in coords(x,y,z)] for x,y in product(gens,repeat=2))
    d3 = rank(coords(x,y,z) for x,y,z in product(gens,repeat=3))
    return d1, d2, d3


assert dimensions(V) == (8,16,4)
assert dimensions(S) == (6,12,3)
assert 4 * (4 * 2 + 1) + 1 == 37
print("PASS: row sums, Jacobi, all BCH norm coefficients, two missed triples")
print("Full and three-shift dimensions:", dimensions(V), dimensions(S))
