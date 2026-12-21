"""codex-8e3d, #289. Powered 42-letter orbits in SinglePeriod.md."""

from itertools import groupby, product

if not __debug__:
    raise RuntimeError("Enable assertions")

words = {
    "E+": "aabAABaabABAbaBabABAbaaBAAbaaBAbABabaBAbAB",
    "E-": "aabaBAbABabaBAbAABAAbAABAbaBabABAbaBaabaaB",
    "J1": "aabAABaBBabAbbABababABABaBabAbABabbabABBAB",
    "J2": "aabABABaBBabAbABababABBABaBabAABabbabAbbAB",
}
n = 36


def turns(word):
    groups = [(c, list(g)) for c, g in groupby(word, str.lower)]
    assert [c for c, _ in groups] == list("ab" * 18)
    t = tuple(sum(1 if x.islower() else -1 for x in g) % 5 for _, g in groups)
    assert all(t)
    return t


def variants(t):
    for u, v, swap in product(range(1, 5), range(1, 5), range(2)):
        x = tuple(e*(u if i % 2 == 0 else v) % 5 for i, e in enumerate(t))
        x = x[swap:] + x[:swap]
        for z in (x, tuple(-x[-i] % 5 for i in range(n))):
            yield min(z[i:] + z[:i] for i in range(0, n, 2))


families = [set(variants(turns(w))) for w in words.values()]
assert [len(f) for f in families] == [16, 16, 32, 32]
types = set.union(*families)
assert len(types) == 96
# 12 turns, including the starting color, identify type AND phase.
segments = {(i % 2, (x+x)[i:i+12]) for x in types for i in range(n)}
assert len(segments) == n*len(types)
stars = families[2] | families[3]
assert len({(i % 2, (x+x)[i:i+11]) for x in stars for i in range(n)}) == n*len(stars)


def common(t, i, m):
    return next(k for k in range(n) if t[(i+k) % n] != t[(i+k+m) % n])


def period_test(t, m):
    # Maximal earnings between positions. A nonpositive diagonal at the end
    # excludes positive cycles, since every simple cycle was considered.
    d = [[-10000]*n for _ in range(n)]
    arcs = []
    for i in range(n):
        for length in range(1, m+common(t, i+1, m)+2):
            j = (i+length) % n
            d[i][j] = max(d[i][j], length-3*m//2)
            arcs.append((i, j, length))
    for k in range(n):
        for i in range(n):
            for j in range(n):
                d[i][j] = max(d[i][j], d[i][k]+d[k][j])
    path = max(map(max, d))
    closed = max(d[i][i] for i in range(n))
    assert path < m and closed <= 0
    if closed == 0:
        assert m == 4
        tight = [(i, j) for i, j, l in arcs if l-6+d[j][i] == 0]
        assert all(l >= 4 for i, j, l in arcs if l-6+d[j][i] == 0)
        good = {i for i in range(n)
                if all((t[(i-k) % n]+t[(i+k) % n]) % 5 == 0 for k in range(1, 4))}
        possible = good
        for _ in range(n):
            possible = {j for i, j in tight if i in possible and j in good}
        assert not possible
    return path, closed


# State before a turn records labels in the current and opposite colors.
states = list(product(range(1, 5), repeat=2))


def step(scores, z):
    out = {}
    for (x, y), w in scores.items():
        if x == z:
            out[y, x] = max(out.get((y, x), -1000), w+1)
        for u, v in states:
            loss = 2 if (x+u) % 5 != z else int((y+v) % 5 != 0)
            out[v, u] = max(out.get((v, u), -1000), w-2-loss)
    return out


def period_two(t):
    extremal = []
    top = [-1000] * (2*n+1)
    for start in range(n):
        scores = dict.fromkeys(states, 0)
        for k in range(1, 2*n+1):
            scores = step(scores, t[(start+k) % n])
            w = max(scores.values())
            top[k] = max(top[k], w)
            assert w <= 4
            if w == 4:
                extremal.append((start, k+1))
    assert top[n] <= 0 and top[2*n] < 0
    if extremal:
        edges = {(i+j) % n for i, length in extremal for j in range(length)}
        assert any(all((i+j) % n not in edges for j in range(12))
                   for i in range(n))
    return max(top), top[n], top[2*n], extremal


for name, w in words.items():
    t = turns(w)
    shift = max(common(t, i, m) for i in range(n) for m in range(2, n, 2))
    assert shift <= 5
    print(name, shift, [period_test(t, m) for m in range(4, 14, 2)])
    print(name, period_two(t))
