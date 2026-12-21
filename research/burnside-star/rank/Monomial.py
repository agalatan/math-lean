# research/burnside-star/rank/Monomial.py
# codex-2127. Extension to nonabelian index-25 permutation images.
from itertools import product
from math import gcd
from DerivedFive import K, S, ZERO, T, ONE, add, sub, mul, cofactor


def roots():
    # Keep one representative under cyclic shifts and inversion.
    for m in (1, 2):
        for s in product(S, repeat=2*m):
            if sum(map(abs, s)) > 5:
                continue
            v = tuple(-i for i in s[::-1])
            if s <= s[2:]+s[:2] and all(s <= v[i:]+v[:i] for i in range(1, len(v), 2)):
                yield s


def covers():
    polys = [(1, 0, 0)] + [(2, 0, j) for j in K] + [(3, i, j) for i, j in product(K, repeat=2)]
    for t in (0, 1, 2):
        for d, u, w in polys:
            v = tuple((x**d+u*x+w) % 5 for x in K)
            yield t, v


def labels(t, v):
    # Horizontal a edges and four distinguished b slots are gauge fixed.
    u = next(i for i in K if v[i])
    h = pow(v[u], -1, 5)
    v = [a*h % 5 for a in v]
    slots = [(x, y) for x, y in product(K, repeat=2) if x != u or y == 4]

    def token(x, y):
        return slots.index((x, y))+1 if x != u or y == 4 else 0

    def step(x, y, j):
        if j > 0:
            return (x+t) % 5, (y+v[x]) % 5, token(x, y)
        x = (x-t) % 5
        y = (y-v[x]) % 5
        return x, y, -token(x, y)

    # Cycle from the base row to y+1, on the distinguished b column.
    def climb(y):
        return [token(u, i) for i in range(y)]

    deck = []
    for x, y in slots:
        loop = climb(1+y)+[token(x, (y+1) % 5)]
        loop.extend(-i for i in reversed(climb(1+(y+v[x]) % 5)))
        deck.append([i for i in loop if i])

    out = set()
    for s in [(0, 1), *roots()]:
        for x0, y0 in product(K, repeat=2):
            x, y = x0, y0
            path = []
            for i, j in zip(s[::2]*5, s[1::2]*5):
                x = (x+i) % 5
                for _ in range(abs(j)):
                    x, y, c = step(x, y, j)
                    if c:
                        path.append(c)
            assert (x, y) == (x0, y0)
            if path:
                out.add(min(tuple(path[j:]+path[:j]) for j in range(len(path))))
    return sorted(out, key=lambda a: (len(a), a)), deck


def sum_path(path, z):
    return sum(z[i] if i > 0 else -z[-i] for i in path) % 5


def rank(a, q=5):
    rows = {}
    other = []
    for v in a:
        for i, b in rows.items():
            f = v[i]
            if f % q:
                v = [(x-f*y) % q for x, y in zip(v, b)]
        for i, t in enumerate(v):
            if t % 5:
                f = pow(t, -1, q)
                rows[i] = [(x*f) % q for x in v]
                break
        else:
            assert all(i % 5 == 0 for i in v)
            other.append(v)
    return rows, other


def characters(paths, deck):
    a = [[w.count(i)-w.count(-i) for i in range(1, 22)] for w in paths]
    rows, other = rank(a, 25)
    assert len(rows) in (16, 17)
    assert len(rank([*rows.values(), *[[i//5 for i in v] for v in other]])[0]) == 21
    free = sorted(set(range(21))-set(rows.keys()))
    todo = set()
    for k in product(K, repeat=len(free)):
        a = [0]*21
        for i, j in zip(free, k):
            a[i] = j
        for i, v in reversed(list(rows.items())):
            a[i] = -sum(x*y for x, y in zip(a, v)) % 5
        if any(a):
            todo.add((0,)+tuple(a))
    assert len(todo) == 5**len(free)-1
    while todo:
        z = min(todo)
        v = z
        orbit = set()
        for _ in K:
            orbit.update(tuple(k*i % 5 for i in v) for k in S)
            v = (0,)+tuple(sum_path(path, v) for path in deck)
        assert v == z and z in orbit and orbit <= todo
        todo.difference_update(orbit)
        yield z


def determinant_norm(z, rows):
    # Specialize the exact Fox rows and omit one marked column.
    marked = next(i for i in range(1, 22) if z[i])
    a = []
    for path in rows:
        v = [ZERO]*22
        p = 0
        for t in path:
            if t < 0:
                p = (p-z[-t]) % 5
                v[-t] = sub(v[-t], T[p])
            else:
                v[t] = add(v[t], T[p])
                p = (p+z[t]) % 5
        assert p == 0
        a.append(v[1:marked]+v[marked+1:])

    # Fraction-free elimination. Row swaps do not affect the norm.
    assert len(a) == 20
    prev = ONE
    for j in range(19):
        i = next(i for i in range(j, 20) if a[i][j] != ZERO)
        a[j], a[i] = a[i], a[j]
        y, n = cofactor(prev)
        assert n > 0
        for i in range(j+1, 20):
            if a[i][j] == ZERO and a[j][j] == prev:
                continue
            for l in range(j+1, 20):
                if a[i][l] == ZERO and (a[i][j] == ZERO or a[j][l] == ZERO):
                    continue
                r = sub(mul(a[j][j], a[i][l]), mul(a[i][j], a[j][l]))
                q = mul(r, y)
                assert all(u % n == 0 for u in q)
                a[i][l] = tuple(u//n for u in q)
        prev = a[j][j]
    _, d = cofactor(a[19][19])
    assert d > 0
    return d


def select_minor(z, paths):
    # Mod 11 with t = 3. This only finds row indices. The proof uses
    # determinant_norm on the selected rows over the cyclotomic integers.
    marked = next(i for i in range(1, 22) if z[i])
    piv = {marked: [0]*marked+[1]+[0]*(21-marked)}
    t = [pow(3, j, 11) for j in K]
    rows = []
    for path in paths:
        v = [0]*22
        p = 0
        for i in path:
            if i < 0:
                p = (p-z[-i]) % 5
                v[-i] -= t[p]
            else:
                v[i] += t[p]
                p = (p+z[i]) % 5
        assert p == 0
        for j, w in piv.items():
            c = v[j] % 11
            if c:
                v = [(x-c*y) % 11 for x, y in zip(v, w)]
        for i in range(1, 22):
            if v[i] % 11:
                f = pow(v[i], -1, 11)
                piv[i] = [x*f % 11 for x in v]
                rows.append(path)
                break
        if len(rows) == 20:
            return rows
    raise AssertionError('No minor found')


def upper(paths, zs):
    remaining = [(z, 0) for z in zs]
    counts = []
    state = 2127
    for _ in range(256):
        todo = []
        for z, d in remaining:
            n = gcd(d, determinant_norm(z, select_minor(z, paths)))
            while n % 5 == 0:
                n //= 5
            if n != 1:
                todo.append((z, n))
        remaining = todo
        counts.append(len(remaining))
        if not remaining:
            break
        # Deterministic permutation to obtain different minors.
        for i in range(len(paths)-1, 0, -1):
            state = (state*48271) % 2147483647
            j = state % (i+1)
            paths[i], paths[j] = paths[j], paths[i]
    assert not remaining
    return counts


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    count = 0
    cases = 0
    minors = 0
    longest = 0
    for t, v in covers():
        paths, deck = labels(t, v)
        zs = list(characters(paths, deck))
        counts = upper(paths, zs)
        cases += 1
        count += len(zs)
        minors += len(zs)+sum(counts)
        longest = max(longest, len(counts))
        if cases % 31 == 0:
            print('Covered shifts through', t, 'cumulative orbits', count, flush=True)
    print(cases, 'covers,', count, 'orbits,', minors, 'minors, maximum', longest, 'rounds')
    assert (cases, count, longest) == (93, 5583, 34)
