# research/burnside-star/rank/DerivedFive.py
# codex-2127. Exact cocycle and infinite translation certificates.
from itertools import product
from math import gcd

K = range(5)
S = (1, -1, 2, -2)
# In Z[t]/(t^4+t^3+t^2+t+1), the tuple lists low coefficients first.
T = tuple(tuple((i == j) - (i == 4) for j in range(4)) for i in K)
ZERO = (0, 0, 0, 0)
ONE = T[0]


def add(x, y):
    return tuple(a+b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a-b for a, b in zip(x, y))


def mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    v = b*h+c*g+d*f
    return (a*e+c*h+d*g-v, a*f+b*e+d*h-v,
            a*g+b*f+c*e-v, a*h+b*g+c*f+d*e-v)


def cofactor(x):
    y = ONE
    for k in (2, 3, 4):
        t = ZERO
        for i, n in enumerate(x):
            if n:
                t = add(t, tuple(n*u for u in T[k*i % 5]))
        y = mul(y, t)
    a, b, c, d = mul(x, y)
    assert b == c == d == 0
    return y, a  # y*x is the absolute norm


def determinant_norm(z, rows):
    # Specialize the exact Fox rows and omit one marked column.
    marked = next(i for i in range(1, 17) if z[i])
    a = []
    for path in rows:
        v = [ZERO]*17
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
    assert len(a) == 15
    prev = ONE
    for j in range(14):
        i = next(i for i in range(j, 15) if a[i][j] != ZERO)
        a[j], a[i] = a[i], a[j]
        y, n = cofactor(prev)
        assert n > 0
        for i in range(j+1, 15):
            for l in range(j+1, 15):
                r = sub(mul(a[j][j], a[i][l]), mul(a[i][j], a[j][l]))
                q = mul(r, y)
                assert all(u % n == 0 for u in q)
                a[i][l] = tuple(u//n for u in q)
        prev = a[j][j]
    _, d = cofactor(a[14][14])
    assert d > 0
    return d


def token(x, y):
    return 4*(x-1)+y if x*y else 0


def orbit_reps():
    mon = [(p, q) for p in (1, 2, 3) for q in range(1, 5-p)]
    todo = set()
    for c in product(K, repeat=6):
        z = [0]*17
        for i, j in product(range(1, 5), repeat=2):
            z[token(i, j)] = sum(n*i**p*j**q for (p, q), n in zip(mon, c)) % 5
        todo.add(tuple(z))
    assert len(todo) == 15625
    todo.remove((0,)*17)
    while todo:
        z = min(todo)
        orbit = set()
        for x, y in product(K, repeat=2):
            def t(i, j):
                return z[token((i+x) % 5, (j+y) % 5)]
            v = (0,) + tuple((t(i, j)-t(i, 0)-t(0, j)+t(0, 0)) % 5
                             for i, j in product(range(1, 5), repeat=2))
            orbit.update(tuple(k*u % 5 for u in v) for k in range(1, 5))
        assert z in orbit and orbit <= todo
        todo.difference_update(orbit)
        yield z


def relations():
    for length in range(2, 6):
        for m in range(1, length//2+1):
            for s in product(S, repeat=2*m):
                if sum(map(abs, s)) != length:
                    continue
                blocks = tuple(zip(s[::2], s[1::2]))
                for x0, y0 in product(K, repeat=2):
                    x, y = x0, y0
                    path = []
                    for i, j in blocks*5:
                        x = (x+i) % 5
                        p = token(x, y)
                        y = (y+j) % 5
                        q = token(x, y)
                        if p:
                            path.append(-p)
                        if q:
                            path.append(q)
                    assert (x, y) == (x0, y0)
                    yield tuple(path)


def select_minor(z, paths):
    # Mod 11 with t = 3. This only finds row indices. The proof uses
    # determinant_norm on the selected rows over the cyclotomic integers.
    marked = next(i for i in range(1, 17) if z[i])
    piv = {marked: [0]*marked+[1]+[0]*(16-marked)}
    t = [pow(3, j, 11) for j in K]
    rows = []
    for path in paths:
        v = [0]*17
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
        for i in range(1, 17):
            if v[i] % 11:
                f = pow(v[i], -1, 11)
                piv[i] = [x*f % 11 for x in v]
                rows.append(path)
                break
        if len(rows) == 15:
            return rows
    raise AssertionError('No minor found')


def upper():
    paths = list(relations())
    zs = list(orbit_reps())
    assert len(paths) == 2400 and len(zs) == 186
    remaining = [(z, 0) for z in zs]
    counts = []
    state = 2127
    for _ in range(32):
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
    print('Nontrivial character orbits', len(zs), 'remaining', counts)
    assert not remaining


def image(w):
    # The translation vector, i.e. the image of the origin.
    u = ZERO, ZERO, sub(ZERO, T[2]), ONE, ZERO
    v = (ZERO,)*5
    for g in reversed(w):
        if g == 'a':
            v = tuple(add(u[i], mul(T[i], v[i])) for i in K)
        elif g == 'A':
            v = tuple(mul(T[-i], sub(v[i], u[i])) for i in K)
        elif g == 'b':
            v = v[-1:]+v[:-1]
        else:
            assert g == 'B'
            v = v[1:]+v[:1]
    return v


def lower():
    count = 0
    for n in range(1, 5):
        for w in product('aAbB', repeat=n):
            assert image(w*5) == (ZERO,)*5
            count += 1
    j2 = 'aabABABaBBabAbABababABBABaBabAABabbabAbbAB'
    # Verify the linear part on J2 using A B = t B A.
    x = y = h = 0
    for g in j2:
        x += (g == 'a') - (g == 'A')
        dy = (g == 'b') - (g == 'B')
        h += x*dy
        y += dy
    assert (x, y, h % 5) == (0, 0, 0)
    assert image(j2)[4] == (-3, 0, -1, -1)
    print('Checked', count, 'short roots. J2 last translation coordinate', image(j2)[4])


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    lower()
    upper()
