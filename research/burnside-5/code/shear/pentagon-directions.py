"""codex-8e3d, #748. Truncated substitutions in the first pentagon."""
from collections import Counter
from itertools import product
from functools import lru_cache

J1 = "aabAABaBBabAbbABababABABaBabAbABabbabABBAB"
J2 = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB"


def magnus(w, n):
    v = [0]*(2 << n)
    v[1] = 1
    for t in w:
        b = int(t.lower() == 'b')
        k = 1 if t.islower() else -1
        for i in (range((1 << n)-1, 0, -1) if k == 1 else range(1, 1 << n)):
            v[2*i+b] += k*v[i]
    return {format(i, 'b')[1:].translate(str.maketrans('01', 'XY')): x
            for i, x in enumerate(v) if i > 1 and x}


def axpy(v, w, c):
    for j, a in w.items():
        b = (v.get(j, 0)+c*a) % 5
        if b:
            v[j] = b
        else:
            v.pop(j, None)
    return v


def prod(a, b, cap):
    out = {}
    for x, c in a.items():
        for y, d in b.items():
            if len(x+y) <= cap:
                out[x+y] = (out.get(x+y, 0)+c*d) % 5
    return {w: c for w, c in out.items() if c}


def bracket(a, b):
    return axpy(prod(a, b, 4), prod(b, a, 4), -1)


def exp(z):
    p = {'': 1}
    out = {}
    for c in [1, 3, 1, 4]:
        p = prod(p, z, 4)
        axpy(out, p, c)
    return out


def inputs(w):
    out = {}
    for z, c in magnus(w, 9).items():
        if len(z) <= 5:
            assert c % 5 == 0
            continue
        if c % 5:
            v = {'': 1}
            for h in z:
                v = prod(v, exp({h: 1}), 9)
            axpy(out, v, c)
    return out


def basis():
    X, Y = {'X': 1}, {'Y': 1}
    C = bracket(X, Y)
    D, E = bracket(X, C), bracket(Y, C)
    return [X, Y, C, D, E, bracket(X, D), bracket(Y, D), bracket(Y, E)]


@lru_cache(None)
def power(m):
    return ''.join(k*((j-1) % 4+1) for k, j in sorted(Counter(m).items()))


def symbols():
    # A = d X + f Y + h C + ... and B = s Y + k C + ...
    L = basis()
    forms = {'X': dict(zip("dfhijuvo", L)), 'Y': dict(zip("sklmwzr", L[1:]))}

    @lru_cache(None)
    def sub(w, room):
        if not w:
            return {'': {'': 1}}
        r = {}
        for var, v in forms[w[-1]].items():
            weight = len(next(iter(v)))
            if room < weight-1:
                continue
            for m, u in sub(w[:-1], room-weight+1).items():
                key = power(m+var)
                axpy(r.setdefault(key, {}), prod(u, v, len(w)+room), 1)
        return r

    rows = {}
    for w, c in inputs(J1).items():
        for m, v in sub(w, 9-len(w)).items():
            axpy(rows.setdefault(m, {}), v, c)
    return {m: v for m, v in rows.items() if v}


def rotate(t):
    if t == 5:
        return lambda v: v.copy()

    # q=-Y, p=X+tY
    @lru_cache(None)
    def f(w):
        if not w:
            return {'': 1}
        return prod(f(w[:-1]), {'Y': 4} if w[-1] == 'X' else {'X': 1, 'Y': t}, len(w))

    def act(v):
        r = {}
        for w, c in v.items():
            axpy(r, f(w), c)
        return r
    return act


def reduce(v, base):
    out = {}
    while v:
        i = min(v)
        if i not in base:
            out[i] = v.pop(i)
        else:
            axpy(v, base[i], -v[i])
    return out


def add(v, base):
    v = reduce(v, base)
    if v:
        c = pow(v[min(v)], -1, 5)
        base[min(v)] = {i: a*c % 5 for i, a in v.items() if a % 5}


def projection():
    base, cols = {}, {}
    S = symbols()
    for i in range(6):
        f = rotate(i)
        for m, v in S.items():
            w = f(v)
            if set(m) <= set("dsk") and "d" in m and "s" in m:
                cols[m+str(i)] = w
            else:
                add(w, base)
    rows = {m: reduce(v, base) for m, v in cols.items()}
    rows = {m: v for m, v in rows.items() if v}
    assert (len(S), len(base), len(rows)) == (99, 74, 60)
    want = {power("ds"+"d"*u+"k"*v+"s"*(4-v if v else 0))+str(i)
            for i in range(6) for u in range(4) for v in range(4-u)}
    assert rows.keys() == want
    return rows, reduce(inputs(J2), base)


def check_moments(rows, t):
    base = {}
    keep = ('ds', 'dds', 'dkssss', 'ddds')
    for k, v in rows.items():
        if k[:-1] not in keep:
            add(v.copy(), base)
    b = len(base)
    for k, v in rows.items():
        if k[:-1] in keep:
            add(v | {k: 1}, base)
    assert b == 5 and len(base) == b+24
    assert sum(k[0] in 'XY' for k in base) == b+16
    assert reduce(t.copy(), base) == {'ddds5': 2, 'dkssss5': 3, 'ds5': 3}
    for key, degree in zip(keep, (0, 1, 1, 2)):
        for j in range(degree+1):
            v = {key+str(i): pow(i, j, 5) for i in range(5) if pow(i, j, 5)}
            if j == degree:
                v[key+'5'] = 1
            assert not reduce(v, base)
    print("Ranks 74 + 5 + 16, eight relations and all offsets verified.")


def seven(rows, target):
    def elt(i, r, d, z):
        col = {}
        for key, v in rows.items():
            if key[-1] == str(i):
                axpy(col, v, r*d**(key.count('d')-1)*z**key.count('k'))
        return col

    def code(v):
        return tuple(sorted(v.items()))

    up = {}
    for d, e, r in product(range(1, 5), repeat=3):
        if r == 1 or (r*d+(1-r)*e) % 5 or (r*d*d+(1-r)*e*e) % 5 != 3:
            continue
        if r > (1-r) % 5:
            continue
        assert r == 2 and e == 2*d % 5
        for z, y in product(range(5), repeat=2):
            v = axpy(axpy(target.copy(), elt(5, r, d, z), -1), elt(5, 1-r, e, y), -1)
            up.setdefault(code(v), []).append((d, e, z, y))
    matches = set()
    for d in range(1, 5):
        for u, v in product(range(5), repeat=2):
            row = {}
            for i in range(5):
                axpy(row, elt(i, 4, d, (u+i*v) % 5), 1)
            for x in up.get(code(row), []):
                matches.add((d, u, v, *x))
    print("Seven nonsingular factors, remaining patterns", len(matches))
    tails = [(3, 1, 2, 3, 2), (4, 4, 3, 4, 0)]
    assert matches == {(d, u, *x) for d in range(1, 5) for u in range(5) for x in tails}
    print(tails)


def check():
    for j, w in enumerate((J1, J2), 1):
        m = magnus(w, 9)
        assert not any(len(k) == 1 for k in m) and m['XY'] == 10
        assert {k: v % 5 for k, v in m.items() if len(k) <= 6 and v % 5} == {
            'XYYYYY': j, 'YYYYYX': 5-j}
        assert (m['YYYYXYX']-m['YYYXYYX']) % 5 == 2-j
    rows, target = projection()
    check_moments(rows, target)
    seven(rows, target)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
