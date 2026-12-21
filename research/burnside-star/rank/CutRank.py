"""codex-8e3d · #242. Cross-characteristic bound for G4 plus one law."""
from functools import lru_cache
from itertools import product

from Cut import J2
from Derived import K, S, candidates, norms, read, translations


def paths():
    # Single blocks. Signs of the first power are covered by inversion.
    for i, j in product((1, 2), S):
        for y in K:
            yield read(((i, j),)*5, 0, y)
    # Two alternating blocks with all signs, omitting squares.
    for i, j, k, l in product((1, -1), repeat=4):
        if (i, j) >= (k, l):
            continue
        if i+k:
            starts = [(0, y) for y in K]
        elif j+l:
            starts = [(x, 0) for x in K]
        else:
            starts = product(K, K)
        for x, y in starts:
            yield read(((i, j), (k, l))*5, x, y)


ZERO = (0, 0, 0, 0)
POWERS = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (-1,)*4]


@lru_cache(None)
def mul(x, y):
    # Z[zeta], basis 1, zeta, zeta^2, zeta^3.
    a, b, c, d = x
    u, v, w, t = y
    z = b*t+c*w+d*v
    return (a*u+c*t+d*w-z, a*v+b*u+d*t-z,
            a*w+b*v+c*u-z, a*t+b*w+c*v+d*u-z)


@lru_cache(None)
def adj(r):
    a, b, c, d = r
    return mul(mul((a-b, -b, d-b, c-b), (a-c, d-c, b-c, -c)),
               (a-d, c-d, -d, b-d))


@lru_cache(None)
def sub(x, y):
    return tuple(a-b for a, b in zip(x, y))


def row(z, path):
    acc = 0
    r = [ZERO]*16
    for i in path:
        if i > 0:
            r[i-1] = sub(r[i-1], sub(ZERO, POWERS[acc]))
        acc = (acc+(z[i] if i > 0 else -z[-i])) % 5
        if i < 0:
            r[-i-1] = sub(r[-i-1], POWERS[acc])
    assert not acc
    return r


def normalise(r):
    for i, h in enumerate(r):
        if h == ZERO:
            continue
        den, *other = mul(adj(h), h)
        assert not any(other) and den > 0
        n = den
        while n % 5 == 0:
            n //= 5
        if n != 1:
            continue
        q = [mul(adj(h), v) for v in r]
        if any(v % den for entry in q for v in entry):
            continue
        result = [tuple(v//den for v in entry) for entry in q]
        assert result[i] == POWERS[0]
        assert all(mul(h, a) == b for a, b in zip(result, r))
        return i, result
    return None


def independent(z, relators):
    pivots = {}
    for path in relators:
        r = row(z, path)
        for j, b in pivots.items():
            if r[j] != ZERO:
                r = [sub(a, mul(r[j], v)) if v != ZERO else a
                     for a, v in zip(r, b)]
        assert all(r[j] == ZERO for j in pivots)
        pivot = normalise(r)
        if pivot:
            i, b = pivot
            pivots[i] = b
        if len(pivots) == 15:
            return True
    return False


def check(label, relation):
    relators = list(paths())
    relators += [read(relation, x, y) for x, y in product(K, K)]
    todo = candidates(norms())
    todo.remove((0,)*17)
    assert len(todo) == 15624
    count = 0
    while todo:
        z = min(todo)
        orbit = {tuple(c*u % 5 for u in t) for t in translations(z) for c in range(1, 5)}
        assert z in orbit and orbit <= todo
        assert independent(z, relators), z
        todo.difference_update(orbit)
        count += 1
    assert count == 186
    print(label, count, "orbits, at least 15 pivots each over Z[zeta, 1/5]")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    # a^2 b^-1 a b is conjugate to the inverse of bAABA.
    check("bAABA", ((2, -1), (1, 1))*5)
    # A single letter per block, trivial steps allowed.
    check("J2", tuple(((c == "a")-(c == "A"), (c == "b")-(c == "B")) for c in J2))
