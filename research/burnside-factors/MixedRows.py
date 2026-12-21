# codex-8e3d, #361. Row vectors over F5. No group packages needed.
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")


def add(v, w, a=1):
    return tuple((x + a*y) % 5 for x, y in zip(v, w, strict=True))


def X(v):
    a, b, c, _, e, _ = v
    return (0, a, b, c, 0, e)


def Y(v):
    _, _, c, d, _, _ = v
    return (0, 0, 0, 0, c, -d % 5)


def power(f, v, n):
    for _ in range(n):
        v = f(v)
    return v


def step(v, special):
    w = add(v, X(v))
    return add(w, Y(w)) if special else w


def move(v, i):
    return sum((step(v[6*j:6*j+6], i == j) for j in range(5)), ())


def rank(rows):
    pivots = {}
    for v in rows:
        for i in sorted(pivots):
            v = add(v, pivots[i], -v[i])
        if any(v):
            k = next(i for i, x in enumerate(v) if x)
            pivots[k] = tuple(x * pow(v[k], -1, 5) % 5 for x in v)
    return len(pivots)


basis = [tuple(int(i == j) for j in range(6)) for i in range(6)]
for v in basis:
    for word in product((X, Y), repeat=5):
        w = v
        for f in word:
            w = f(w)
        assert not any(w)
    for a, b in product(range(5), repeat=2):
        def linear(w):
            return add(add((0,)*6, X(w), a), Y(w), b)
        assert not any(power(linear, v, 4))

x = basis[0]*5
rows = [[power(lambda v: move(v, i), x, j) for j in range(5)] for i in range(5)]
for i, r in enumerate(rows):
    assert r[1] == rows[0][1] and r[4] == rows[0][4]
    assert move(r[-1], i) == x
small = sum(rows, [])
assert rank(small) == 8
assert rank(small + [move(w, 0) for w in small]) == 12

span = [x]
dims = [1]
while True:
    bigger = span + [move(v, i) for v in span for i in range(5)]
    if rank(bigger) == dims[-1]:
        break
    span = bigger
    dims.append(rank(span))
assert dims == [1, 2, 7, 12]
print("Five separate rows have joint rank", rank(small))
print("Appending one step raises rank to", rank(small + [move(w, 0) for w in small]))
print("Mixed ranks by positive word length", dims)
