# codex-8e3d · #226. Python 3.10+, standard library. See Sections.md.
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product

from Seven import add, cells, drift, e, origin, points, seeds, turns

root = 'AABAb'
first = sorted({(0, 0, i) for i in range(5)} | {(0, i, -i % 5) for i in range(5)})
third = [(i, 0, 0) for i in range(1, 5)]


def flip(q):
    return q.translate(str.maketrans('bB', 'Bb'))


def reflect(x):
    return add((0, 3, 0), x, -1)


def insert(pivots, column):
    v = {i: a % 5 for i, a in column.items() if a % 5}
    while v:
        i = min(v)
        if i not in pivots:
            pivots[i] = v
            return True
        u = pivots[i]
        t = v[i] * pow(u[i], -1, 5)
        for j, a in u.items():
            v[j] = (v.get(j, 0) - t * a) % 5
            if not v[j]:
                del v[j]
    return False


# Rows for sums over a cell. On cut 2 keep only the fixed plane.
def signed_column(q, x):
    result = Counter()
    for word, start, sign in ((q, x, 1), (flip(q), reflect(x), -1)):
        for (j, p), coeff in cells[word, start]:
            if j != 2 or p[0] == 0:
                result[j, p] += sign * coeff
    return {r: a % 5 for r, a in result.items() if a % 5}


four = (((2, 2, 0), 1), ((1, 0, 3), 1), ((2, 1, 3), -1), ((1, 1, 0), -1))


def three_rows():
    p, r, a = (2, 2, 0), (1, 1, 0), (0, 1, 0)
    rows = {(2, p): [], (2, r): [], (0, a): []}
    runs = turns(root)
    assert runs[-1] == (0, 1) and len(runs) == 10
    for x, weight in four:
        h = origin
        for k, (i, n) in enumerate(runs):
            prev = runs[k-1][0]
            y = add(x, h)
            for j in range(min(prev, i)+1, max(prev, i)+1):
                for sign, point in ((1, y), (-1, reflect(y))):
                    label = min(add(point, drift[j], t) for t in range(5))
                    if (j, label) in rows:
                        assert sign == 1
                        rows[j, label].append((x, weight*(1 if i > prev else -1), point, k))
            h = add(h, e[i], n)
        assert h == origin
    assert rows[2, p] == [(p, 1, p, 0)]
    assert rows[2, r] == [(r, -1, r, 0)]
    assert rows[0, a] == [(p, 1, (1, 2, 0), 9), (r, -1, a, 9)]
    assert add((1, 2, 0), drift[0]) == a
    print('Four-cell test: singleton rows on cut 2 and one pair on cut 0')


def aggregate_tests():
    for x in points:
        local = {}
        for q in seeds:
            col = signed_column(q, x)
            insert(local, {r: a for r, a in col.items() if r[0] != 2})
        assert len(local) == 3
    print('Moving rows separate the three roots at each of 125 points')
    pivots = {}
    for domain, target in ((first, 27), (third, 35), (points, 35)):
        for x, q in product(domain, seeds):
            insert(pivots, signed_column(q, x))
        assert len(pivots) == target
    print('Signed cell sums: two lines 27, three lines 35, all points 35')
    # The four columns in the short test.
    dep = Counter()
    pivots = {}
    for x, s in four:
        col = signed_column(root, x)
        insert(pivots, col)
        for r, a in col.items():
            dep[r] += s * a
    assert len(pivots) == 3 and all(a % 5 == 0 for a in dep.values())
    print('Four-cell test: rank 3 and signed sum zero')


# In the class-two model the coordinates are e0,e1,e2,m in that order.
zero = (0,) * 4
m = (0, 0, 0, 1)
b = {i: e[i] + ({-1: 1, 3: -1}.get(i, 0) % 5,) for i in range(-1, 4)}


@cache
def form(x, y):
    coeff = (3, 0, 2, 1, 1, 1)
    return sum(a * (x[i]*y[j] - x[j]*y[i])
               for a, (i, j) in zip(coeff, combinations(range(4), 2))) % 5


def check_model():
    def shift(v):
        # m = b_-1 - b_0 + b_1
        rotated = (b[1], b[2], b[3], add(add(b[0], b[1], -1), b[2]))
        w = zero
        for n, u in zip(v, rotated):
            w = add(w, u, n)
        return w

    for i, v in b.items():
        assert shift(v) == b[(i+2) % 5 - 1]
    for i, j in combinations(b, 2):
        assert sum(form(b[(i+r+1) % 5 - 1], b[(j+r+1) % 5 - 1])
                   for r in range(5)) % 5 == 0
    for v in product(range(5), repeat=4):
        orbit = [v]
        for _ in range(4):
            orbit.append(shift(orbit[-1]))
        assert shift(orbit[-1]) == v
        for d in (1, 2, 3, 4):
            w, z = zero, 0
            for i in range(5):
                u = orbit[i*d % 5]
                z += form(w, u)
                w = add(w, u)
            assert w == zero and z % 5 == 0
    d0 = add(add(zero, b[1], -1), b[0], -1)
    conjugators = {-1: d0, 0: d0, 1: zero, 2: zero, 3: b[2]}
    for i, v in b.items():
        assert 2 * form(conjugators[i], v) % 5 == v[0]
    assert form(b[1], b[2]) != 0
    print('Class-two model: cyclic norms and shear checked')


z0 = (-form(b[-1], b[0]) + form(add(b[-1], b[0], -1), b[1])) % 5


@cache
def step(x, i, n):
    v = x[:3] + (0,)
    u = add(v, b[i], n)
    return u[:3] + ((x[3] + n*form(v, b[i]) - u[3]*(z0 + form(m, u))) % 5,)


def reflected(x):
    return reflect(x[:3]) + ((x[3] + 2*form(b[1], x[:3] + (0,))) % 5,)


def shear(x, j):
    y = x[:3] + ((x[3] + x[0]) % 5,)
    for i in range(1, j-1, -1):
        y = step(y, i, -1)
    return step(y, 2, 1) if j == 3 else y


@cache
def moving_row(x, j):
    orbit = [x]
    for _ in range(4):
        orbit.append(shear(orbit[-1], j))
    assert shear(orbit[-1], j) == x
    return (j, min(orbit)) if x != orbit[1] else None


def moving_column(q, x):
    y = x
    runs = turns(q)
    col = Counter()
    for k, (i, n) in enumerate(runs):
        p = runs[k-1][0]
        for j in range(min(p, i)+1, max(p, i)+1):
            row = moving_row(y, j)
            if row is not None:
                col[row] += 1 if i > p else -1
        y = step(y, i, n)
    assert y == x
    return col


def packets():
    pivots, selected = {}, []
    rest = [x for x in points if x not in first + third]
    for domain, target in ((first, 135), (third, 156), (rest, 178)):
        for x, q, c in product(domain, seeds, range(5)):
            y = x + (c,)
            trial = pivots.copy()
            if (insert(trial, moving_column(q, y)) and
                    insert(trial, moving_column(flip(q), reflected(y)))):
                pivots = trial
                selected.append((q, y))
                if len(selected) == target:
                    break
        assert len(selected) == target and len(pivots) == 2*target
    assert selected[135:156] == [
        (q, (i, 0, 0, c)) for i in range(1, 5) for q in seeds
        for c in range(4 if i == 1 else 1)]
    print('Original packets: 135 on two lines, 156 on three, 178 overall')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    check_model()
    aggregate_tests()
    three_rows()
    packets()
