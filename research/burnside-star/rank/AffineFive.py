# codex-8e3d · #238. Five transverse roots at the penultimate step. Python 3.10+.
from collections import defaultdict
from functools import cache
from itertools import permutations, product

# Factors are (0, exponent) for a and (1, exponent) for b.
a, b, A, B, one = (0, 1), (1, 1), (0, -1), (1, -1), (0, 0)
R = a, b, B, A, one
S = a, b, one, B, A
collapsed = [R[j:]+R[:j] for j in (1, 3, 4)]
heisenberg = list(product(range(5), repeat=3))


def affine(w, k, row, slope):
    # Read w in the kernel of exp_a with initial index k, then evaluate
    # the affine image. Vector z is scaled by 1 - zeta^slope.
    p, e, z = k, 0, [0]*5
    for g, u in w:
        if not g:
            p = (p-u) % 5
            continue
        i, v = row[p]
        if i:
            z[e] += 1
            e = (e+slope*u*v) % 5
            z[e] -= 1
        else:
            e = (e+u*v) % 5
    assert (p, e) == (k, 0)
    return tuple(z)


def table(w):
    return tuple(tuple((affine(v, k, R, 2), affine(v, k, S, -2))
                       for k in range(5))
                 for v in (w, tuple((1-i, t) for i, t in w)))


@cache
def norm(root, row):
    # root is a cyclic list of b^c a^(-h) blocks.
    w, p = [], 0
    for c, h in root*5:
        g, t = row[p]
        if t:
            w.append((g, t*c))
        p = (p+h) % 5
    assert p == 0
    return table(tuple(w))


def turn(v, t):
    p = -t % 5
    return v[p:]+v[:p]


def placed(t, x, y, z):
    # A conjugator on the left has exponents x,y and signed vertical
    # moment z at negative prefix-a height. Swapping gives y,x,-xy-z.
    u, v = t[0][-x % 5], t[1][-y % 5]
    return (turn(u[0], y+z), turn(u[1], y+2*z),
            turn(v[0], x-x*y-z), turn(v[1], x-2*x*y-2*z))


def pack(v):
    # Injective on individual columns. We need only the forward implication
    # from vector equality to integer equality for sums.
    assert all(abs(t) <= 8 for row in v for t in row)
    return sum(t << (5*i) for i, t in enumerate(sum(v, ())))


def score(v):
    return v[0][1] - v[0][0]


@cache
def options(t):
    return tuple(placed(t, *h) for h in heisenberg)


def roots(m):
    units = (1, -1) if m == 4 else (1, 2, -2, -1)
    for w in product(tuple(product(units, repeat=2)), repeat=m):
        if sum(h for _, h in w) % 5:
            yield w


def classify():
    classes, weights, kinds = {}, {}, defaultdict(list)
    maxima = []
    for m in range(1, 5):
        top = 0
        for w in roots(m):
            opts = [options(norm(w, row)) for row in (R, S)]
            high = sum(max(map(score, vs)) for vs in opts)
            top = max(high, top)
            if high < 2:  # three other roots contribute at most 18
                continue
            labels = []
            for vs in opts:
                s = frozenset(vs)
                if s not in classes:
                    i = classes[s] = len(classes)
                    for v in s:
                        assert abs(score(v)) <= 4
                        weights[i, pack(v)] = score(v)
                labels.append(classes[s])
            kinds[tuple(labels)].append(w)
        maxima.append(top)
    print("Maximum scores", maxima)
    assert maxima == [0, 4, 6, 5]
    return weights, kinds


def sums(weights, target):
    # Sort the two halves by total score. Each has score at least two
    # (the other has at most eight) and the larger has at least five.
    by_score, large = defaultdict(list), defaultdict(list)
    for col, value in weights.items():
        by_score[value].append(col)
    for i in range(-2, 5):
        for j in range(i, 5):
            if i+j >= 5:
                for x, y in product(by_score[i], by_score[j]):
                    large[target-x[1]-y[1]].append((x, y))
    hits = defaultdict(set)
    for i in range(-2, 5):
        for j in range(i, 5):
            if 2 <= i+j <= 5:
                for x, y in product(by_score[i], by_score[j]):
                    for a1, a2 in large.get(x[1]+y[1], ()):
                        t = tuple(sorted((x, y, a1, a2)))
                        hits[tuple(k for k, _ in t)].add(t)
    return hits


def align(hits, kinds):
    # Match the two first maps in all orders with the same four root types.
    mates = defaultdict(set)
    for i, j in kinds:
        mates[i].add(j)
    for ids, rows in hits.items():
        for js in product(*(mates[i] for i in ids)):
            for right in hits.get(tuple(sorted(js)), ()):
                for out in set(permutations(right)):
                    if tuple(j for j, _ in out) == js:
                        for left in rows:
                            yield tuple((i, j, x, y) for (i, x), (j, y) in zip(left, out))


@cache
def preimages(t):
    result = defaultdict(set)
    for (x, y, _), v in zip(heisenberg, options(t)):
        result[pack(v)].add((x, y))
    return result


@cache
def fixed(t, x, y):
    return frozenset(pack(placed(t, x, y, z)) for z in range(5))


def other_maps(w, x, y):
    # The four exponents from R and S recover the Y conjugator modulo
    # constant vectors. Any of the collapsed rows kills the constant.
    for u, v in preimages(norm(w, R))[x]:
        for p, q in preimages(norm(w, S))[y]:
            c = p, p-u+q, p-u+q-v, p-u, 0
            answers = []
            for r in collapsed:
                h = sum(n*t for n, (g, t) in zip(c, r) if g == 0) % 5
                k = sum(n*t for n, (g, t) in zip(c, r) if g == 1) % 5
                answers.append(fixed(norm(w, r), h, k))
            yield tuple(answers)


def zero(xs):
    p, q, r, s = xs
    return not {x+y for x in p for y in q}.isdisjoint({-x-y for x in r for y in s})


def check():
    weights, kinds = classify()
    target = placed(table((b, A, (1, 2), a)*5), 0, 0, 0)
    assert score(target) == 10
    hits = sums(weights, pack(target))
    groups = list(align(hits, kinds))
    print("Class pairs, four-class sums, aligned rows", len(kinds), len(hits), len(groups))

    @cache
    def choices(i, j, x, y):
        return {r for w in kinds[i, j] for r in other_maps(w, x, y)}

    # Filter by each collapsed test separately, then impose all three
    # on the very same root and the same conjugator exponents.
    assert (len(kinds), len(hits), len(groups)) == (76, 2265, 872)
    for m in range(3):
        groups = [g for g in groups if zero([set().union(*(c[m] for c in choices(*v)))
                                             for v in g])]
        assert len(groups) == (77, 25, 11)[m]
        print("After collapsed shift", (1, 3, 4)[m], len(groups))
    assert not any(all(map(zero, zip(*row))) for g in groups
                   for row in product(*(choices(*v) for v in g)))
    print("No simultaneous four-root solution")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
