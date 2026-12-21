# research/burnside-factors/Paired.py
"""codex-2127. Exact tensor ranks and sign patterns for Paired.md, over F_5."""
import itertools as it
from collections import Counter, defaultdict
from functools import cache


# A sparse vector has a tuple (word or point) for each index.
def linear(terms):
    out = defaultdict(int)
    for vector, coeff in terms:
        for index, value in vector.items():
            out[index] += value * coeff
    return {i: x % 5 for i, x in out.items() if x % 5}


def insert(basis, vector):
    while vector:
        i = min(vector)
        if i not in basis:
            basis[i] = linear([(vector, pow(vector[i], -1, 5))])
            return True
        vector = linear([(vector, 1), (basis[i], -vector[i])])
    return False


def mul(x, y):
    # The arguments are homogeneous, so concatenation has a unique split.
    return {i + j: a * b % 5 for i, a in x.items() for j, b in y.items()}


def comm(x, y):
    return linear([(mul(x, y), 1), (mul(y, x), -1)])


letters = [{(i,): 1} for i in range(3)]


def next_layer(layer):
    basis = {}
    for x, y in it.product(letters, layer):
        insert(basis, comm(x, y))
    return list(basis.values())


layers = [letters]
for _ in range(3):
    layers.append(next_layer(layers[-1]))
assert list(map(len, layers)) == [3, 3, 8, 18]
words = sum(layers, [])
weights = [degree for degree, layer in enumerate(layers, 1) for _ in layer]


@cache
def sym(indices):
    # Take each distinct permutation exactly once, including repeated letters.
    if not indices:
        return {(): 1}
    terms = []
    for first in set(indices):
        j = indices.index(first)
        rest = indices[:j] + indices[j + 1:]
        terms.append((mul(words[first], sym(rest)), 1))
    return linear(terms)


def multisets(start, count, budget):
    if not count:
        yield ()
        return
    for i in range(start, len(words)):
        if weights[i] * count > budget:
            break
        for suffix in multisets(i, count - 1, budget - weights[i]):
            yield (i,) + suffix


def check_ranks():
    bases = {n: {} for n in (6, 7, 8)}
    for indices in multisets(0, 5, 8):
        degree = sum(weights[i] for i in indices)
        if degree >= 6:
            assert insert(bases[degree], sym(indices)), indices
    dimensions = [len(basis) for basis in bases.values()]
    assert dimensions == [45, 180, 570]
    print('Independent symmetric tensors in degrees 6, 7, 8:', dimensions)


def monos(degree):
    return [(i, s - i) for s in range(degree + 1) for i in range(s + 1)]


def evaluation(points, degree, axes=False):
    for i, j in monos(degree):
        row = {p: p[0]**i * p[1]**j for p in points}
        if axes:
            row[(-1,)] = int(i == degree)
            row[(-2,)] = int(j == degree)
        yield linear([(row, 1)])


def check(rectangle):
    xs = (0, 1, 4)
    ys = (0, 1, 4, 2) if rectangle else xs
    points = list(it.product(xs, ys))
    u = {0: 1, 1: 2, 4: 2}
    v = {0: 1, 1: 4, 4: 3, 2: 2} if rectangle else u
    r = {p: u[p[0]] * v[p[1]] % 5 for p in points}
    # Quartic rows include both axes on the rectangle. On the square
    # only rows with a factor of the homogenizing variable are used.
    top = 4 if rectangle else 3
    for degree, axes, nullity in [(top, rectangle, 1), (top - 1, False, 3)]:
        basis = {}
        for row in evaluation(points, degree, axes):
            assert sum(r[p] * row.get(p, 0) for p in points) % 5 == 0
            insert(basis, row)
        assert len(points) + 2 * axes - len(basis) == nullity

    signs = []
    for s in it.product((1, -1), repeat=len(points)):
        if all(sum(si * r[x, y]**3 * x**i * y**j
                   for si, (x, y) in zip(s, points)) % 5 == 0
               for i, j in monos(top - 2)):
            signs.append(dict(zip(points, s)))

    # Costs per pair from the length-four argument and Gaps.mjs.
    def cost(p, sign):
        x, y = p
        if p == (0, 0):
            return 8 if sign == -1 else 16
        if y == 2:
            return 8 if x == 0 and sign == -1 else 12
        if x and y:
            return 12 if sign == -1 else 14
        return 16

    if rectangle:
        assert all((r[x, y] * (1 + 2*y) - (1 + x*x) * (1 + y*y)) % 5 == 0
                   for x, y in points)
        costs = Counter(sum(cost(p, s[p]) for p in points) for s in signs)
        print('Rectangle sign patterns by lower bound:', sorted(costs.items()))
        assert costs == {160: 5, 164: 5}
    else:
        fits = [s for s in signs if sum(cost(p, s[p]) for p in points) == 120]
        assert fits == [{(x, y): 1 if bool(x) != bool(y) else -1 for x, y in points}]
        print('Square at 120 syllables on the grid:', fits[0])


if __name__ == '__main__':
    check_ranks()
    check(True)
    check(False)
