# codex-8e3d · #232. Exact check for Descent.md. Python 3.10+.
from itertools import combinations, product

points = list(product(range(5), repeat=2))


def coefficient(steps, word):
    """Coefficient of one word in the product of truncated exponentials."""
    # a[j] is the coefficient of the length-j prefix so far.
    a = [1] + [0]*len(word)
    for p in steps:
        b = a.copy()
        for j in range(len(word)):
            c = a[j]
            for i in range(j, len(word)):
                c = c * p[word[i]] * pow(i+1-j, -1, 5) % 5
                b[i+1] += c
        a = [v % 5 for v in b]
    return a[-1]


def orbit(p, d):
    return [p[d*i % 5] for i in range(5)]


def mixed(p):
    # b^c a^-2 b^-c a^-1, with indices advancing by 3 per copy.
    steps = []
    for i in range(5):
        steps.append(p[3*i % 5])
        steps.append(tuple(-v for v in p[(3*i+2) % 5]))
    return steps


def area(steps):
    # Formal skew products of Z_i, eliminating Z_4 by sum Z_i = 0.
    basis = [tuple(int(i == j) for j in range(4)) for i in range(4)] + [(-1,)*4]
    vectors = [tuple(s*a for a in basis[i]) for i, s in steps]
    return tuple(sum(u[i]*v[j] - v[i]*u[j] for u, v in combinations(vectors, 2)) % 5
                 for i, j in combinations(range(4), 2))


def check_area():
    first = area([(i, 1) for i in range(5)])
    second = area([(2*i % 5, 1) for i in range(5)])
    cross = area([((3*i+j) % 5, sign) for i in range(5) for j, sign in ((0, 1), (2, -1))])
    assert cross == tuple((2*b-a) % 5 for a, b in zip(first, second))
    print('Areas', first, second, cross)


def check():
    keep = []
    for u, v in product(points, repeat=2):
        w = tuple((-1-a-b) % 5 for a, b in zip(u, v))
        keep.append(((1, 0), (0, 1), u, v, w))
    assert len(keep) == 625
    for d, word, count in [(1, '01', 120), (2, '01', 25), (1, '001', 4), (1, '011', 2)]:
        keep = [p for p in keep if not coefficient(orbit(p, d), tuple(map(int, word)))]
        assert len(keep) == count
        print('Step', d, 'word', word, 'remaining', len(keep))
    rows = [(p[2:], coefficient(mixed(p), (0, 0, 1))) for p in keep]
    assert rows == [
        (((0, 0), (0, 4), (4, 0)), 4),
        (((0, 4), (4, 0), (0, 0)), 1)]
    for tail, c in rows:
        print('Tail', tail, 'mixed XXY', c)
    assert all(c for _, c in rows)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    check_area()
    check()
