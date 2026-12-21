# codex-2f29. Degree-three calculations for Third.md, no dependencies.
# Coordinates in the noncommutative truncated algebra F_5<x,y>/(x,y)^4.
from collections import defaultdict


def prod(*words):
    out = {'': 1}
    for word in words:
        sums = defaultdict(int)
        for a, i in out.items():
            for b, j in word.items():
                if len(a+b) <= 3:
                    sums[a+b] += i*j
        out = {k: v % 5 for k, v in sums.items() if v % 5}
    return out


def inv(word):
    # Every element with constant term one has fifth power one.
    assert word.get('') == 1
    return prod(word, word, word, word)


def bracket(a, b):
    return prod(a, b, inv(a), inv(b))


def flip(x, y):
    z = inv(prod(x, y))
    p = prod(inv(x), y)
    q = prod(inv(y), z)
    l = prod(inv(z), x)
    a = prod(y, l, q)
    b = prod(x, q, p)
    c = prod(z, p, l)
    assert prod(a, b, c) == {'': 1}
    t = prod(z, inv(x), y)
    t1 = prod(c, inv(a), b)
    adjust = prod(inv(t), t1)
    return tuple(prod(adjust, d, inv(adjust)) for d in (a, b))


def check():
    x = {'': 1, 'x': 1}
    y = {'': 1, 'y': 1}
    a = bracket(x, bracket(x, y))
    b = bracket(y, bracket(x, y))
    assert a == {'': 1, 'xxy': 1, 'xyx': 3, 'yxx': 1}
    assert b == {'': 1, 'yyx': 4, 'yxy': 2, 'xyy': 4}
    x2, y2 = flip(*flip(x, y))
    dx = prod(x2, inv(x))
    dy = prod(y2, inv(y))
    assert dx == prod(a, a, inv(b))
    assert dy == prod(a, inv(b), inv(b))
    # s = X/2, h = X-Y on the degree-one plane.
    ds = prod(dx, dx, dx)
    dh = prod(dx, inv(dy))
    assert prod(ds, inv(dh)) == b
    print('Central displacements: X -> 2A-B, Y -> A-2B, s-h -> B.')


if __name__ == '__main__':
    check()
