# codex-8e3d, #626. Verify the small inputs in ADIANCONES.md.
"""Check the five fixed points and the degree-four centralizer test."""
from itertools import product
from pathlib import Path
from runpy import run_path

action = run_path(str(Path(__file__).with_name('adian-stabilizer.py')))
points = action['points']
walk = action['walk']
origin = action['origin']


def inv(w):
    return w[::-1].swapcase()


def comm(a, b):
    return inv(a)+inv(b)+a+b


def fixed():
    v = comm('x', 'y')
    u = comm(v, 'y')
    assert all(walk((i, j, k), u)[0] == (i, j, (k+i) % 5)
               for i, j, k in points)
    assert all(walk(p, comm(u, 'y'))[0] == p for p in points)
    actual = [p for p in points if walk(p, 'y')[0] == p]
    assert actual == [(2, 2, k) for k in range(5)]
    for i in range(5):
        h = 'yxx'+u*i
        q = h+'y'+inv(h)
        if i == 0:
            assert q == action['marks'][3]
        assert walk(origin, h)[0] == (2, 2, (4+2*i) % 5)
        assert walk(origin, q)[0] == origin
    print('fixed points', actual, 'representatives in order 4 1 3 0 2')


def polynomial(w):
    # Expansion in noncommuting letters through degree four.
    terms = {'': 1}
    for c in w:
        powers = range(2) if c.islower() else range(5)
        out = {}
        for v, a in terms.items():
            for n in powers:
                if n+len(v) <= 4:
                    t = v+c.upper()*n
                    sign = (-1)**n if c.isupper() else 1
                    out[t] = (out.get(t, 0)+a*sign) % 5
        terms = {t: a for t, a in out.items() if a}
    return terms


def rank(rows):
    basis = {}
    for row in rows:
        action['extend'](basis, row)
    return len(basis)


def check():
    for d in range(1, 5):
        words = [''.join(t) for t in product('XY', repeat=d+1)]
        source = [''.join(t) for t in product('XY', repeat=d)]
        rows = [[int(t == w+'Y')-int(t == 'Y'+w) for t in words]
                for w in source]
        pure = []
        if d == 4:
            pure = [[int(t.count('X') == r) for t in words] for r in range(6)]
        nullity = len(rows)+rank(pure)-rank(rows+pure)
        assert nullity == 1+(d == 4)
        print('degree', d, 'nullity allowing symmetric sums', nullity)
    p = polynomial(comm(comm(comm('x', 'y'), 'y'), 'y'))
    assert p == {'': 1, 'XYYY': 1, 'YXYY': 2, 'YYXY': 3, 'YYYX': 4}
    assert all((p.get(t[:-1], 0)*(t[-1] == 'Y')
                - p.get(t[1:], 0)*(t[0] == 'Y')) % 5
               == int(t.count('X') == 1) for t in words)


if __name__ == '__main__':
    fixed()
    check()
