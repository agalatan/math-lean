# codex-8e3d, #637. Triple action, reflection, and mixed-index generators.
from pathlib import Path
from runpy import run_path

aux = run_path(str(Path(__file__).with_name('adian-stabilizer.py')))
walk, index = aux['walk'], aux['index']


def inv(z):
    return z[::-1].swapcase()


def act(g, t):
    return inv(t)+g+t


def bracket(g, t):
    return inv(g)+act(g, t)


def reduce(z):
    out = ''
    for t in z:
        out = out[:-1] if out.endswith(inv(t)) else out+t
    return out


c = bracket('x', 'y')
a, b = bracket(c, 'x'), bracket(c, 'y')
u, v, w = bracket(a, 'x'), bracket(a, 'y'), bracket(b, 'y')
s = 'YxyX'
d = bracket(s, 'x')
alpha = str.maketrans('xX', 'Xx')
assert reduce(d.translate(alpha)) == reduce(act(d, inv(s)))
for k in range(5):
    for g, j, delta in zip((c, a, b, u, v, w), (2, -1, 0, 0, 0, 0),
                           (2, 0, 2, -1, -1, 0), strict=True):
        assert walk((2, 2, k), g)[0] == (2, (2+j) % 5, (k+delta) % 5)
    for r in range(5):
        t = act(d, s*r)
        assert walk((2, 2, k), act('y', t)+act('y', t*2))[0] == (2, 2, (k+3) % 5)
print('six increments, five shifts and reflection checked')

roots = ['XyXyy', 'XXyXy', 'XXYXY', 'x', 'xy', 'xY', 'xxY']
for t in ('x', 'xx', 'XX', 'X'):
    names, final = index(['y', d, act(t+'y', s)], roots)
    print(t, names, final)
    assert final == 1
