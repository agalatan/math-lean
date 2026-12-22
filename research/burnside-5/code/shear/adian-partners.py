"""codex-8e3d, #574. Replay the loop and substitution checks in S111."""
import json
from pathlib import Path
import subprocess


def check(ok):
    if not ok:
        raise ValueError('check failed')


def inv(w):
    return w[::-1].swapcase()


def red(w, fifths=True):
    a = ''
    for c in w:
        if a and a[-1] == inv(c):
            a = a[:-1]
        elif fifths and a[-2:] == c*2:
            a = a[:-2] + inv(c)*2
        else:
            a += c
    return a


def conj(w, t):
    return red(inv(t) + w + t)


def sub(w, x, y):
    d = dict(x=x, y=y, X=inv(x), Y=inv(y))
    return red(''.join(d[c] for c in w))


u = 'Yxyxxyxyyxy'
k = 'YxyxyyxxyxxyxyXYXXYYXYXXYXy'
r = red(u+k+inv(u), fifths=False)
check((len(u), len(k), len(r)) == (11, 27, 45))
U, V = 'xyxyyxxyx', 'yyxxyxxyxy'
left, right = U, V
for _ in range(4):
    left, right = left+right, right+left
check(len(left) == len(right) == 152 and left != right)
# Use the original S108 graph before any folds, and the same finite table.
script = """import { graph, blocks, value } from './adian-path.mjs'
console.log(JSON.stringify([graph, blocks[0], process.argv.slice(2).map(value)]))"""
out = subprocess.check_output(
    ['node', '--input-type=module', '-', left, right], input=script, text=True,
    cwd=Path(__file__).resolve().parent)
graph, prefix, values = json.loads(out.splitlines()[-1])
check(len(graph) == 258)
check(len(values) == 2 and values[0] == values[1])
print('Same finite image for two distinct length-152 words')
for w in (k, r):
    i = 0
    for c in w:
        i = graph[i][c]
    check(i == 0)
    print('Based loop', w)

t = 'Yxyx'
check((prefix[9:18], prefix[28:38]) == (U, V))
check(red(inv(t)+u+t, False) == U)
check(red(inv(t)+k+u+t, False) == V)
for i, w, j in [(0, t, 102), (102, U, 112), (102, V, 112),
                (112, U, 154), (112, V, 154)]:
    for letter in w:
        i = graph[i][letter]
    check(i == j)

a = 'X'
q = conj(a, 'y')
D = red(q + a*2)
v = red(a + q + a*2 + q)
P = 'YYX'
E = conj(v, P)
check((D, E) == ('YXyXX', 'xyyXYXyXXYXYX'))
h, j = U, V
for i, (f, g, t) in enumerate([
        ('xx', 'y', 'xx'),
        ('xx', 'xxY', 'xx'),
        ('xxy', 'y', 'Y'),
        ('xx', 'yy', ''),
        ('xy', 'y', 'YX')], start=1):
    h, j = (conj(sub(w, f, g), t) for w in (h, j))
    print(i, h, j)
check((h, j) == (D, E))

c = conj(a, P)
check(conj(sub(D, 'X', 'y'), a*2) == inv(D))
check(conj(sub(E, 'X', 'y'), a*2) == conj(inv(E), c))
check(red(inv(c)+E+c*2) == red(conj(D, P)*2))
Q = sub(P, 'x', 'xy')
check(sub(D, 'x', 'xy') == D)
check(sub(E, 'x', 'xy') == conj(E, inv(P)+Q))
check(red(Q+inv(P)) == red(q+conj(a, 'yy')))

print('PASS: two loops, five substitutions, inversion, shear and positive paths')
