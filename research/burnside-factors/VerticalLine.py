"""codex-8e3d · #510. Exact identities for VerticalLine.md, outside Lean."""

from pathlib import Path
import re


def inv(word):
    return word[::-1].swapcase()


def mul(*parts):
    stack = []
    for c in ''.join(parts):
        if stack and stack[-1] == inv(c):
            stack.pop()
        else:
            stack.append(c)
    return ''.join(stack)


def power(w, i):
    return (w if i >= 0 else inv(w)) * abs(i)


def conj(w, step):
    return mul(inv(step), w, step)


def comm(w, step):
    return mul(inv(w), conj(w, step))


def subst(w, a, b):
    letters = dict(x=a, X=inv(a), y=b, Y=inv(b))
    return mul(*(letters[c] for c in w))


# In the free group recover the literal spelling on x,z.
src = Path(__file__).resolve().parents[1] / "burnside-5/Burnside5/Core/SecondFortyTwo.lean"
h = re.search(r'def letters := "([xyXY]+)"', src.read_text())[1]
z = conj('x', 'y')
on_pair = subst('xYXYXyXyxyxY', 'xz', 'zx')
assert subst(on_pair.replace('z', 'y').replace('Z', 'Y'), 'x', z) == h
assert 'z' in on_pair and len(h) == 42
for i in range(-2, 3):
    assert subst(h, 'x', power('x', i)+'y') == h

g = 'yH'
assert inv(g) == 'hY'
assert conj('x', g) == conj(z, 'H')
assert conj('d', g) == conj(conj('d', 'y'), 'H')
assert conj('d', inv(g)) == conj(conj('d', 'h'), 'Y')
assert comm('h', 'y') == mul(inv(conj('y', 'h')), 'y')
assert mul(inv('u'), 'uvuv', inv('v')) == 'vu'
assert mul(inv('u'), 'uuvv', inv('v')) == 'uv'

for i in range(-2, 3):
    t = power('d', i)+'y'
    # Conjugating x by d^i y only replaces x by x^(d^i) before y.
    assert conj('x', t) == conj(conj('x', power('d', i)), 'y')
    a = conj('y', 'h')
    left = mul(power('d', i), power(conj('d', 'hY'), i))
    right = mul(power(conj('d', 'h'), i), power(conj('d', inv(a)), i))
    assert mul(t, conj(t, 'h')) == mul(left, 'y', a)
    assert mul(conj(t, 'h'), t) == mul(right, a, 'y')

# Formal substitution of b_i^t_i = b_i, with no other relations.
assert conj('h', 'T') == mul('h', inv(conj(comm('h', 't'), 'T')))
assert mul('h', inv('hB'), 'h') == 'hb'
assert conj(mul('hB', inv('hC')), 'h') == mul(inv('hb'), 'hc')
assert conj('r', conj('z', 'H')) == conj(conj(conj('r', 'h'), 'z'), 'H')


def A(i):
    return conj('h', inv(power('x', i)+'y'))


def D(i):
    return conj('h', power('x', i)+'y')


for i in range(-2, 3):
    assert conj(A(i), 'x') == A(i-1)
    assert conj(D(i), z) == D(i+1)
    for j in range(-2, 3):
        assert conj(mul(A(i), inv(A(j))), 'x') == mul(A(i-1), inv(A(j-1)))
        assert conj(mul(inv(D(i)), D(j)), z) == mul(inv(D(i+1)), D(j+1))
assert conj(D(1), 'Y') == conj('h', 'x')
assert conj(A(1), 'y') == conj('h', inv(z))
assert conj(D(0), 'Y') == conj(A(0), 'y') == 'h'
print("Literal shear, step factorizations, ordered differences and both shifts verified.")
