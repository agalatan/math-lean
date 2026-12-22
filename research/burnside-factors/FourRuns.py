# codex-8e3d, #477. FourRuns.md. Consequences using only reductions
# in C5*C5, inversion of words, the stated symmetries and interpolation.
from itertools import product


def inv(s):
    return s[::-1].swapcase()


def red(s):
    r = ''
    for c in s:
        if r and r[-1] == c.swapcase():
            r = r[:-1]
        elif r.endswith(c+c):
            r = r[:-2] + (c+c).swapcase()
        else:
            r += c
    return r


def sub(s, x, y):
    m = {'x': x, 'y': y, 'X': inv(x), 'Y': inv(y)}
    return red(''.join(m[c] for c in s))


def power(s, k):
    j = (k+2) % 5 - 2
    return (s if j >= 0 else inv(s)) * abs(j)


def row(a, b, c):
    # The indices 0 and 1 are a and b. For negative powers use the
    # inverse of the same step. No product-order assumption in red().
    t = red(b+inv(a))
    terms = [{red(t*i+a), red(inv(t)*(5-i)+a)} for i in range(5)]
    assert a in terms[0] and b in terms[1]
    assert any(c in group for group in terms[2:]) and len({a,b,c}) == 3
    return set().union(*terms)


def images(s):
    for i in range(5):
        word = sub(s, 'x', power('x', i)+'y')
        yield word
        yield sub(word, 'Yxy', 'Y')


def expand(words):
    return {t for s in words for w in (s, inv(s)) for t in images(w)}


def five():
    known = expand(['', 'x', 'y', 'xY', 'yxY', 'xyXY'])
    # Explicit interpolation certificate. Each triple is already known.
    for block in (('', 'yX', 'xY'), ('xYxx', 'x', 'Xy'),
                  ('XXy', 'XyXXy', 'YxYXy'), ('YYXy', 'YXy', 'Xy'),
                  ('Y', 'YxYY', 'yX'), ('', 'Y', 'y'),
                  ('YYxyy', 'YY', 'yX'), ('yXyX', 'yXyyX', 'yXYYX'),
                  ('yX', 'yXX', 'y')):
        assert set(block) <= known
        known.update(expand(row(*block)))
    return known


def nine():
    words = 'x y xy xY xyx xyX yxY Yxy xyXY'.split()
    return {sub(s, a, 'y') for w in words for s in (w, inv(w)) for a in 'xX'}


def run():
    base = set('x y xy xY Xy XY xyx xYx xyX Xyx yxY Yxy xyXY'.split())
    assert len(base) == 13 and base <= five() and base <= nine()
    # The length-three palindrome transfer uses R^2 V and R^{-1} V.
    known = base | {inv(s) for s in base}
    for x, y in product('xX', 'yY'):
        assert x+y+x in known
        assert red((x+y)*2+inv(y)) == x+y+x
        assert red(inv(x+y)+inv(y)) == inv(y+x+y)
        known.add(y+x+y)
    for x, y in [('xX', 'yY'), ('yY', 'xX')]:
        for a, b, c in product(x, y, x):
            assert a+b+c in known
    # Four-run closure from equality slices, zeros, and one word.
    points = set(product(range(5), repeat=4))
    done = {(a,b,c,d) for a,b,c,d in points if a*b*c*d == 0 or a == c or b == d}
    done.add((1,1,4,4))
    while True:
        before = len(done)
        for w in points-done:
            for i in range(4):
                line = {w[:i]+(j,)+w[i+1:] for j in range(5)}
                if len(line & done) >= 3:
                    done.update(line)
        if len(done) == before:
            break
    assert done == points
    print('Five and nine cover the thirteen tests. All 625 four-run positions covered.')


if __name__ == '__main__':
    run()
