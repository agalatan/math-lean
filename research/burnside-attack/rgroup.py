"""Arithmetic in R = R(2,5), the largest finite quotient of B(2,5) (order 5^34),
from the power-commutator presentation of Havas, Wall and Wamsley (hww.json, the
same file as research/burnside-bridge/checks/HWW.json).

An element is a tuple of 34 exponents in 0..4 (the normal form x1^e1 ... x34^e34).
Words are strings over a, b, A, B (capitals are inverses); a = x1, b = x2.
The collector is the one of research/burnside-infinity/j2/search/HWW/Literal.py.
"""
import json
from pathlib import Path

_rel = {tuple(k): t for k, t in json.loads((Path(__file__).parent / 'hww.json').read_text())}
assert len(_rel) == 151
NGEN = 34
ONE = (0,) * NGEN


def _append(normal, i):
    cut = len(normal)
    while cut and normal[cut - 1] > i:
        cut -= 1
    tail = normal[cut:]
    del normal[cut:]
    if cut >= 4 and normal[cut - 4] == i:
        del normal[-4:]
    else:
        normal.append(i)
    for j in tail:
        if not normal or normal[-1] < j:
            normal.append(j)
        else:
            _append(normal, j)
        for k in _rel.get((j, i), ()):
            if not normal or normal[-1] < k:
                normal.append(k)
            else:
                _append(normal, k)


def to_list(e):
    return [i for i, v in enumerate(e, 1) for _ in range(v)]


def to_vec(normal):
    v = [0] * NGEN
    for i in normal:
        v[i - 1] += 1
    return tuple(v)


def mul(e, f):
    n = to_list(e)
    for i in to_list(f):
        _append(n, i)
    return to_vec(n)


_letters = {'a': [1], 'b': [2], 'A': [1] * 4, 'B': [2] * 4}


def ev(word, start=ONE):
    n = to_list(start)
    for c in word:
        for i in _letters[c]:
            _append(n, i)
    return to_vec(n)


def inv(e):
    # x^-1 = x^4 in exponent five
    f = mul(e, e)
    return mul(f, f)


def power(e, k):
    k %= 5
    r = ONE
    for _ in range(k):
        r = mul(r, e)
    return r


def winv(w):
    return w[::-1].swapcase()


def red(w):
    s = []
    for c in w:
        if s and s[-1] == c.swapcase():
            s.pop()
        else:
            s.append(c)
    return ''.join(s)


def sigma(w, k=1):
    """The shear a -> a b^-k, b -> b, on words (freely reduced)."""
    k %= 5
    im = {'a': 'a' + 'B' * k, 'A': 'b' * k + 'A', 'b': 'b', 'B': 'B'}
    return red(''.join(im[c] for c in w))


if __name__ == '__main__':
    import time
    W = {'J1': 'aabAABaBBabAbbABababABABaBabAbABabbabABBAB',
         'J2': 'aabABABaBBabAbABababABBABaBabAABabbabAbbAB',
         'E+': 'aabAABaabABAbaBabABAbaaBAAbaaBAbABabaBAbAB',
         'E-': 'aabaBAbABabaBAbAABAAbAABAbaBabABAbaBaabaaB'}
    for k, w in W.items():
        t = time.time()
        assert ev(w) == ONE, k
        print(k, 'is trivial in R', round(time.time() - t, 3), 's')
    assert ev('ab' * 5) == ONE and ev('aaBAbbA' * 5) == ONE
    assert ev('abAB') != ONE
    # the shear has order five on R
    for w in ['a', 'ab', 'aabAbbaBA']:
        assert ev(sigma(sigma(sigma(sigma(sigma(w)))))) == ev(w)
    print('ok')
