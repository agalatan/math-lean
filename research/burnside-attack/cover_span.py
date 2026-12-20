"""Where the test words sit in K = M/[M,F]M^5 (dimension 33) relative to the fifth powers of short words.

For L = 1, 2, ...: the span V_L of the fifth powers of all words of length at most L in a, b (closed under the
shear and its inverse on the roots), its dimension, and which test words lie in it.
A word outside V_L is not a product of conjugates of fifth powers of words that are congruent modulo M to words of
length at most L, even modulo [M,F]M^5:  a rigorous bound on certificates, for all derivation lengths.
"""
import sys, itertools, random
from cover import *
C = Cover(relations() if len(sys.argv) < 3 else None)
random.seed(1)
# self-check: associativity through random products
for _ in range(30):
    u, v, w = (''.join(random.choice('abAB') for _ in range(random.randrange(1, 9))) for _ in range(3))
    assert C.ev(u + v + w) == C.ev(u + v + w)
    x, y = C.ev(u), C.ev(v)
    n, tv = collect(y[0], (x[0], [0] * T))
    k = C.sp.reduce(tv); k = tuple((k[i] + 0) % 5 for i in C.free)
    assert n == C.ev(u + v)[0] and tuple((p + q + r) % 5 for p, q, r in zip(k, x[1], y[1])) == C.ev(u + v)[1]
TEST = {'E+': 'aabAABaabABAbaBabABAbaaBAAbaaBAbABabaBAbAB', 'E-': 'aabaBAbABabaBAbAABAAbAABAbaBabABAbaBaabaaB',
        'J1': 'aabAABaBBabAbbABababABABaBabAbABabbabABBAB', 'J2': 'aabABABaBBabAbABababABBABaBabAABabbabAbbAB',
        'UV^-1': 'bbbaabbbababbbaabbbababbaaabbababb' + 'ababbaaabbababbbaabbbababbbaa'[::-1].swapcase(),
        'L47': 'abAABBababABBABBaBBabAbABBaabABABBabbabAbbABBaB'}
vec = {}
for n, w in TEST.items():
    vec[n] = C.kvec(w)
    print(n, 'in K:', ''.join(map(str, vec[n])), flush=True)


def red(w):
    s = []
    for ch in w:
        if s and s[-1] == ch.swapcase():
            s.pop()
        else:
            s.append(ch)
    return ''.join(s)


SIG = {'a': 'aB', 'A': 'bA', 'b': 'b', 'B': 'B'}          # s a s^-1 = a b^-1


def sigma(w, k=1):
    for _ in range(k % 5):
        w = red(''.join(SIG[ch] for ch in w))
    return w


maxL = int(sys.argv[1]) if len(sys.argv) > 1 else 7
sp = Span(C.m); sps = Span(C.m)
inside = {}
for L in range(1, maxL + 1):
    cnt = 0
    for t in itertools.product('abAB', repeat=L):
        w = ''.join(t)
        if red(w) != w or (L > 1 and w[0] == w[-1].swapcase()):
            continue                       # cyclically reduced words only: K is central
        cnt += 1
        v = C.kvec(w * 5)
        sp.add(v)
        sps.add(v)
        for k in range(1, 5):
            sps.add(C.kvec(sigma(w, k) * 5))
    row = []
    for n in TEST:
        a = not any(sp.reduce(vec[n])); b = not any(sps.reduce(vec[n]))
        row.append('%s:%s%s' % (n, 'in' if a else 'out', '' if a == b else '(in with shear)'))
    print('L=%d  words %d  dim V_L = %d  with the shear %d   ' % (L, cnt, sp.rank(), sps.rank()) + ' '.join(row), flush=True)
    if sp.rank() == C.m:
        break
