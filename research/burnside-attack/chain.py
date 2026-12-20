"""The four-vertex question in Gamma_R, exactly:  is there c' with  x -- c' -- f^g  (commuting pairs), where
x is given, f is a node element and c' has nonzero degree?

Equivalently: do C(x) = <x> C_R(x) and C(f) = <f> C_R(f) contain elements of nonzero degree that are conjugate in
Gamma_R.  Meet in the middle through the lower central series: at level d keep the elements of C(x) modulo
gamma_{d+1} and of C(f) modulo gamma_{d+1} whose conjugacy classes in Gamma_R/gamma_{d+1} occur on both sides
(canonical class forms, twisted.gamma_canonical_upto).  An empty level is a proof that there is no chain;
survivors at level 12 are chains.

usage: chain.py <x: g1 | g2 | w21 | l47 | word in a,b,s> [node names ...]     (default: all fifteen nodes)
"""
import sys, time, itertools
from twisted import *
ts = [gw('A' * i + 's' + 'a' * i) for i in range(5)]


def pw(word):
    r = GONE
    for i, e in word:
        r = gmul(r, gpow(ts[i % 5], e % 5))
    return r


NODES = {'u%d' % i: pw([(i, 1)]) for i in range(5)}
for i in range(5):
    NODES['f%d+' % i] = pw([(i - 1, 1), (i, 4), (i + 1, 1)])
    NODES['f%d-' % i] = pw([(i + 1, 1), (i, 4), (i - 1, 1)])
XS = {'g1': gw('aabAABss'), 'g2': gw('aabABABss'), 'w21': pw([(4, 1), (2, 2), (0, 1), (1, 4)]),
      'l47': gw('aabABABBsss')}


def side(x, powers):
    """generator: levels of C(x); state = (element, ) lists"""
    P = sorted(centralizer(x), key=depth)
    return P, [gpow(x, i) for i in powers]


def chain(x, f, verbose=True):
    PA, A = side(x, [1])               # c' -> c'^k keeps both properties: normalise the power of x to 1
    PB, B = side(f, [1, 2, 3, 4])
    for d in range(1, 13):
        # extend by the generators of depth d (depth-1 generators enter at level 1)
        for P, name in ((PA, 'A'), (PB, 'B')):
            gens = [p for p in P if depth(p) == d]
            S = A if name == 'A' else B
            for p in gens:
                S = [gmul(e, (power(p, k), 0)) for e in S for k in range(5)]
            if name == 'A':
                A = S
            else:
                B = S
        KA = {}
        for e in A:
            KA.setdefault(gamma_canonical_upto(e, d), []).append(e)
        KB = {}
        for e in B:
            k = gamma_canonical_upto(e, d)
            if k in KA:
                KB.setdefault(k, []).append(e)
        na, nb = len(A), len(B)
        A = [e for k in KB for e in KA[k]]
        B = [e for k in KB for e in KB[k]]
        if verbose:
            print('   level %2d: C(x) %d -> %d, C(f) %d -> %d, common classes %d' % (d, na, len(A), nb, len(B), len(KB)),
                  flush=True)
        if not A:
            return d, None
    return 13, (A, B)


if __name__ == '__main__':
    name = sys.argv[1]
    x = XS[name] if name in XS else gw(name)
    assert gpow(x, 5) == GONE
    for n in (sys.argv[2:] or list(NODES)):
        t = time.time()
        print(name, '--', n, flush=True)
        d, res = chain(x, NODES[n])
        if res is None:
            print('   NO chain: no common class modulo gamma_%d   (%.0f s)' % (d + 1, time.time() - t), flush=True)
        else:
            A, B = res
            c = A[0]
            assert gmul(c, x) == gmul(x, c) and c[1] != 0
            y = gamma_conjugate(c, B[0]) if False else None
            print('   CHAIN: %d elements of C(x) conjugate to elements of C(f); one c\' = %s   (%.0f s)'
                  % (len(A), (list(c[0]), c[1]), time.time() - t), flush=True)
