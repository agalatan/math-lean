"""Homomorphisms of G_L = <a, b | k^5, |k| <= L> to PSL_2(K), for all fields K at once (exact).

A pair of matrices of SL_2 is determined up to conjugacy (when irreducible) by x = tr a, y = tr b, z = tr ab.
An element of PSL_2(K) of order five has trace +-phi or +-(phi - 1), phi^2 = phi + 1, in every characteristic
other than 5.  So x, y, z are taken in Z[phi], the two matrices are written over Z[phi][r]/(r^2 - z r + 1), and
for every word w of length at most L the element
        e_w = prod over t in {+-phi, +-(phi-1), +-2} of (tr w - t)        of Z[phi]
must vanish in K (trace +-2 is allowed too: it covers w = +-1).  The primes p that divide the norms of all e_w
are the only characteristics in which such a homomorphism can exist for that (x, y, z).
Characteristic 5 is treated at the end (elements of order five are unipotent there).
usage: psl2.py <L>"""
import sys, itertools
from math import gcd
L = int(sys.argv[1])


class Z5:                                  # u + v phi
    __slots__ = ('u', 'v')
    def __init__(s, u, v=0): s.u, s.v = u, v
    def __add__(s, o): return Z5(s.u + o.u, s.v + o.v)
    def __sub__(s, o): return Z5(s.u - o.u, s.v - o.v)
    def __neg__(s): return Z5(-s.u, -s.v)
    def __mul__(s, o): return Z5(s.u * o.u + s.v * o.v, s.u * o.v + s.v * o.u + s.v * o.v)
    def norm(s): return s.u * s.u + s.u * s.v - s.v * s.v
    def __eq__(s, o): return s.u == o.u and s.v == o.v
    def __repr__(s): return '%d%+dphi' % (s.u, s.v)


ZERO, ONE, PHI = Z5(0), Z5(1), Z5(0, 1)
T = [PHI, -PHI, PHI - ONE, ONE - PHI]
ALLOWED = T + [Z5(2), Z5(-2)]


def run(x, y, z):
    class S:                               # p + q r,  r^2 = z r - 1
        __slots__ = ('p', 'q')
        def __init__(s, p, q=ZERO): s.p, s.q = p, q
        def __add__(s, o): return S(s.p + o.p, s.q + o.q)
        def __sub__(s, o): return S(s.p - o.p, s.q - o.q)
        def __mul__(s, o):
            pq = s.q * o.q
            return S(s.p * o.p - pq, s.p * o.q + s.q * o.p + z * pq)
    one, zero, r = S(ONE), S(ZERO), S(ZERO, ONE)
    mm = lambda A, B: ((A[0][0] * B[0][0] + A[0][1] * B[1][0], A[0][0] * B[0][1] + A[0][1] * B[1][1]),
                       (A[1][0] * B[0][0] + A[1][1] * B[1][0], A[1][0] * B[0][1] + A[1][1] * B[1][1]))
    inv = lambda A: ((A[1][1], zero - A[0][1]), (zero - A[1][0], A[0][0]))
    a = ((S(x), zero - one), (one, zero))
    b = ((zero, r), (r - S(z), S(y)))
    g = {'a': a, 'A': inv(a), 'b': b, 'B': inv(b)}
    t = mm(a, b); assert (t[0][0] + t[1][1]).q == ZERO and (t[0][0] + t[1][1]).p == z
    G = 0
    level = [(ch, g[ch]) for ch in 'abAB']
    for ln in range(1, L + 1):
        for w, M in level:
            tr = M[0][0] + M[1][1]
            assert tr.q == ZERO
            e = ONE
            for tv in ALLOWED:
                e = e * (tr.p - tv)
            G = gcd(G, e.norm())
        if G == 1:
            return 1, ln
        if ln < L:
            level = [(w + ch, mm(M, g[ch])) for w, M in level for ch in 'abAB' if ch.swapcase() != w[-1]]
    return G, L


def primes(n):
    n = abs(n); ps = []; p = 2
    while p * p <= n:
        if n % p == 0:
            ps.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        ps.append(n)
    return ps


print('L = %d' % L)
allp = set()
for x, y in itertools.product([PHI, PHI - ONE], repeat=2):
    for z in ALLOWED:
        if x * x + y * y + z * z - x * y * z - Z5(2) == Z5(2):
            # tr [a, b] = 2: the pair is reducible in every characteristic; its image lies in a group
            # K+ x| C_5 and, as b a^-j is a short word of trivial rotation part, is abelian for L >= 3
            print('   tr a = %s, tr b = %s, tr ab = %s: reducible (tr [a,b] = 2)' % (x, y, z))
            continue
        G, at = run(x, y, z)
        assert G != 0
        ps = primes(G)
        allp.update(ps)
        print('   tr a = %s, tr b = %s, tr ab = %s: gcd of the norms %s%s' % (x, y, z, G, ' (already at length %d)' % at if G == 1 else '  primes ' + str(ps)))
print('characteristics other than 5 in which a homomorphism to PSL_2 with these traces can exist:', sorted(p for p in allp if p != 5) or 'none')
