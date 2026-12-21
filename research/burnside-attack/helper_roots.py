"""Section 19: how do the single roots of J1 (and the candidates for J2) sit in Gamma_R = R x| <s>?

J1 = g1^5 with g1 = (aabAAB)s^2, and g1 commutes with the helper C1 = (ABa)s.  If z = g1^i C1^j has s-exponent 0,
then z is an element of R with "z^5 = J1^i" for a structural reason.  Test: is each root conjugate in Gamma_R to
one of these z?  For J2 (g2 = (aabABAB)s^2, no helper) only the centralizer orders are printed."""
from twisted import *

g1 = (ev('aabAAB'), 2); C1 = (ev('ABa'), 1); g2 = (ev('aabABAB'), 2)
assert gmul(g1, C1) == gmul(C1, g1)
zs = {}
for i in range(1, 5):
    for j in range(5):
        z = gmul(gpow(g1, i), gpow(C1, j))
        if z[1] == 0:
            zs[(i, j)] = z
print('elements g1^i C1^j of R:', sorted(zs))
roots1 = ['baabaBAbAA', 'AABaaBabAB', 'AABAbaBaaB', 'AAAbaBAbAAb', 'AAAbAAbABab', 'AAABabABAAB', 'AAABAABAbaB']
roots2 = ['AABAAbaaBaabb', 'AABAAbbaaBaab', 'AAbabABBabbaB', 'ABABaBAbbaBab']
for r in roots1:
    x = (ev(r), 0)
    hits = [k for k, z in zs.items() if gamma_conjugate(x, z) is not None]
    print('root of J1', r, ' |C_R| = 5^%d' % len(centralizer(x)), ' conjugate in Gamma_R to g1^i C1^j for (i, j) in', hits)
for r in roots2:
    x = (ev(r), 0)
    print('root for J2', r, ' |C_R| = 5^%d' % len(centralizer(x)))
print('|C_R(g1)| = 5^%d, |C_R(g2)| = 5^%d' % (len(centralizer(g1)), len(centralizer(g2))))
