"""Endomorphisms of Gamma_R of the kind (E): a -> a' in R, s -> s' (any degree), and the known automorphisms."""
from twisted import *


class Endo:
    def __init__(self, a1, s1, check=True):
        """a1 in R (bytes), s1 in Gamma (pair)"""
        self.a1, self.s1 = a1, s1
        A = (a1, 0)
        b1 = gmul(gmul(ginv(A), ginv(s1)), gmul(A, s1))       # a^-1 s^-1 a s
        assert b1[1] == 0
        self.hom = Hom(a1, b1[0])
        self.spow = [gpow(s1, k) for k in range(5)]
        if check:
            # s' has order five and commutes with its conjugate by a'
            assert gpow(s1, 5) == GONE
            t = gmul(gmul(ginv(A), s1), A)
            assert gmul(t, s1) == gmul(s1, t)
            # then s' acts on <a', b'> as the shear: s' a' s'^-1 = a' b'^-1
            assert gmul(gmul(s1, A), ginv(s1)) == gmul(A, ginv(b1))

    def __call__(self, x):
        return gmul((self.hom(x[0]), 0), self.spow[x[1]])


def compose(f, g):
    """f o g"""
    return Endo(f((g.a1, 0))[0], f(g.s1), check=False)


def power_of(f, n):
    r = IDENT
    for _ in range(n):
        r = compose(f, r)
    return r


IDENT = Endo(ev('a'), S)
PHI = Endo(ev('aba'), gw('abABs'))                 # Burnside-Pentagon: s -> f_0^+ = abAB s, a -> aba
REFLECT = Endo(ev('A'), S)                         # a -> a^-1, s -> s  (then b -> a b^-1 a^-1)
SCALE2 = Endo(ev('a'), (ONE, 2))                   # a -> a, s -> s^2   (then b -> b^2)


def psi(fword):
    """a -> a f, s -> s for f fixed by the shear (f a word in b and aba^-1 = 'abA')"""
    f = ev(fword)
    assert SIGMA[1](f) == f
    return Endo(mul(ev('a'), f), S)


def order(f, bound=2000):
    g = f
    for n in range(1, bound):
        if g.a1 == IDENT.a1 and g.s1 == IDENT.s1:
            return n
        g = compose(f, g)
    return None


if __name__ == '__main__':
    import random
    random.seed(3)
    rnd = lambda: (bytes(random.randrange(5) for _ in range(N)), random.randrange(5))
    for f in (PHI, REFLECT, SCALE2, psi('abA'), psi('babA')):
        x, y = rnd(), rnd()
        assert f(gmul(x, y)) == gmul(f(x), f(y))
    ts = [gw('A' * i + 's' + 'a' * i) for i in range(5)]
    P = psi('abA')
    print('psi_{aba^-1} on u_i:', [P(ts[i]) == ts[i] for i in range(5)],
          'u1 -> u1^{u4}:', P(ts[1]) == gmul(gmul(ginv(ts[4]), ts[1]), ts[4]))
    print('orders: PHI', order(PHI), 'REFLECT', order(REFLECT), 'SCALE2', order(SCALE2), 'psi', order(P))
    print('autos ok')
