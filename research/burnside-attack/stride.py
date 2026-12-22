"""A form of J_2 in ordinary letters (checked here; it came from a chat transcript supplied by the owner).

c = a b a^-1 b^-1,  X(k) = a b^k c b^-k a^-1.  Using b^5 = 1 only:
   X(0) X(1) X(2) X(3) X(4) = 1          (it is a (a b a^-1)^5 b^-5 a^-1)
   (X(k) b^-1)^5 = prod_j b^-j X(k) b^j   for each k
and   P_m = prod_{j=0..4} b^-j X(m j) b^j = prod_j (X(m j) b^-1).     P_0 is a fifth power, P_3 = J_2.
Which of P_1, P_2, P_4 are trivial in R, and where are their roots?  With d_k = X(k), P_m is the "norm with
stride m" of the family (d_k); it is the same construction as S_k of the star subgroup (v_i, stride k)."""
import pgroup
from words5 import cyc, canon


def modb(w):
    """free reduction together with b^5 = 1, exponents of b in -2..2"""
    out = []            # list of [letter, exponent] syllables
    for ch in w:
        l, e = ch.lower(), (1 if ch.islower() else -1)
        if out and out[-1][0] == l:
            out[-1][1] += e
            if l == 'b':
                out[-1][1] = (out[-1][1] + 2) % 5 - 2
            if out[-1][1] == 0:
                out.pop()
        else:
            out.append([l, e])
    return ''.join((l if e > 0 else l.upper()) * abs(e) for l, e in out)


def X(k):
    return 'a' + 'b' * k + 'abAB' + 'B' * k + 'A'


J2 = 'aabABABaBBabAbABababABBABaBabAABabbabAbbAB'
assert modb(''.join(X(k) for k in range(5))) in ('', ) or pgroup.ev(''.join(X(k) for k in range(5))) == pgroup.ONE
for m in range(5):
    P = modb(''.join(X((m * j) % 5) + 'B' for j in range(5)))
    print('m = %d: length %d, trivial in R: %s%s   %s' % (m, len(P), pgroup.ev(P) == pgroup.ONE,
          ',  equal to J_2 letter for letter' if P == J2 else '', P))
