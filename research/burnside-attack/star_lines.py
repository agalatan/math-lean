"""The star subgroup of research/burnside-star in the pentagon picture.

v = P D^-1 with P = u_4 b^-2, D = u_2 (u_i = a^-i s a^i);  v_i = D^i v D^-i;  S_k = prod_j v_{kj} = (v D^k)^5.
The elements v D^k (k = 1..4) have degree k; their classes in U^ab = F_5^5 are class(v) + k e_2: an affine line
through the node direction e_2.  Check: which of them lie above an exceptional line, and whether v D^2 and
v D^-2 are conjugate in Gamma_R to the roots g_2 of J_2 and of L_47."""
import itertools
from twisted import *
ts = [gw('A' * i + 's' + 'a' * i) for i in range(5)]
def coords(x): return (x[1],) + tuple(x[0][j - 1] for j in (2, 3, 4, 6))
basis = [coords(t) for t in ts]; table = {}
for c in itertools.product(range(5), repeat=5):
    table[tuple(sum(c[i] * basis[i][j] for i in range(5)) % 5 for j in range(5))] = c
ROWS = ["40214 41303 42442 43031 44120", "04412 14303 24244 34130 44021", "03413 14402 20441 31430 42424",
        "03143 12044 21440 30341 44242", "02144 13034 24424 30314 41204"]
line = {}
for n, row in enumerate(ROWS):
    for p in row.split():
        c = tuple(int(ch) for ch in p)
        for k in range(1, 5):
            line[tuple((k * x) % 5 for x in c)] = (n, p)
b = (ev('b'), 0); D = ts[2]; P = gmul(ts[4], gpow(b, 3)); v = gmul(P, ginv(D))
assert v[1] == 0
g2 = gw('aabABABss'); l47 = gw('aabABABBsss'); g1 = gw('aabAABss')
print('class of v:', table[coords(v)], ' class of D:', table[coords(D)])
for k in range(1, 5):
    y = gmul(v, gpow(D, k))
    c = table[coords(y)]
    print('v D^%d: class %s, order five in Gamma_R: %s, above an exceptional line: %s, |C_R| = 5^%d' %
          (k, ''.join(map(str, c)), gpow(y, 5) == GONE, line.get(c, 'no'), len(centralizer(y))), end='')
    for name, g in (('g_1', g1), ('g_2', g2), ('root of L_47', l47)):
        for j in range(1, 5):
            if gpow(g, j)[1] == y[1] and gamma_conjugate(y, gpow(g, j)) is not None:
                print(',  conjugate in Gamma_R to %s^%d' % (name, j), end='')
    print()
