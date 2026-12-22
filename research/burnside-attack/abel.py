"""Abelianizations over Z of normal subgroups of finite index of G_L = <a, b | k^5, |k| <= L>   (exact).

Y = the kernel of G_L -> P, where P = R / gamma_{c+1}(R) (orders 5^2, 5^3, 5^5 for c = 1, 2, 3), or the kernel
of the degree (index 5, "deg").  Y^ab is the first homology of the Cayley complex: one generator for each edge
(g, a), (g, b) outside a spanning tree, one relation for each relator read from each vertex.  The relation
lattice is brought to Hermite normal form with integers; if it has full rank, |Y^ab| is the product of the
diagonal.  A prime other than 5 in that order, or a rank defect (a quotient Z), would be a quotient of a subgroup
of finite index of G_L that no 5-group sees.

usage: abel.py <L> <c | deg>"""
import sys, itertools
from math import gcd
import pgroup
L = int(sys.argv[1]); mode = sys.argv[2]
if mode == 'deg':
    key = lambda w: (w.count('a') - w.count('A')) % 5
else:
    c = int(mode)
    keep = [i for i in range(pgroup.N) if pgroup.WT[i] <= c]
    def key(w):
        e = pgroup.ev(w)
        return bytes(e[i] for i in keep)
# vertices by breadth first search, with a word for each
verts = {key(''): ''}; order = ['']; tree = set()
for w in order:
    for ch in 'ab':
        k = key(w + ch)
        if k not in verts:
            verts[k] = w + ch; order.append(w + ch); tree.add((key(w), ch))
idx = {}
for w in order:
    for ch in 'ab':
        if (key(w), ch) not in tree:
            idx[(key(w), ch)] = len(idx)
n = len(idx)
print('index %d, generators of Y^ab before relations: %d' % (len(order), n), flush=True)
step = {}
for w in order:
    for ch in 'abAB':
        step[(key(w), ch)] = key(w + ch)


def row(start, word):
    v = {}
    g = start
    for ch in word:
        if ch in 'ab':
            e = (g, ch); s = 1
            g2 = step[(g, ch)]
        else:
            g2 = step[(g, ch)]
            e = (g2, ch.lower()); s = -1
        if e in idx:
            v[idx[e]] = v.get(idx[e], 0) + s
        g = g2
    assert g == start
    return v


def red(w):
    s = []
    for ch in w:
        if s and s[-1] == ch.swapcase():
            s.pop()
        else:
            s.append(ch)
    return ''.join(s)


def canon(w):
    c = [w[i:] + w[:i] for i in range(len(w))]
    wi = w[::-1].swapcase()
    c += [wi[i:] + wi[:i] for i in range(len(w))]
    return min(c)


roots = set()
for ln in range(1, L + 1):
    for t in itertools.product('abAB', repeat=ln):
        w = ''.join(t)
        if red(w) == w and (ln == 1 or w[0] != w[-1].swapcase()):
            roots.add(canon(w))
print('roots up to rotation and inversion:', len(roots), flush=True)
# Hermite normal form, rows kept by pivot column
H = {}


def insert(v):
    v = [v.get(i, 0) for i in range(n)]
    for p in range(n):
        if v[p] == 0:
            continue
        if p not in H:
            if v[p] < 0:
                v = [-x for x in v]
            H[p] = v
            return
        h = H[p]
        # unimodular combination of h and v that leaves gcd at p in h and 0 in v
        a, b = h[p], v[p]
        g, x, y = xgcd(a, b)
        h2 = [x * s + y * t for s, t in zip(h, v)]
        v = [(a // g) * t - (b // g) * s for s, t in zip(h, v)]
        H[p] = h2


def xgcd(a, b):
    x0, y0, x1, y1 = 1, 0, 0, 1
    while b:
        q = a // b
        a, b = b, a - q * b
        x0, x1 = x1, x0 - q * x1
        y0, y1 = y1, y0 - q * y1
    if a < 0:
        a, x0, y0 = -a, -x0, -y0
    return a, x0, y0


seen = set()
for k in sorted(roots, key=len):
    for w in order:
        v = row(key(w), k * 5)
        t = tuple(sorted(v.items()))
        if t and t not in seen:
            seen.add(t); insert(v)
print('distinct relation rows: %d, rank %d of %d' % (len(seen), len(H), n), flush=True)
if len(H) < n:
    print('Y^ab is INFINITE: free rank', n - len(H))
else:
    det = 1
    for p in H:
        det *= H[p][p]
    m = det; e = 0
    while m % 5 == 0:
        m //= 5; e += 1
    print('|Y^ab| = 5^%d * %d' % (e, m), ' -> a finite 5-group' if m == 1 else ' -> NOT a 5-group')
    # elementary divisors are not computed; the rank modulo 5:
    r5 = 0
    rows = [[x % 5 for x in H[p]] for p in H]
    piv = set()
    for v in rows:
        for q in sorted(piv):
            pass
    import copy
    M = [r[:] for r in rows]; rk = 0
    for col in range(n):
        pr = next((i for i in range(rk, len(M)) if M[i][col]), None)
        if pr is None:
            continue
        M[rk], M[pr] = M[pr], M[rk]
        inv = pow(M[rk][col], -1, 5)
        M[rk] = [(x * inv) % 5 for x in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][col]:
                f = M[i][col]
                M[i] = [(x - f * y) % 5 for x, y in zip(M[i], M[rk])]
        rk += 1
    print('rank of Y^ab / 5: %d' % (n - rk))
