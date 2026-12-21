"""Quotients of G_L = <a, b | k^5, |k| <= L> inside some small finite groups that are not 5-groups (section 21).

The group is given by permutations (built here: projective actions of SL_3(q) and Sp_4(q), and M_11, M_12 from
their classical generators); its order is checked against the known order by exhausting the group.  Then for one
representative a of each conjugacy class of elements of order five and every element b of order five, the largest
L such that all words of length at most L (up to rotation and inversion) have order 1 or 5 is recorded, for the
pairs that do not commute; pairs that generate a 5-group are counted apart.   usage: simple_quot.py <name> ...     names: L3_4 L3_5 S4_3 S4_4 M11 M12"""
import sys, itertools


def gf(q):
    """GF(q) for q in 3, 4, 5: elements 0..q-1 with add and mul tables"""
    if q in (3, 5):
        return [[(i + j) % q for j in range(q)] for i in range(q)], [[(i * j) % q for j in range(q)] for i in range(q)]
    assert q == 4          # 0, 1, w = 2, w + 1 = 3
    add = [[i ^ j for j in range(4)] for i in range(4)]
    mul = [[0] * 4, [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
    return add, mul


def projective(q, n, mats):
    add, mul = gf(q)
    inv = {i: j for i in range(1, q) for j in range(1, q) if mul[i][j] == 1}
    def norm(v):
        k = next(x for x in v if x)
        return tuple(mul[inv[k]][x] for x in v)
    pts = sorted(set(norm(v) for v in itertools.product(range(q), repeat=n) if any(v)))
    idx = {p: i for i, p in enumerate(pts)}
    def act(m, v):
        out = []
        for r in range(n):
            s = 0
            for c in range(n):
                s = add[s][mul[m[r][c]][v[c]]]
            out.append(s)
        return norm(tuple(out))
    return [tuple(idx[act(m, p)] for p in pts) for m in mats]


def elementary(n, i, j, x=1):
    return [[(1 if r == c else 0) if (r, c) != (i, j) else x for c in range(n)] for r in range(n)]


def build(name):
    if name in ('L3_4', 'L3_5'):
        q = int(name[-1]); xs = [1, 2] if q == 4 else [1]
        mats = [elementary(3, i, j, x) for i in range(3) for j in range(3) if i != j for x in xs]
        order = {4: 20160, 5: 372000}[q]
        return projective(q, 3, mats), order
    if name in ('S4_3', 'S4_4'):
        q = int(name[-1]); xs = [1, 2] if q == 4 else [1]
        # symplectic form e1^f1 + e2^f2 on the basis e1, e2, f1, f2: the standard generators of Sp_4
        mats = []
        for x in xs:
            for (i, j) in ((0, 2), (2, 0), (1, 3), (3, 1)):
                mats.append(elementary(4, i, j, x))
            m = elementary(4, 0, 3, x); m[1][2] = x; mats.append(m)        # x_{e1+e2}-type
            m = elementary(4, 3, 0, x); m[2][1] = x; mats.append(m)
            neg = (q - 1) if q != 4 else 1
            m = elementary(4, 0, 1, x); m[3][2] = (neg * x) % q if q != 4 else x; mats.append(m)
            m = elementary(4, 1, 0, x); m[2][3] = (neg * x) % q if q != 4 else x; mats.append(m)
        return projective(q, 4, mats), {3: 25920, 4: 979200}[q]
    cyc = lambda n, cs: tuple({a: c[(c.index(a) + 1) % len(c)] for c in cs for a in c}.get(i, i) for i in range(n))
    if name == 'M11':
        return [cyc(11, [list(range(11))]), cyc(11, [[2, 6, 10, 7], [3, 9, 4, 5]])], 7920
    if name == 'M12':
        return [cyc(12, [list(range(11))]), cyc(12, [[2, 6, 10, 7], [3, 9, 4, 5]]),
                cyc(12, [[0, 11], [1, 10], [2, 5], [3, 7], [4, 8], [6, 9]])], 95040
    raise SystemExit('unknown group ' + name)


def red(w):
    s = []
    for ch in w:
        if s and s[-1] == ch.swapcase():
            s.pop()
        else:
            s.append(ch)
    return ''.join(s)


def words(L):
    out = {}
    for n in range(2, L + 1):
        for t in itertools.product('abAB', repeat=n):
            w = ''.join(t)
            if red(w) != w or w[0] == w[-1].swapcase():
                continue
            wi = w[::-1].swapcase()
            c = min([w[i:] + w[:i] for i in range(n)] + [wi[i:] + wi[:i] for i in range(n)])
            out[c] = n
    return sorted(out, key=lambda w: (len(w), w))


WORDS = words(6)
for name in sys.argv[1:]:
    gens, order = build(name)
    n = len(gens[0]); e = tuple(range(n))
    mul = lambda p, q: tuple(p[i] for i in q)          # first q, then p
    inv = lambda p: tuple(sorted(range(n), key=lambda i: p[i]))
    seen = {e}; frontier = [e]
    while frontier:
        new = []
        for x in frontier:
            for g in gens:
                y = mul(g, x)
                if y not in seen:
                    seen.add(y); new.append(y)
        frontier = new
    assert len(seen) == order, (name, len(seen), order)
    def five(p):
        return p != e and mul(p, mul(p, mul(p, mul(p, p)))) == e
    fives = [p for p in seen if five(p)]
    left = set(fives); reps = []
    allg = list(seen)
    while left:
        a = min(left); reps.append(a)
        for g in allg:
            left.discard(mul(g, mul(a, inv(g))))
    best = {}
    for a in reps:
        A = inv(a)
        for b in fives:
            if mul(a, b) == mul(b, a):
                continue
            B = inv(b); m = {'a': a, 'A': A, 'b': b, 'B': B}; L = 1
            for w in WORDS:
                p = e
                for ch in w:
                    p = mul(p, m[ch])
                if p != e and not five(p):
                    L = len(w) - 1
                    break
            else:
                L = 99
            if L >= 3:                      # is <a, b> a 5-group?  (then it is a quotient of R and of no interest)
                grp = {e}; fr = [e]
                while fr and len(grp) <= 3125:
                    nw = []
                    for x in fr:
                        for g in (a, b):
                            y = mul(g, x)
                            if y not in grp:
                                grp.add(y); nw.append(y)
                    fr = nw
                if len(grp) in (25, 125, 625, 3125):
                    L = '5-group'
            best[L] = best.get(L, 0) + 1
    print('%s: order %d checked, %d elements of order five in %d classes; non-commuting pairs (a a class representative)'
          ' by the largest L with all words of length <= L of order 1 or 5: %s' % (name, order, len(fives), len(reps), dict(sorted(best.items(), key=str))), flush=True)
