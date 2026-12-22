"""The 5-covering group R* = F/[M,F]M^5 of R = F/M (F free on a, b), by the standard tails construction.

Every relation of the power-commutator presentation of R that is not a definition gets a new central generator
of order five (a "tail"):   x_i^5 = p_i,   x_j x_i = x_i x_j w_ji c_ji.   The consistency relations
(x_k x_j) x_i = x_k (x_j x_i),  x_j^5 x_i = x_j^4 (x_j x_i),  x_j x_i^5 = (x_j x_i) x_i^4,  x_i^5 x_i = x_i x_i^5
are linear relations between the tails; K = F_5^tails / relations is the kernel of R* -> R (the 5-multiplicator).
A word in a, b evaluates to (element of R, vector of K).  For a word that is trivial in R the vector is its class
in M/[M,F]M^5: it is zero exactly when the word is a product of conjugates of ... nothing: when it lies in
[M,F]M^5.

K is spanned by the fifth powers (R*/<fifth powers> has exponent five, so it is R), so each test word is a
combination of fifth powers there; which ones is the first layer of any certificate.
"""
import json, sys, itertools
from pathlib import Path

REL = {tuple(k): t for k, t in json.loads((Path(__file__).parent / 'hww.json').read_text())}
N = 34
DEF = {}
for (j, i), t in sorted(REL.items()):
    if len(t) == 1 and t[0] not in DEF:
        DEF[t[0]] = (j, i)
DEFPAIRS = set(DEF.values())
TAIL = {}
for i in range(1, N + 1):
    TAIL[('p', i)] = len(TAIL)
for j in range(2, N + 1):
    for i in range(1, j):
        if (j, i) not in DEFPAIRS:
            TAIL[('c', j, i)] = len(TAIL)
T = len(TAIL)
CT = {(k[1], k[2]): v for k, v in TAIL.items() if k[0] == 'c'}
PT = [None] + [TAIL[('p', i)] for i in range(1, N + 1)]


def _append(normal, tv, i):
    cut = len(normal)
    while cut and normal[cut - 1] > i:
        cut -= 1
    tail = normal[cut:]
    del normal[cut:]
    if cut >= 4 and normal[cut - 4] == i:
        del normal[-4:]
        tv[PT[i]] += 1
    else:
        normal.append(i)
    for j in tail:
        if not normal or normal[-1] < j:
            normal.append(j)
        else:
            _append(normal, tv, j)
        t = CT.get((j, i))
        if t is not None:
            tv[t] += 1
        for k in REL.get((j, i), ()):
            if not normal or normal[-1] < k:
                normal.append(k)
            else:
                _append(normal, tv, k)


def collect(letters, start=None):
    """collect a sequence of generator indices; returns (normal list, tail vector)"""
    normal, tv = (list(start[0]), list(start[1])) if start else ([], [0] * T)
    for i in letters:
        _append(normal, tv, i)
    return normal, [x % 5 for x in tv]


def mul(x, y):
    n, tv = collect(y[0], x)
    return n, [(u + v) % 5 for u, v in zip(tv, y[1])]


LETTERS = {'a': [1], 'b': [2], 'A': [1] * 4, 'B': [2] * 4}
# in R*, a^-1 is not a^4: a^4 = a^-1 p_1.  Words with capitals are evaluated with true inverses below.


class Span:
    """row space over F_5 with reduction"""
    def __init__(self, dim):
        self.dim, self.rows = dim, {}          # pivot -> row (normalised, reduced against earlier pivots lazily)

    def reduce(self, v):
        v = list(v)
        for p in sorted(self.rows):
            k = v[p]
            if k:
                r = self.rows[p]
                v = [(a - k * b) % 5 for a, b in zip(v, r)]
        return v

    def add(self, v):
        v = self.reduce(v)
        p = next((i for i, t in enumerate(v) if t), None)
        if p is None:
            return False
        k = pow(v[p], -1, 5)
        v = [(a * k) % 5 for a in v]
        for q, r in self.rows.items():
            if r[p]:
                c = r[p]
                self.rows[q] = [(a - c * b) % 5 for a, b in zip(r, v)]
        self.rows[p] = v
        return True

    def rank(self):
        return len(self.rows)


def consistency():
    sp = Span(T)

    def diff(w1, w2pre, w2post):
        """collect w1 left to right; collect w2post first, then w2pre followed by its normal form"""
        n1, t1 = collect(w1)
        n2, t2 = collect(w2post)
        n3, t3 = collect(list(w2pre) + n2, ([], t2))
        assert n1 == n3
        sp.add([(u - v) % 5 for u, v in zip(t1, t3)])

    for i in range(1, N + 1):
        diff([i] * 6, [i], [i] * 5)
        for j in range(i + 1, N + 1):
            diff([j] * 5 + [i], [j] * 4, [j, i])
            diff([j] + [i] * 5, [j], [i] * 5)
            # the second test word, bracketed the other way round:  (x_j x_i) x_i^4  against  x_j (x_i^5)
            for k in range(j + 1, N + 1):
                diff([k, j, i], [k], [j, i])
    return sp


_cache = Path(__file__).parent / 'cover_relations.json'


def relations():
    if _cache.exists():
        d = json.loads(_cache.read_text())
        sp = Span(T)
        sp.rows = {int(p): r for p, r in d.items()}
        return sp
    return consistency()


class Cover:
    def __init__(self, sp=None):
        self.sp = sp or consistency()
        self.free = [i for i in range(T) if i not in self.sp.rows]      # coordinates of K
        self.m = len(self.free)
        self.ainv = self._inverse(1)
        self.binv = self._inverse(2)
        self.let = {'a': ([1], [0] * T), 'b': ([2], [0] * T), 'A': self.ainv, 'B': self.binv}

    def _inverse(self, i):
        e = [0] * T
        e[PT[i]] = 4                 # x^-1 = x^4 p^-1
        return [i] * 4, e

    def ev(self, word):
        """(normal form in R, vector in K) of a word in a, b, A, B"""
        n, tv = [], [0] * T
        for ch in word:
            l, e = self.let[ch]
            n, tv = collect(l, (n, tv))
            tv = [(u + v) % 5 for u, v in zip(tv, e)]
        tv = self.sp.reduce(tv)
        return n, tuple(tv[i] for i in self.free)

    def kvec(self, word):
        n, k = self.ev(word)
        assert not n, 'the word is not trivial in R'
        return k


if __name__ == '__main__':
    sp = consistency()
    print('tails', T, 'relations of rank', sp.rank(), 'dim K =', T - sp.rank(), flush=True)
    C = Cover(sp)
    one = C.ev('aA'); assert one == ([], (0,) * C.m), one
    assert C.ev('abAB' + 'baBA')[1] == (0,) * C.m
    J1 = 'aabAABaBBabAbbABababABABaBabAbABabbabABBAB'
    J2 = 'aabABABaBBabAbABababABBABaBabAABabbabAbbAB'
    for name, w in (('a^5', 'aaaaa'), ('b^5', 'bbbbb'), ('(ab)^5', 'ab' * 5), ('J1', J1), ('J2', J2)):
        n, k = C.ev(w)
        print(name, 'trivial in R:', not n, 'vector in K: weight', sum(1 for x in k if x), flush=True)
