"""Words: the shear extension on words, pentagon words, and reduction by fifth powers.

D = <a, b | b^5>; elements of D x| <s> are pairs (word, k) = word * s^k with s w s^-1 = sigma(w).
`solve` looks for a derivation of a cyclic word to the empty word by moves that replace more than half
(or, with ties=True, at least half) of a fifth power by the inverse of its complement.
"""
from collections import deque
import re


def inv(t):
    return t[::-1].swapcase()


def red(t):
    s = []
    for c in t:
        if s and s[-1] == c.swapcase():
            s.pop()
        else:
            s.append(c)
    return ''.join(s)


def modb(t):
    """free reduction and reduction of runs of b modulo five (to exponents -2..2)"""
    while True:
        t = red(t)
        u = re.sub('b+|B+', lambda m: ['', 'b', 'bb', 'BB', 'B'][((1 if m.group()[0] == 'b' else -1) * len(m.group())) % 5], t)
        if u == t:
            return t
        t = u


def sigma(t, k=1):
    k %= 5
    im = {'a': 'a' + 'B' * k, 'A': 'b' * k + 'A', 'b': 'b', 'B': 'B'}
    return ''.join(im[c] for c in t)


def smul(x, y):
    return modb(x[0] + sigma(y[0], x[1])), (x[1] + y[1]) % 5


def sinv(x):
    k = (-x[1]) % 5
    return modb(sigma(inv(x[0]), k)), k


def spow(x, n):
    r = ('', 0)
    for _ in range(n):
        r = smul(r, x)
    return r


def u(i, e=1):
    """u_i^e with u_i = a^-i s a^i; indices are reduced to -2..2 (legitimate only modulo a^5)"""
    i = (i + 2) % 5 - 2
    left = 'A' * i if i >= 0 else 'a' * (-i)
    r = smul((left, 0), ('', e % 5))
    return smul(r, (inv(left), 0))


def pent(word):
    """word: list of (i, e) -> element of D x| <s>"""
    r = ('', 0)
    for i, e in word:
        r = smul(r, u(i, e))
    return r


def cyc(t):
    t = red(t)
    i = 0
    while 2 * i < len(t) - 1 and t[i] == t[len(t) - 1 - i].swapcase():
        i += 1
    return t[i:len(t) - i]


def canon(t):
    return min(t[i:] + t[:i] for i in range(len(t))) if t else ''


def neighbors(t, ties=False, maxroot=None):
    n = len(t)
    for m in range(1, (2 * n) // 5 + 1 if maxroot is None else min(maxroot, (2 * n) // 5) + 1):
        for i in range(n):
            a = t[i:] + t[:i]
            if a[0] == a[m - 1].swapcase():
                continue            # the root must be cyclically reduced
            k = m
            while k < min(n, 5 * m) and a[k] == a[k - m]:
                k += 1
            if 2 * k < 5 * m or (2 * k == 5 * m and not ties):
                continue
            p = a[:m]
            yield cyc(inv((p * 5)[k:]) + a[k:]), (i, p, k)


def solve(t, ties=False, cap=200000, maxlen=None, maxroot=None):
    """breadth-first search; returns the list of moves or None"""
    t = cyc(t)
    if not t:
        return []
    maxlen = maxlen or len(t)
    queue = deque([(t, ())])
    seen = {canon(t)}
    while queue and len(seen) < cap:
        v, path = queue.popleft()
        for w, step in neighbors(v, ties, maxroot):
            if not w:
                return list(path) + [step]
            if len(w) > maxlen:
                continue
            c = canon(w)
            if c in seen:
                continue
            seen.add(c)
            queue.append((w, path + (step,)))
    return None


if __name__ == '__main__':
    J1 = 'aabAABaBBabAbbABababABABaBabAbABabbabABBAB'
    J2 = 'aabABABaBBabAbABababABBABaBabAABabbabAbbAB'
    g1 = pent([(-2, 1), (-1, 4), (1, 1), (0, 1)])
    g2 = pent([(-2, 1), (-1, 3), (1, 1), (0, 2)])
    assert g1 == ('aabAAB', 2) and g2 == ('aabABAB', 2), (g1, g2)
    assert spow(g1, 5) == (J1, 0) and spow(g2, 5) == (J2, 0)
    # Lemma "inner" of Burnside-Pentagon: f0+ commutes with f2-, by two fifth powers
    fp = pent([(-1, 1), (0, 4), (1, 1)]); fm = pent([(-2, 1), (2, 4), (1, 1)])
    c = smul(smul(fp, fm), smul(sinv(fp), sinv(fm)))
    assert c[1] == 0
    print('commutator [f0+, f2-]:', c[0], solve(c[0]))
    assert solve(J1) is None      # the control: strict moves do not reduce J1
    print('ok')
