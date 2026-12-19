"""codex-2f29. Four signed collapses in the ordinary exponent-five group.

Run with Python 3 and assertions enabled. Uses the right coset method of
Burnside5/code/shear/PairedCover.cpp. No input files or dependencies.
"""
from collections import defaultdict

def inv(s):
    return s[::-1].swapcase()

def turn(s, i):
    return ''.join(chr((ord(c.lower()) - 97 + i) % 5 + (65 if c.isupper() else 97))
                   for c in s)

def power(s, k):
    k = (k + 2) % 5 - 2
    return s * k if k >= 0 else inv(s) * (-k)

def simple(s):
    out = ''
    for c in s:
        if out.endswith(c.swapcase()):
            out = out[:-1]
        elif out.endswith(c * 2):
            out = out[:-2] + c.swapcase() * 2
        else:
            out += c
    return out

def rotations(s):
    for i in range(len(s)):
        yield s[i:] + s[:i]

def canonical(s):
    while s:
        t = min(map(simple, rotations(s)), key=lambda w: (len(w), w))
        if len(t) == len(s):
            return min(*rotations(s), *rotations(inv(s)))
        s = t
    return ''

def relations(h, r, k, j):
    rels = set()
    def add(s):
        for i in range(5):
            rels.add(canonical(turn(s, i)))
    # All order-five norms of words of length <= 2.
    for a in 'aA':
        for b in ['', *'abcdeABCDE']:
            for d in range(5):
                add(''.join(turn(a + b, d*i) for i in range(5)))
    rels.discard('')
    rels.update(c*5 for c in 'ABCDE')
    assert len(rels) == 47
    m, v, b = [power(u, k) for u in 'abc']
    v2, vj = power(v, 2), power(v, j)
    A = inv(m) + inv(v2) + m + v2
    x = inv(vj) + power(b, h) + power(v, h) + vj
    for u in [1, 2]:
        add(power(A, u) + power(x, -r*u))
    assert len(rels) == 57
    return sorted(rels, key=lambda w: (len(w), w))

def collapse(rels):
    # A name denotes a true right coset of <a>. Multiple names can have
    # the same meaning. A zero table entry represents an unknown edge.
    alphabet = 'abcdeABCDE'
    parent = [0, 1]
    tab = [{}, {}]
    pending, equal = [], []
    def rep(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a
    def step(a, x):
        return rep(tab[rep(a)].get(x, 0))
    def put(a, x, b):
        a, b = rep(a), rep(b)
        prev = step(a, x)
        if prev == 0:
            tab[a][x] = b
            pending.append((a, x, b))
        elif prev != b:
            equal.append((prev, b))
    def connect(a, x, b):
        put(a, x, b)
        put(b, x.swapcase(), a)
    def merge():
        while equal:
            a, b = sorted(map(rep, equal.pop()))
            if a != b:
                parent[b] = a
                for x, u in tab[b].items():
                    connect(a, x, u)

    # For a known edge a --x--> b, each cyclic relator xw must send
    # b back to a along w. Only the single missing edge or an equality
    # can be deduced, and any unvisited relators cost only deductions.
    tries = defaultdict(dict)
    for s in rels:
        for t in (s, inv(s)):
            for v in rotations(t):
                node = tries[v[0]]
                for x in v[1:1+(len(v)-1)//2]:
                    node = node.setdefault(x, {})
                node.setdefault('', []).append(v[1+(len(v)-1)//2:])
    def visit(a, b, node):
        for x, tail in node.items():
            if x:
                u = step(b, x)
                if u:
                    visit(a, u, tail)
                continue
            for w in tail:
                u, v, i, j = rep(b), rep(a), 0, len(w)-1
                while i <= j and (t := step(u, w[i])):
                    u, i = t, i+1
                while i < j and (t := step(v, w[j].swapcase())):
                    v, j = t, j-1
                if i == j:
                    connect(u, w[i], v)
                elif i > j:
                    equal.append((u, v))
                merge()

    def propagate():
        while pending:
            a, x, b = pending.pop()
            if rep(a) == a and rep(b) == b:
                visit(a, b, tries[x])
                visit(b, a, tries[x.swapcase()])
    connect(1, 'a', 1)
    propagate()
    i = 1
    while i < len(parent):
        if rep(i) == i:
            for x in alphabet:
                if not step(i, x):
                    j = len(parent)
                    assert j <= 100000
                    parent.append(j)
                    tab.append({})
                    connect(i, x, j)
                    propagate()
        i += 1
    # Thus every generator belongs to <a>.
    assert all(step(1, x) == 1 for x in alphabet)
    assert all(rep(j) == 1 for j in range(1, len(parent)))
    return len(parent)-1

if __name__ == '__main__':
    assert __debug__
    for h, r, k, j in [(1, 1, 1, 0), (1, -1, 1, 2), (2, 1, 2, 0), (2, -1, 1, 2)]:
        print((h, r, k, j), collapse(relations(h, r, k, j)), flush=True)
