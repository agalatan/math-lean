# codex-2f29. A small right-coset proof using three families of relations.
# Run with python3 -B Orbit25.py. No external packages.
from collections import deque


def inv(word):
    return word[::-1].swapcase()


def shift(word, n):
    def inc(ch):
        a = ord('a' if ch.islower() else 'A')
        return chr(a + (ord(ch) - a + n) % 5)
    return ''.join(map(inc, word))


def check():
    # a,...,e denote c_i = t^i c t^(-i). Write y=c_2 t and f=c y.
    # Row relations from [f,c f c^(-1)] = 1 and (c t^s)^5 = 1.
    rels = [shift('cbbdCDCA', i) for i in range(5)]
    rels += [shift('aaaaa', i) for i in range(5)]
    rels += [''.join(shift('a', i*s) for i in range(5)) for s in range(1, 5)]
    scans = sorted({w[i:] + w[:i] for r in rels for w in (r, inv(r))
                    for i in range(len(w))})
    # The five subgroup loops are y^i c y^(-i).
    loops = []
    m = ''
    for i in range(5):
        loops.append(m + shift('a', i) + inv(m))
        m += shift('c', i)
    alphabet = 'abcdeABCDE'
    parent, edges, queue = [], [], deque()

    def fresh():
        n = len(parent)
        if n >= 10000:
            raise RuntimeError('enumeration cap')
        parent.append(n)
        edges.append({})
        return n

    def root(a):
        while parent[a] != a:
            a = parent[a]
        return a

    # Every name denotes a right coset. A common edge label from a common
    # source forces equality of the two targets. Merge only by this rule
    # or by the endpoint of a prescribed loop.
    def merge(a, b):
        pending = [(a, b)]
        while pending:
            x, y = sorted(map(root, pending.pop()))
            if x == y:
                continue
            parent[y] = x
            for g, j in edges[y].items():
                if g in edges[x]:
                    pending.append((edges[x][g], j))
                else:
                    edges[x][g] = j
                queue.append((x, g))

    def put(a, g, b):
        i, j = root(a), root(b)
        if g in edges[i]:
            merge(edges[i][g], j)
        else:
            edges[i][g] = j
            queue.append((i, g))

    def join(a, g, b):
        put(a, g, b)
        put(b, inv(g), a)

    def follow(a, word):
        i = root(a)
        for k, g in enumerate(word):
            if g not in edges[i]:
                return i, k
            i = root(edges[i][g])
        return i, len(word)

    # A fully read relator identifies endpoints. A single missing letter
    # is forced by reading backwards from the other end.
    def deduce():
        while queue:
            i, first = queue.pop()
            i = root(i)
            for w in scans:
                if w[0] != first:
                    continue
                x, k = follow(i, w)
                if k == len(w):
                    merge(x, i)
                else:
                    y, n = follow(i, inv(w[k+1:]))
                    if n == len(w)-k-1:
                        join(x, w[k], y)

    base = fresh()
    for w in loops:
        x, k = follow(base, w)
        for g in w[k:]:
            join(x, g, fresh())
            x = root(edges[root(x)][g])
        merge(x, base)
    deduce()
    i = 0
    while i < len(parent):
        for g in alphabet:
            if root(i) == i and g not in edges[i]:
                join(i, g, fresh())
                deduce()
        i += 1
    if not all(follow(base, g) == (base, 1) for g in alphabet):
        raise RuntimeError('some generator not proved in the subgroup')
    print(len(rels), 'relators,', len(parent), 'names, all generators fix the base')


if __name__ == '__main__':
    check()
