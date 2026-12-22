# codex-8e3d, #597
"""Deductions on right cosets of <x>. Upper bounds only."""
from collections import deque


def index(extra, roots):
    # Every name denotes a true coset. Each edge represents a known equality.
    parent, tab, queue = [], [], deque()
    letters = 'xXyY'
    scans = {a: set() for a in letters}
    for w in [extra] + [r*5 for r in roots]:
        for v in (w, w[::-1].swapcase()):
            for i, t in enumerate(v):
                scans[t].add(v[i+1:]+v[:i])

    def new():
        n = len(tab)
        assert n < 10000
        tab.append({})
        parent.append(n)
        return n

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    def follow(a, t):
        b = tab[find(a)].get(t)
        return None if b is None else find(b)

    def equate(a, b):
        a, b = sorted((find(a), find(b)))
        if a != b:
            parent[b] = a
            for t, c in tab[b].items():
                queue.append((a, t, c))

    def link(a, t, b):
        queue.append((a, t, b))
        while queue:
            i, s, j = queue.popleft()
            i, j = find(i), find(j)
            if not s:
                equate(i, j)
                continue
            v = s.swapcase()
            f, r = follow(i, s), follow(j, v)
            if f is not None:
                equate(f, j)
                continue
            if r is not None:
                equate(r, i)
                continue
            tab[i][s], tab[j][v] = j, i
            # A relator s w at i gives j w = i. Fill at most one gap.
            for w in sorted(scans[s]):
                p, q, lo, hi = j, i, 0, len(w)
                while lo < hi and (k := follow(p, w[lo])) is not None:
                    p, lo = k, lo + 1
                while lo < hi and (k := follow(q, w[hi-1].swapcase())) is not None:
                    q, hi = k, hi - 1
                if hi-lo <= 1:
                    queue.append((p, w[lo:hi], q))

    base = new()
    link(base, 'x', base)
    pos = 0
    while pos < len(tab):
        if find(pos) == pos:
            for t in letters:
                if follow(pos, t) is None:
                    link(pos, t, new())
        pos += 1
    assert all(find(i) == base for i in range(len(tab)))
    assert all(follow(base, t) == base for t in letters)
    return len(tab)


def check():
    x, y, z = 'x', 'y', 'xYxy'
    roots = ['x', 'y', 'xy', 'xyy', 'xYY', 'xY', 'xxy', 'xxY', 'xyxY', 'xyXy', 'xyXY']
    for _ in range(3):
        w = x+y+z+x+z+y
        print(w, 'names', index(w, roots), 'index <= 1')
        x, y, z = y, z, x


if __name__ == '__main__':
    check()
