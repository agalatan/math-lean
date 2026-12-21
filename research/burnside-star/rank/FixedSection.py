# research/burnside-star/rank/FixedSection.py
# codex-2127 · #226. Folds on sets of ordinary cosets, Python 3.10+.
from collections import defaultdict
from itertools import product

from Sections import four, reflect, root
from Seven import add, drift, e, origin, turns

# Signed integers ±(i+2) stand for b_i and its inverse.
letters = tuple(range(1, 6)) + tuple(range(-5, 0))
# 0,1,2,3 index the four points in Sections (1). Add 4 for reflections.
starts = (0, 3, 5, 6)


def inverse(word):
    return tuple(-i for i in reversed(word))


def reduce_word(word):
    stack = []
    for i in word:
        if stack and stack[-1] == -i:
            stack.pop()
        else:
            stack.append(i)
    return tuple(stack)


def power(i, t):
    return (i,)*t if t <= 2 else (-i,)*(5-t)


def offset(j, t):
    # s_2^t s_j^{-t}
    return (power(-3, t)+power(-2, t), power(-3, t), (), power(4, t))[j]


def shear(word, t):
    # The five factor conjugators of T^t, in order.
    by = (offset(0, t), offset(0, t), (), (), offset(3, t))
    result = ()
    for i in word:
        w = by[abs(i)-1]
        result += w+(i,)+inverse(w)
    return reduce_word(result)


def crossings():
    # Keep every occurrence, even if its coefficient later cancels.
    rows = defaultdict(list)
    assert root == 'AABAb'
    assert four == (((2, 2, 0), 1), ((1, 0, 3), 1),
                    ((2, 1, 3), -1), ((1, 1, 0), -1))
    runs = turns(root)
    assert all(abs(n) == 1 for i, n in runs)
    word = tuple((i+2)*n for i, n in runs)
    for index, (x, coeff) in enumerate(four):
        y = x
        for k, (i, n) in enumerate(runs):
            prev = runs[k-1][0]
            sign = coeff if i > prev else -coeff
            w = word[:k] if 2*k <= len(word) else inverse(word[k:])
            for j in range(min(prev, i)+1, max(prev, i)+1):
                for v, point, s, p in ((index, y, sign, w),
                                       (index+4, reflect(y), -sign, tuple(-a for a in w))):
                    label = min(add(point, drift[j], t) for t in range(5))
                    rows[j, label].append((v, point, s, p))
            y = add(y, e[i], n)
        assert y == x
    return rows


def constraints():
    rows = crossings()
    # The singleton at the empty prefix gives T-invariance of each set.
    assert {ls[0][0] for (j, _), ls in rows.items()
            if j == 2 and len(ls) == 1 and not ls[0][3]} == set(range(8))
    for (j, _), ls in sorted(rows.items()):
        x, y, sign, w = ls[0]
        if x not in starts:
            continue
        if j == 2 and len(ls) == 1:
            t, path, end = None, shear(w, 1)+inverse(w), x
        elif j != 2 and len(ls) == 2:
            end, other, s, p = ls[1]
            assert end in starts and s == -sign
            t, = (r for r in range(5) if add(y, drift[j], r) == other)
            path = shear(w, t)+offset(j, t)+inverse(p)
        else:
            continue
        yield x, t, path, end


def equations():
    for x, _, path, end in constraints():
        for r in range(5):
            yield x, shear(path, r), end


def relations():
    # (w a^{-r})^5, rewritten on the five factors.
    result = set()
    for n in (1, 2):
        for w in product(letters, repeat=n):
            for r in range(5):
                rel = tuple((1 if i > 0 else -1)*((abs(i)-1+j*r) % 5+1)
                            for j in range(5) for i in w)
                for k in range(len(rel)):
                    result.add(rel[k:]+rel[:k])
    return sorted(result, key=lambda a: (len(a), a))


class Graph:
    def __init__(self):
        self.parent = list(range(8))
        self.arcs = set()
        self.next = {}

    def new(self):
        self.parent.append(len(self.parent))
        return len(self.parent)-1

    def find(self, v):
        while self.parent[v] != v:
            self.parent[v] = self.parent[self.parent[v]]
            v = self.parent[v]
        return v

    def identify(self, u, v):
        x, y = self.find(u), self.find(v)
        if x == y:
            return False
        self.parent[max(x, y)] = min(x, y)
        return True

    def path(self, u, word, v):
        for i in word:
            w = self.new()
            self.arcs.add((u, i, w))
            u = w
        self.identify(u, v)

    def fold(self):
        # Rebuild until equal sources and labels always have equal targets.
        while True:
            changed = False
            self.next = {}
            for u, i, v in self.arcs:
                x, y = self.find(u), self.find(v)
                for a, b, c in ((x, i, y), (y, -i, x)):
                    previous = self.next.setdefault((a, b), c)
                    changed |= self.identify(previous, c)
            if not changed:
                return

    def vertices(self):
        return set(self.next.values())

    def close(self, rels):
        while True:
            self.fold()
            changed = False
            for v in self.vertices():
                for word in rels:
                    u = v
                    for i in word[:-1]:
                        u = self.next.get((u, i))
                        if u is None:
                            break
                    else:
                        target = self.next.get((u, word[-1]))
                        if target is None:
                            self.arcs.add((u, word[-1], v))
                            changed = True
                        else:
                            changed |= self.identify(target, v)
            if not changed:
                return

    def extend(self):
        for v in self.vertices():
            for i in letters:
                if (v, i) not in self.next:
                    self.arcs.add((v, i, self.new()))


def weighted_loops():
    arcs = defaultdict(list)
    for x, t, path, end in constraints():
        if t is None:  # no singleton rule for arbitrary coefficients
            continue
        for k in range(5):
            a, b = (x, (k+t) % 5), (end, k)
            h = shear(path, k)
            arcs[a].append((b, h))
            arcs[b].append((a, inverse(h)))
    queue = [(0, 0)]
    paths = {queue[0]: ()}
    loops = set()
    for a in queue:
        for b, w in arcs[a]:
            if b not in paths:
                paths[b] = reduce_word(paths[a]+w)
                queue.append(b)
            h = reduce_word(paths[a]+w+inverse(paths[b]))
            if h:
                loops.add(min(h, inverse(h)))
    assert set(paths) == set(product(starts, range(5)))
    return sorted(loops)


def check():
    g = Graph()
    for x, word, y in equations():
        g.path(x, word, y)
    rels = relations()
    g.close(rels)
    print('After the first closure:', len(g.vertices()), 'vertices')
    g.extend()
    g.close(rels)
    # The coarse coordinates enter only as an independent final check.
    queue = [g.find(0)]
    coords = {queue[0]: four[0][0]}
    for v in queue:
        for i in letters:
            w = g.next[v, i]
            assert g.next[w, -i] == v
            y = add(coords[v], e[abs(i)-2], 1 if i > 0 else -1)
            if w not in coords:
                queue.append(w)
                coords[w] = y
            assert coords[w] == y
    assert set(queue) == g.vertices()
    assert len(queue) == len(set(coords.values())) == 125
    for v in starts:
        x = four[v % 4][0]
        assert coords[g.find(v)] == (reflect(x) if v >= 4 else x)
    print('Complete graph:', len(queue), 'vertices,', len(g.next)//2, 'positive transitions')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    import sys
    if sys.argv[1:] == ['--loops']:
        import json
        print(json.dumps(weighted_loops()))
    else:
        check()
