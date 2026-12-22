# codex-8e3d, #599
"""Fold the second Adian level and measure its tree overlaps."""
from collections import defaultdict, deque
from functools import lru_cache


def words():
    p = q = ['xy', 'xyx', 'xyyx']
    for _ in range(2):
        a, b, c = p
        f, g, h = q
        p = [a+g+c, b+h+a, c+f+b]
        q = [h+b+f, f+c+g, g+a+h]
    return [u+v for u in p for v in q]


def fold(circuits):
    # Fold all coincident outgoing labels, including reversed edges.
    edges, parent = [], [0]
    for w in circuits:
        a = 0
        for i, t in enumerate(w):
            b = len(parent) if i+1 < len(w) else 0
            if b:
                parent.append(b)
            edges.extend([(a, t, b), (b, t.upper(), a)])
            a = b

    def find(i):
        while parent[i] != i:
            i = parent[i]
        return i

    while True:
        graph = defaultdict(dict)
        for i, t, j in edges:
            a = find(i)
            if t not in graph[a]:
                graph[a][t] = find(j)
            b, c = find(graph[a][t]), find(j)
            if b != c:
                parent[max(b, c)] = min(b, c)
                break
        else:
            return graph


def incidence(graph):
    # In a monochromatic chain the indices are residues mod 5.
    # An edge of the bipartite core is a state incident with both colours.
    both = {i for i in graph if {t.lower() for t in graph[i]} == set('xy')}
    assert 0 in both
    turns = {}
    vertices = 0
    for side, t in enumerate('xy'):
        seen = set()
        for i in graph:
            if t.upper() in graph[i]:
                continue
            chain = [i]
            while t in graph[chain[-1]]:
                chain.append(graph[chain[-1]][t])
                assert len(chain) <= 3
            assert not seen.intersection(chain)
            seen.update(chain)
            if len(chain) == 1:
                continue
            vertices += 1
            keep = [(r, j) for r, j in enumerate(chain) if j in both]
            assert len(keep) >= 2
            for r, j in keep:
                turns[j, side] = {(s-r) % 5: k for s, k in keep if s != r}
        assert seen == graph.keys()
    assert len(turns) == 2*len(both)
    return both, vertices, turns


def girth(turns):
    # A cycle closes on the original directed edge, including the final turn.
    best = len(turns) + 1
    for start in turns:
        todo, distance = deque([start]), {start: 0}
        while todo:
            i, s = state = todo.popleft()
            for j in turns[state].values():
                end = j, 1-s
                if end == start:
                    best = min(best, distance[state]+1)
                elif end not in distance:
                    todo.append(end)
                    distance[end] = distance[state]+1
    return best


def max_overlap(edges, turns):
    # The first common edge costs one. Each common turn adds one edge.
    active = set()

    @lru_cache(None)
    def length(i, j, s):
        assert i != j and (i, j, s) not in active
        active.add((i, j, s))
        a, b = turns[i, s], turns[j, s]
        n = 1 + max((length(a[t], b[t], 1-s) for t in a.keys() & b.keys()), default=0)
        active.remove((i, j, s))
        return n

    return max(length(i, j, s) for i in edges for j in edges if i != j for s in range(2))


def padding_overlap(edges, turns):
    # Positive x,y turns of size one with at most one x turn of size two.
    @lru_cache(None)
    def length(i, s, available):
        moves = turns[i, s]
        n = 1
        if 1 in moves:
            n = 1 + length(moves[1], 1-s, available)
        if available and s == 0 and 2 in moves:
            n = max(n, 1 + length(moves[2], 1-s, False))
        return n

    return [max(length(i, s, a) for i in edges for s in range(2)) for a in (False, True)]


def short_checks(edges, turns):
    # The inverse orientation gives the same bound on reversing the path.
    def overlap(a, b):
        @lru_cache(None)
        def length(i, s):
            d = (a, -b)[s] % 5
            m = turns[i, s]
            return 1 + length(m[d], 1-s) if d in m else 1
        return max(length(i, s) for i in edges for s in range(2))

    def occurs(s, pattern):
        current = edges
        for d in pattern:
            current = {turns[i, s][d % 5] for i in current if d % 5 in turns[i, s]}
            s = 1-s
        return bool(current)

    for side in range(2):
        for sign in (-1, 1):
            for r in (1, 2):
                t = 3-r
                for s in (1, 2):
                    pattern = (r, -s, r-t, s, -t)
                    assert not occurs(side, [sign*d for d in pattern])
    return [overlap(a, b) for a in (1, 2) for b in (1, 2)]

if __name__ == '__main__':
    graph = fold(words())
    edges, vertices, turns = incidence(graph)
    cycle, piece = girth(turns), max_overlap(edges, turns)
    print('states, edges, vertices, rank:', len(graph), len(edges), vertices, len(edges)-vertices+1)
    print('girth, maximum overlap:', cycle, piece)
    assert (len(graph), len(edges), vertices) == (144, 100, 96)
    assert (cycle, piece) == (30, 20)
    assert 6*piece < 5*cycle
    runs = padding_overlap(edges, turns)
    print('padding overlap, zero or one doubled x:', runs)
    assert runs == [6, 8]
    short = short_checks(edges, turns)
    print('short overlaps:', short, 'and 16 forbidden junctions absent')
    assert short == [3, 3, 3, 2]
