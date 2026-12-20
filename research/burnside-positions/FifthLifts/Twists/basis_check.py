"""Replay triangular free bases over Model3125, without running a search."""
from collections import Counter, defaultdict, deque
from pathlib import Path
import sys

W = "YXyXYxxyXXYxxyXYXyxYxyXYXyxxYXXyxxYXyXYxyx"
E = "YXYxyXyx"
N = 3125


def reduced(word):
    # Collect syllables in C5 * C5. This only uses x^5 = y^5 = 1.
    stack = []
    for c in word:
        a = c.lower()
        d = 1 if c == a else -1
        if stack and stack[-1][0] == a:
            d += stack.pop()[1]
        if d % 5:
            stack.append((a, d % 5))
    return stack


def classify(k, word):
    assert set(word) <= set('xXyY') and word[0].lower() == 'y' and word[-1].lower() == 'x'
    if word in (W, E):
        return 'W' if word == W else 'E'
    if word == word[:len(word)//5] * 5:
        return 'fifth'
    z = 'Xyx' + 'y' * (k % 5) + 'XXYxx'
    for m in (1, 2):
        for n in (1, 2):
            comm = 'Y' * m + z[::-1].swapcase() * n + 'y' * m + z * n
            if reduced(word) == reduced(comm):
                return 'twist'
    raise ValueError(f'Unrecognized relation {word}')


def model(i):
    # Edge labels in the certificates encode t and four digits, with z[4]=0.
    assert 0 <= i < N
    z = [(i // 5**j) % 5 for j in range(1, 6)]
    return (i % 5, tuple((z[-j] - z[1-j]) % 5 for j in range(5)))


def step(q, c):
    # Right multiplication in #163's zero-sum Model3125.
    t, v = q
    a = 1 if c.islower() else -1
    if c.lower() == 'x':
        return ((t + a) % 5, v)
    v = list(v)
    v[-t] = (v[-t] + a) % 5
    v[1-t] = (v[1-t] - a) % 5
    return (t, tuple(v))


def ends(q):
    t, v = q
    return ('x', v), ('y', t, tuple(v[(i-t) % 5] for i in (2, 3, 4)))


def walk(word, q):
    edges = []
    current = q
    for i, c in enumerate(word):
        if word[i-1].lower() != c.lower():
            edges.append(current)
        current = step(current, c)
    assert current == q and len(edges) == len(set(edges))
    for i, e in enumerate(edges):
        assert ends(e)[i%2] == ends(edges[i-1])[i%2]
    return set(edges)


def advance(q, r, letter):
    for power in ('', letter, letter * 2, letter.upper() * 2, letter.upper()):
        t = q
        for c in power:
            t = step(t, c)
        if t == r:
            return power
    raise ValueError('Tree path does not lift')


def paths(tree):
    adj = defaultdict(list)
    for edge in tree:
        a, b = ends(edge)
        adj[a].append((b, edge))
        adj[b].append((a, edge))
    root = ends(model(0))[0]
    queue = deque([root])
    seen = {root: ('', model(0))}
    while queue:
        v = queue.popleft()
        prefix, p = seen[v]
        for u, q in adj[v]:
            if u not in seen:
                seen[u] = (prefix + advance(p, q, v[0]), q)
                queue.append(u)
    assert len(seen) == 1250 and len(tree) == 1249
    return seen


def pivot(name, row, fresh):
    # Some alternative pivots keep the marked conjugators short. Row numbers start at 0.
    plus = {5: 1870, 10: 31, 13: 307, 22: 29}
    minus = {5: 1855, 6: 2180, 16: 1870, 23: 31, 25: 27,
             26: 553, 29: 307, 32: 3033, 36: 83, 60: 107}
    choice = plus if name == 'positive.txt' else minus
    edge = model(choice[row]) if row in choice else min(fresh)
    assert edge in fresh
    return edge


def check(k, name):
    lines = Path(__file__).with_name(name).read_text().splitlines()
    all_edges = {model(i) for i in range(N)}
    assert len(all_edges) == N
    used, pivots, marked = set(), set(), []
    counts = Counter()
    for row, line in enumerate(lines):
        word, i = line.split()
        label = classify(k, word)
        counts[label] += 1
        q = model(int(i))
        edges = walk(word, q)
        assert edges - used
        pivots.add(pivot(name, row, edges - used))
        used.update(edges)
        if label in ('W', 'E'):
            marked.append((label, q))
    assert len(lines) == len(pivots) == 1876 and used == all_edges
    assert marked[0] == ('W', model(0)) and counts['W'] == 1
    routes = paths(all_edges - pivots)
    print(f'k={k:+d}', dict(counts), 'generators', len(marked))
    for label, q in marked:
        prefix, p = routes[ends(q)[0]]
        g = prefix + advance(p, q, 'x')
        target = model(0)
        for c in g:
            target = step(target, c)
        assert target == q
        if '--words' in sys.argv:
            print(f'  {label}   g = {g or "1"}')
    return len(marked)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required. Run Python without -O.')
    assert check(2, 'positive.txt') == 13
    assert check(-2, 'negative.txt') == 15
