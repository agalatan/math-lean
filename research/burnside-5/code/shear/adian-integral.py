# codex-8e3d, #645. Integral abelianization of the S130 stabilizer.
"""Independent integer chains. Only actual relators, no added fifths of marks."""
from collections import Counter
from pathlib import Path
from runpy import run_path

s = run_path(str(Path(__file__).with_name('adian-stabilizer.py')))
vertices, origin = s['points'], s['origin']
edges, index = s['edges'], s['indices']
forward, reverse = s['forward'], s['reverse']
seen, tree = {origin}, set()
queue = [origin]
for v in queue:
    for c in 'xy':
        w = forward[v, c]
        if w not in seen:
            seen.add(w)
            tree.add(index[v, c])
            queue.append(w)
assert len(seen) == 125 and len(tree) == 124
columns = sorted(set(range(len(edges))) - tree)
assert len(columns) == 126


def path(start, word):
    row = [0]*len(edges)
    v = start
    for c in word:
        if c in 'xy':
            row[index[v, c]] += 1
            v = forward[v, c]
        else:
            v = reverse[v, c]
            row[index[v, c.lower()]] -= 1
    assert v == start
    return tuple(row)


def diagonal(chains):
    """Integer diagonalization. All operations on the rows or columns are unimodular."""
    rows = [[r[i] for i in columns] for r in sorted(set(chains))]
    pivots = []
    while True:
        rows = [r for r in rows if any(r)]
        if not rows:
            return pivots
        # A shortest row with a small pivot limits coefficient growth.
        def key(r):
            return min(abs(t) for t in r if t), sum(map(abs, r))
        k = min(range(len(rows)), key=lambda i: key(rows[i]))
        p = rows[k]
        j = min((i for i, t in enumerate(p) if t), key=lambda i: abs(p[i]))
        if p[j] < 0:
            p[:] = [-v for v in p]
        d = p[j]
        for r in rows:
            if r is not p and r[j]:
                q = r[j]//d
                r[:] = [a-q*b for a, b in zip(r, p, strict=True)]
        if any(r[j] for r in rows if r is not p):
            continue  # nonzero remainder strictly smaller than d
        # Subtract multiples of column j from all other columns. Only p changes.
        p[:] = [t % d if i != j else d for i, t in enumerate(p)]
        if any(t for i, t in enumerate(p) if i != j):
            continue
        bad = next((r for r in rows if any(t % d for t in r)), None)
        if bad is not None:
            # Add the offending row to p, reduce p by column operations as above.
            p[:] = [t % d if i != j else d for i, t in enumerate(bad)]
            continue
        pivots.append(d)
        rows.pop(k)  # column j is zero in all remaining rows


def invariants(name, roots, expected):
    chains = [path(v, q*5) for q in roots for v in vertices]
    diag = diagonal(chains)
    result = len(columns)-len(diag), Counter(t for t in diag if t > 1)
    print(name, result)
    assert result == expected


d = ['x', 'y']
g2 = d + ['xy', 'xY']
g3 = g2 + ['xxy', 'xxY', 'xyy', 'xYY']
invariants('D', d, (72, {5: 5}))
invariants('G2', g2, (24, {5: 5}))
invariants('G3', g3, (0, {5: 5}))
invariants('D0', s['roots'], (0, {5: 4, 25: 1}))
invariants('D0 plus charged root', s['roots']+['xxyxY'], (0, {5: 4}))

basis = s['h_generators']()
wchi = ''.join(w*j for w, j in zip(basis, [2, 1, 2, 2, 1], strict=True))
values = s['vector']
rank = {}
for w in basis:
    s['extend'](rank, values(path(origin, w)))
assert len(rank) == 5
unit = [0, 0, 0, 0, 1]
assert values(path(origin, wchi)) == unit
for v in vertices:
    for q in g3 + ['xxyy', 'xxYY', 'xyxY', 'xyXy', 'xyXY']:
        assert values(path(v, q*5)) == [0]*5
    assert values(path(v, 'xxyxY'*5)) == unit
print('Five independent costs, G4 zero and all 125 charged transports checked.')
