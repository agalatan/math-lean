# codex-8e3d · #226. Exact folding check for the rank-29 test in Sections.md.
from collections import Counter, defaultdict

from Sections import insert, reflect, root, signed_column
from Seven import add, drift, e, origin, points, turns


def cut(j, x):
    return min(add(x, drift[j], s) for s in range(5))


def crossings():
    # A signed integer ±(i+2) encodes b_i or its inverse.
    events = defaultdict(list)
    runs = turns(root)
    prefix, h = (), origin
    for k, (i, n) in enumerate(runs):
        p = runs[k-1][0]
        for j in range(min(p, i)+1, max(p, i)+1):
            if j == 2:
                continue
            for x in points:
                y = add(x, h)
                sign = 1 if i > p else -1
                events[j, cut(j, y)].append((x, sign, y, prefix))
                events[j, cut(j, reflect(y))].append((x, -sign, reflect(y), None))
        prefix += ((i+2)*(1 if n > 0 else -1),) * abs(n)
        h = add(h, e[i], n)
    assert h == origin
    return events


def forced():
    rows = defaultdict(dict)
    for x in points:
        for r, a in signed_column(root, x).items():
            rows[r][x] = a
    pivots = {}
    for row in rows.values():
        insert(pivots, row)
    assert len(pivots) == 29

    groups, used = defaultdict(list), Counter()
    for r, events in crossings().items():
        j, _ = r
        occurrences, total = Counter(), Counter()
        for x, sign, _, _ in events:
            occurrences[x] += 1
            total[x] += sign
        assert {x: a % 5 for x, a in total.items() if a % 5} == rows[r]
        if not rows[r]:
            continue
        outside = {}
        for v in pivots.values():
            insert(outside, {x: a for x, a in v.items() if x not in occurrences})
        if len(outside) != 28:
            continue
        used[j] += 1
        for x, _, y, prefix in events:
            if prefix is not None and occurrences[x] == 1:
                groups[j, y].append((x, prefix))
    assert used == {0: 24, 1: 20, 3: 24}
    print('AABAb rank 29, usable rows by cut:', dict(sorted(used.items())))
    return groups


def fold(groups):
    # A vertex represents a set of ordinary right cosets. Fold only by
    # right cancellation, b_i^5 = 1 and b_-1 b_0 b_1 b_2 b_3 = 1.
    starts = {x: i for i, x in enumerate(points)}
    parent = list(range(len(starts)))
    arcs = set()

    def new():
        parent.append(len(parent))
        return len(parent)-1

    def rep(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    def join(v, w):
        v, w = rep(v), rep(w)
        if v == w:
            return False
        parent[max(v, w)] = min(v, w)
        return True

    def path(v, word, end):
        for a in word:
            w = new()
            arcs.add((v, a, w))
            v = w
        join(v, end)

    for terms in groups.values():
        end = new()
        for x, word in terms:
            path(starts[x], word, end)
    for v in starts.values():
        path(v, (1, 2, 3, 4, 5), v)

    while True:
        action = {}
        changed = False
        for u, a, v in arcs:
            for x, label, y in ((rep(u), a, rep(v)), (rep(v), -a, rep(u))):
                if (x, label) in action:
                    changed |= join(y, action[x, label])
                else:
                    action[x, label] = y
        if changed:
            continue
        for u, a in action:
            v = u
            for _ in range(4):
                if (v, a) not in action:
                    break
                v = action[v, a]
            else:
                if (v, a) in action:
                    changed |= join(u, action[v, a])
                else:
                    arcs.add((v, a, u))
                    changed = True
        if not changed:
            break

    for x, u in starts.items():
        assert rep(u) == u
        for i in range(-1, 4):
            assert action[u, i+2] == starts[add(x, e[i])]
    print('Forced transitions:', len(starts)*5, 'of 625')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    fold(forced())
