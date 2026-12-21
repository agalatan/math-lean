# codex-8e3d · #222. Exact short-support test for Seven.md.
# Python >= 3.10, standard library. Run with assertions enabled.
from collections import Counter, defaultdict
from itertools import combinations, product

seeds = ('AABAbb', 'AABAb', 'AABBaB')
words = seeds + tuple(q.translate(str.maketrans('bB', 'Bb')) for q in seeds)
points = list(product(range(5), repeat=3))
origin = points[0]
e = {-1: (1, 4, 0), 0: (1, 0, 0), 1: (0, 1, 0), 2: (0, 0, 1), 3: (3, 0, 4)}
drift = {0: (4, 4, 0), 1: (0, 4, 0), 2: origin, 3: (0, 0, 1)}


def add(x, y, t=1):
    return tuple((a+t*b) % 5 for a, b in zip(x, y))


def turns(q):
    runs = []
    i = 0
    for c in q*5:
        if c in 'Aa':
            i = (i + (1 if c == 'A' else -1) + 1) % 5 - 1
        else:
            assert c in 'bB'
            n = 1 if c == 'b' else -1
            if runs and runs[-1][0] == i:
                n += runs.pop()[1]
            if n % 5:
                runs.append((i, n))
    assert i == 0
    return runs


def trace(q, x):
    start = x
    runs = turns(q)
    for k, (i, n) in enumerate(runs):
        prev = runs[k-1][0]
        for j in range(min(prev, i)+1, max(prev, i)+1):
            point = min(add(x, drift[j], r) for r in range(5))
            yield (j, point), 1 if i > prev else -1
        x = add(x, e[i], n)
    assert x == start


# Each cell consists of one word and one point.
cells = {(q, x): list(trace(q, x)) for q in words for x in points}
assert len(cells) == 750
for q in words:
    assert Counter(j for (j, _), _ in cells[q, origin]) == {0: 4, 1: 6, 2: 6, 3: 4}


def private_test():
    # Keep unsigned multiplicities. Only use edges with nonzero drift.
    at = defaultdict(set)
    support, once = {}, {}
    for c, path in cells.items():
        counts = Counter(r for r, _ in path if r[0] != 2)
        support[c] = set(counts)
        once[c] = {r for r, n in counts.items() if n == 1}
        for r in counts:
            at[r].add(c)

    def visit(chosen, single, used):
        assert single, chosen
        if len(chosen) == 3:
            return
        r = min(single, key=lambda a: (len(at[a]), a))
        for c in at[r] - chosen:
            visit(chosen | {c}, (single - support[c]) | (once[c] - used), used | support[c])

    for q in words:
        c = (q, origin)
        visit({c}, once[c], support[c])


def column(c):
    # Signed incidences with one more row for the root total.
    m = Counter({c[0]: 1})
    for r, s in cells[c]:
        m[r] += s
    return {r: v % 5 for r, v in m.items() if v % 5}


columns = {c: column(c) for c in cells}
row_order = {r: i for i, r in enumerate(dict.fromkeys(r for v in columns.values() for r in v))}


def weighted_test(types):
    # Exact type set. Translate the support to contain (types[0], origin).
    keys = [c for c in cells if c[0] in types]
    assert keys[0] == (types[0], origin)
    labels = {}
    at = defaultdict(list)
    masks = []
    for i, c in enumerate(keys):
        mask = 0
        for r in columns[c]:
            bit = labels.setdefault(r, 1 << len(labels))
            at[bit].append(i)
            mask |= bit
        masks.append(mask)
    middle = sum(v for r, v in labels.items() if isinstance(r, tuple) and r[0] == 2)
    assert max(m.bit_count() for m in masks) <= 21
    assert max((m & middle).bit_count() for m in masks) <= 6

    def index(rows):
        preferred = (rows & middle) or rows
        return preferred & -preferred

    def visit(picks, single, used, banned):
        left = 7 - len(picks)
        if not single:
            selected = [keys[j] for j in picks]
            assert rank(selected) == len(selected), selected
            if left == 0:
                return
            choices = range(len(keys))
        else:
            if single.bit_count() > 21*left or (single & middle).bit_count() > 6*left:
                return
            choices = at[index(single)]
        need = sum(2 if not used & labels[q] else int(bool(single & labels[q])) for q in types)
        if need > left:
            return
        for i in choices:
            if banned >> i & 1:
                continue
            banned |= 1 << i  # exclude this choice in later sibling branches
            bit = labels[keys[i][0]]
            if need == left and used & bit and not single & bit:
                continue
            m = masks[i]
            remaining = (single & ~m) | (m & ~used)
            if left == 1 and remaining:
                continue
            if left == 2 and remaining:
                if not any(not (remaining & ~masks[k] or masks[k] & ~(used | m))
                           for k in at[index(remaining)]):
                    continue
            visit(picks+(i,), remaining, used | m, banned)

    visit((0,), masks[0], masks[0], 1)


def rank(keys, moving_only=False):
    pivots = {}
    for c in keys:
        v = columns[c].copy()
        if moving_only:
            v = {r: a for r, a in v.items() if isinstance(r, tuple) and r[0] != 2}
        while v:
            i = min(v, key=row_order.get)
            if i not in pivots:
                pivots[i] = v
                break
            u = pivots[i]
            t = v[i] * pow(u[i], -1, 5)
            for j, a in u.items():
                v[j] = (v.get(j, 0) - t*a) % 5
                if not v[j]:
                    del v[j]
    return len(pivots)


def two_lines():
    points_on_lines = {(0, 0, i) for i in range(5)} | {(0, i, -i % 5) for i in range(5)}
    positive = [(q, x) for q in seeds for x in sorted(points_on_lines)]
    reflected = [(q.translate(str.maketrans('bB', 'Bb')), add((0, 3, 0), x, -1))
                 for q, x in positive]
    small = positive + reflected
    assert len(set(small)) == 54
    assert rank(small, True) == rank(cells, True) == 54
    print('Moving cuts: rank 54 on the two lines and reflections, 54 on all cells')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    two_lines()
    private_test()
    print('Private edge through three cells')
    for n in range(1, 4):
        cases = list(combinations(words, n))
        for subset in cases:
            weighted_test(subset)
        print('Type count', n, 'subsets', len(cases), 'independent through seven cells')
