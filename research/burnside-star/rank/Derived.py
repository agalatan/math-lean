# codex-8e3d · #238. The 25-vertex cover of G_8. Python 3.10+.
from itertools import product

K = range(5)
S = (1, -1, 2, -2)


def token(x, y):
    """The rectangle at x,y. Both axes have identity label."""
    return 4*(x-1)+y if x*y else 0


def read(blocks, x, y):
    """Signed rectangle letters for a closed path, each block a^i b^j."""
    start = x, y
    path = []
    for i, j in blocks:
        x = (x+i) % 5
        p = token(x, y)
        y = (y+j) % 5
        q = token(x, y)
        if p:
            path.append(-p)
        if q:
            path.append(q)
    assert (x, y) == start
    return tuple(path)


def norms():
    return [read(((i, j),)*5, x, y) for i, j, x, y in product(S, S, K, K)]


def candidates(powers):
    # Index zero is unused. Eliminate on all 16 rectangle variables.
    pivots = {}
    for path in powers:
        row = [0]*17
        for t in path:
            row[abs(t)] += 1 if t > 0 else -1
        for p in range(1, 17):
            if row[p] % 5 == 0:
                continue
            if p not in pivots:
                pivots[p] = [c*pow(row[p], -1, 5) % 5 for c in row]
                break
            row = [(a-row[p]*b) % 5 for a, b in zip(row, pivots[p])]
    free = [j for j in range(1, 17) if j not in pivots]
    assert len(free) == 6
    result = set()
    for vals in product(K, repeat=len(free)):
        z = [0]*17
        for j, t in zip(free, vals):
            z[j] = t
        for j in sorted(pivots, reverse=True):
            z[j] = -sum(a*b for a, b in zip(z, pivots[j])) % 5
        result.add(tuple(z))
    return result


def translations(z):
    for x, y in product(K, repeat=2):
        def t(i, j):
            return z[token((i+x) % 5, (j+y) % 5)]
        yield (0,)+tuple((t(i, j)-t(0, j)-t(i, 0)+t(0, 0)) % 5
                         for i, j in product(range(1, 5), repeat=2))


def short_loops():
    paths = set()
    for m in range(2, 5):
        for seq in product(S, repeat=2*m):
            if sum(map(abs, seq)) > 8 or sum(seq[::2]) % 5 or sum(seq[1::2]) % 5:
                continue
            blocks = tuple(zip(seq[::2], seq[1::2]))
            for x, y in product(K, repeat=2):
                paths.add(read(blocks, x, y))
    return sorted(paths, key=lambda p: (len(p), p))


def value(z, path):
    return sum(z[t] if t > 0 else -z[-t] for t in path) % 5


def cyclic_quotient(z, paths):
    # Kill the rectangles of character value zero.
    active = {i for i in range(1, 17) if z[i]}
    if not active:
        return True
    # Keep multiplicities. Only a single occurrence can be solved for.
    equations = [tuple(map(abs, path)) for path in paths if not value(z, path)]
    for seed in sorted(active):
        unknown = active-{seed}
        while unknown:
            n = len(unknown)
            for path in equations:
                left = [i for i in path if i in unknown]
                if len(left) == 1:
                    unknown.remove(left[0])
            if len(unknown) == n:
                break
        if not unknown:
            return True
    return False


def check():
    powers = norms()
    loops = short_loops()
    todo = candidates(powers)
    assert (len(powers), len(loops), len(todo)) == (400, 1760, 15625)
    count = 0
    while todo:
        z = min(todo)
        shifts = list(translations(z))
        orbit = {tuple(c*u % 5 for u in t) for t in shifts for c in range(1, 5)}
        assert z in orbit and orbit <= todo
        assert all(value(z, path) == 0 for path in powers)
        assert any(cyclic_quotient(t, loops+powers) for t in shifts)
        todo.difference_update(orbit)
        count += 1
    assert count == 187
    print(len(powers), 'powers,', len(loops), 'loop lists,', count, 'orbits all cyclic after killing short kernel loops')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    check()
