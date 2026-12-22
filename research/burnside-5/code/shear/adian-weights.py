# codex-8e3d, #609
"""Exact signed edge certificate. Uses the independent S123 core construction."""
from functools import lru_cache
from pathlib import Path
from runpy import run_path

core = run_path(str(Path(__file__).with_name('adian-cover.py')))
edges, _, turns = core['incidence'](core['fold'](core['words']()))
weights = """
-6 -1 0 -3 -3 9 -1 1 -3 4 0 0 0 2 6 -2 1 -3 0 -6
0 0 -5 2 -1 -1 4 1 3 -1 -2 4 1 -4 4 3 4 -3 -1 1
-1 6 -3 -1 6 -5 0 5 -4 3 2 -4 4 -2 2 5 3 1 -3 3
-1 -3 5 2 -1 4 -1 1 -3 -2 7 -6 1 2 -1 7 -2 -3 7 -4
0 3 -3 2 4 -5 0 1 0 5 1 0 4 -6 2 0 -1 6 2 1
"""
cost = dict(zip(sorted(edges), map(int, weights.split()), strict=True))
assert len(cost) == 100
types = [(1, 1), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4)]
directions = types + [(-x % 5, -y % 5) for x, y in types]


def minimum(scale, offset):
    # Minimum over paths of length at most k, starting with given directed edge.
    low = dict.fromkeys(turns, 0)
    for _ in range(len(turns)+1):
        nxt = {(i, s): min(0, scale*cost[i] + offset
                          + min(low[j, 1-s] for j in turns[i, s].values()))
               for i, s in turns}
        if nxt == low:
            return min(low.values())
        low = nxt
    raise AssertionError('no lower bound certified')


@lru_cache(None)
def large(i, j, s):
    assert i != j
    a, b = turns[i, s], turns[j, s]
    return cost[i] + cost[j] + max([0] + [
        large(a[d], b[d], 1-s) for d in a.keys() & b.keys()])


@lru_cache(None)
def padded(i, s):
    # Hundredths. The padded side costs at most one hundredth per edge.
    return 100*cost[i] + 1 + max([0] + [
        padded(j, 1-s) for d, j in turns[i, s].items()
        if d == 2 or (s == 1 and d == 1)])


@lru_cache(None)
def mixed(i, s, p):
    # Follow the core in a prescribed oriented decagon direction.
    a = turns[i, s]
    return cost[i] + 6 + (max(0, mixed(a[p[s]], 1-s, p)) if p[s] in a else 0)


def junctions():
    # The core goes from i to j at a trivalent vertex of type s.
    for (i, s), row in turns.items():
        for d, j in row.items():
            for p in directions:
                for q in directions:
                    if (p[1-s]+q[1-s]) % 5 or (p[s]+q[s]) % 5 != d:
                        continue
                    backwards = tuple(-x % 5 for x in p)
                    yield mixed(i, 1-s, backwards) + mixed(j, 1-s, q)


print('minimum path costs for 5w-2 and w:', minimum(5, -2), minimum(1, 0))
ll = max(large(i, j, s) for i, s in turns for j in edges if j != i)
lp = max(padded(i, s) for i, s in turns)
ls = max(mixed(i, s, p) for i, s in turns for p in directions)
two = max(junctions())
print('large, padded (hundredths), small, junction:', ll, lp, ls, two)
assert minimum(1, 0) >= -17
assert ll <= 20 and lp <= 2000 and ls <= 20 and two <= 36
