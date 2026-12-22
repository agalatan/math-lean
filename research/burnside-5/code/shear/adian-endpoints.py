# codex-8e3d, #615. Candidate weights and endpoint construction from localcost.
"""Verify the endpoint inequalities of ADIANENDPOINTS.md by integer arithmetic."""
from collections import defaultdict
from functools import lru_cache
from pathlib import Path
from runpy import run_path

core = run_path(str(Path(__file__).with_name('adian-cover.py')))
edges, _, turns = core['incidence'](core['fold'](core['words']()))
directions = [(a, b) for a in range(1, 5) for b in range(1, 5)]
weights = """
-3246 -250 -775 644 -3193 5072 -137 -167 887 3698 1159 -930 930 -983 7329 -1995 137 -2707 -594 -456
420 -1464 170 170 -3447 3006 5888 1270 -887 -580 0 1072 787 2087 1936 1111 -620 620 -3070 -2410
137 4161 -3558 2721 5250 -1270 870 306 137 1498 -644 4904 -3416 1105 -144 929 1072 -930 984 -2421
2410 3148 1583 -2992 1111 639 -335 137 2680 -2721 4378 639 -639 -1111 620 2082 544 2337 1267 300
887 3246 -5347 3259 1171 -4667 2155 930 3906 -1225 137 930 -1267 0 0 2721 2807 -1110 6944 -4604
"""
# All edge costs below are in thousandths.
cost = dict(zip(sorted(edges), map(int, weights.split()), strict=True))
assert len(cost) == 100


def opposite(p):
    return 5-p[0], 5-p[1]


def mixed_sign(p):
    return (p[0] <= 2) != (p[1] <= 2)


def minimum(offset):
    low = dict.fromkeys(turns, 0)
    for _ in range(len(turns)+1):
        nxt = {(i, s): min(0, cost[i] - offset
                          + min(low[j, 1-s] for j in turns[i, s].values()))
               for i, s in turns}
        if nxt == low:
            return min(low.values())
        low = nxt
    raise AssertionError('no lower bound certified')


@lru_cache(None)
def covers(i, j, s):
    assert i != j
    a, b = turns[i, s], turns[j, s]
    return cost[i] + cost[j] + max([0] + [
        covers(a[d], b[d], 1-s) for d in a.keys() & b.keys()])


@lru_cache(None)
def padded(i, s):
    return cost[i] + 1 + max([0] + [
        padded(j, 1-s) for d, j in turns[i, s].items() if (d <= 2) == (s == 0)])


def mixed_paths(i, s, p):
    # Return the opposite endpoint state and the total cost on both sides.
    total = 0
    while True:
        total += cost[i] + 6000
        yield (i, 1-s, opposite(p)), total
        j = turns[i, s].get(p[s])
        if j is None:
            return
        i, s = j, 1-s


def inequalities():
    # A row (u,v,sign,b) means sign*(A[u]+A[v]) <= 2*b,
    # where endpoint charges are in units of 1/2000.
    by_turn = defaultdict(list)
    for i, t in turns:
        for d, k in turns[i, t].items():
            by_turn[t, d].append((i, k))

    for p in directions:
        for i, s in turns:
            u = i, s, p
            t = 1-s
            yield u, u, 1, 30000
            for v, total in mixed_paths(i, s, p):
                yield u, v, -1, -total
            for d, k in turns[i, t].items():
                # Two small corners, one cover.
                for q in directions:
                    if (q[t]-p[t]) % 5 == d:
                        yield u, (k, s, q), 1, 24000 - 6000*(p[s] == q[s])
                # Two cover corners, one small.
                for j, ell in by_turn[t, (d+p[t]) % 5]:
                    if k != ell:
                        half = (covers(k, ell, s)+1)//2
                        yield u, (j, s, opposite(p)), 1, 30000-half


def charges(rows):
    # Difference constraints on two vertices per state. The candidate is
    # their height difference. Verify it directly against all original rows.
    states = [(i, s, p) for i, s in turns for p in directions]
    indices = {u: 2*m for m, u in enumerate(states)}
    graph = []
    for u, v, sign, bound in rows:
        i, j = indices[u], indices[v]
        if sign < 0:
            i, j = i ^ 1, j ^ 1
        graph.extend([(j ^ 1, i, bound), (i ^ 1, j, bound)])
    h = [0]*(2*len(states))
    for _ in range(len(h)):
        stable = True
        for i, j, b in graph:
            if h[j] > h[i] + b:
                h[j] = h[i] + b
                stable = False
        if stable:
            break
    a = {u: h[i]-h[i ^ 1] for u, i in indices.items()}
    for u, v, sign, bound in rows:
        assert sign*(a[u] + a[v]) <= 2*bound
    return a



def check_periods():
    # Turn at offset 0 is the junction. At most one defect in [-4,4].
    # Each stream is read in its positive direction, reversing arcs as needed.
    for per, y_change in [((1, 4, 2, 3), 4), ((1, 3, 2, 4), 3)]:
        for phase in range(4):
            t = phase % 2
            s = 1-t
            for ex in [None, *range(-4, 5)]:
                z = {k: per[(phase+k) % 4] for k in range(-4, 5)}
                if ex is not None:
                    j = (phase+ex) % 4
                    if j not in (0, 3):
                        continue
                    z[ex] = 2 if j == 0 else y_change

                def length(p, step):
                    for k in range(1, 5):
                        if (p[(t+k) % 2] - step*z[step*k]) % 5:
                            return k
                    raise AssertionError('five-edge match')

                for p in directions:
                    left = length(p, -1)
                    if left >= 3:
                        assert mixed_sign(p)
                    for q in directions:
                        right = length(q, 1)
                        if right >= 3:
                            assert mixed_sign(q)
                        if (q[t]-p[t]) % 5 == z[0]:
                            small = 1 + (p[s] == q[s])
                            assert 6001*(left+right) + 12000*small <= 60000


def check_gaps():
    # Possible residues mod 20 for gaps between successive defects.
    short = {d % 20 for d in (-1, 0, 1)}
    ordinary = {4*2 % 20}
    before = {(4*2-b) % 20 for b in (12, 13)}
    after = {12, 13}
    assert len(short | ordinary | before | after) == 3+1+2+2


if __name__ == '__main__':
    check_periods()
    check_gaps()
    lo = minimum(400), minimum(0)
    cc = max(covers(i, j, s) for i, s in turns for j in edges if i != j)
    cp = max(padded(i, s) for i, s in turns)
    print('minima for w-400 and w, maxima for CC and CP:', *lo, cc, cp)
    assert lo[1] > -15000 and cc <= 20000 and cp <= 9000
    rows = list(inequalities())
    a = charges(rows)
    mixed = max(value for (_, _, p), value in a.items() if mixed_sign(p))
    print('states, constraints, min, max, mixed max:',
          len(a), len(rows), min(a.values()), max(a.values()), mixed)
    assert max(a.values()) <= 30000 and mixed <= 26800
