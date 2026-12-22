# research/burnside-factors/Midpoints.py
"""codex-2127, #489. Python 3.10+ and NumPy. Argument is compiled Midpoints.cpp."""
from collections import Counter
from itertools import combinations, permutations, product
from subprocess import run
import sys
import numpy as np
from Partial import cosets, enumerate_group, evaluate, inv, plane

F = range(5)
V = set(product(F, repeat=2))
vertical = [{(a, y) for y in F} for a in F]
lines = vertical + [{(x, (a*x+b) % 5) for x in F} for a,b in V]


def norm(n):
    return (n+2) % 5 - 2


def det(u, v):
    return u[0]*v[1] - u[1]*v[0]


def subtract(u, v):
    return (u[0]-v[0], u[1]-v[1])


def frames():
    # Coordinates in each projection. Labels 0,1 are the distinguished
    # pair. Labels 2,3,4 are their respective third points in R,L,M.
    # Sort the three ratios and reverse the pair if 2 outnumbers -1.
    options = sorted((V - {(0,1)}) - {(x,0) for x in F})
    assert len(options) == 19
    base = [(0,0), (1,0)]
    for j,i,a in [(-1,-1,-1), (-1,-1,2), (-1,-1,-2), (-1,-2,2)]:
        for B,E,K in product(options, repeat=3):
            yield (base + [(j,0), (0,1), B],
                   base + [(0,1), (i,0), E],
                   base + [(0,1), K, (a,0)])


def recode(P, x, y, z, basis, other):
    # Return the third-point ratio and the two coordinates of 'other'
    # after changing origin to x and taking y,basis as coordinate points.
    def delta(j):
        return subtract(P[j], P[x])
    u, v = delta(y), delta(basis)
    D = pow(det(u,v), -1, 5)
    assert det(u,delta(z)) % 5 == 0
    return (norm(det(delta(z),v)*D), norm(det(delta(other),v)*D),
            norm(det(u,delta(other))*D))


def changes(frame):
    for h,l,m in permutations(range(3)):
        for x,y in [(0,1),(1,0)]:
            j,b,c = recode(frame[h], x,y,h+2,l+2,m+2)
            i,e,f = recode(frame[l], x,y,l+2,h+2,m+2)
            a,k,d = recode(frame[m], x,y,m+2,h+2,l+2)
            yield (j,i,a,k,d,e,f,b,c)


def midpoint(binary):
    cases = {tuple(sorted(set(changes(frame)))) for frame in frames()}
    data = []
    for case in sorted(cases):
        data.append(str(len(case)))
        data.extend(' '.join(map(str, row)) for row in case)
    result = run([binary], input='\n'.join(data)+'\n', text=True,
                 stdout=-1, check=True)
    assert int(result.stdout) == len(cases)
    print('Excluded frame orbits', len(cases))


def shared():
    m = 'UUuvuv'
    table = cosets(['u'], [m+'v'+inv(m)+'V'] +
                   [w*5 for w in ['u','v','uv','uV','uuv','uuV']], 'uUvV')
    group, centre = enumerate_group(table, 3125)
    keys = {z.tobytes() for z in centre}
    one, U, r = (evaluate(table,w) for w in ['', 'U', 'uv'])
    M = plane(table,'v',m)

    def central_mod_centre(x):
        for y in (U,r):
            if x[y[np.argsort(x)[np.argsort(y)]]].tobytes() not in keys:
                return False
        return True

    second = [x for x in group if central_mod_centre(x)]
    assert len(second) == 25
    for kernel in [[one], centre, second]:
        def coset(p):
            return min(z[p].tobytes() for z in kernel)

        lookup = {coset(x): divmod(i,5) for i,x in enumerate(M)}
        assert len(lookup) == 25
        blocks = set()
        for x in M:
            start = x
            block = set()
            for _ in F:
                point = lookup.get(coset(x))
                if point is not None:
                    block.add(point)
                x = r[x[U]]
            assert np.array_equal(start,x)
            blocks.add(frozenset(block))
        assert set().union(*blocks) == V and sum(map(len,blocks)) == 25
        print('Kernel', len(kernel), 'block sizes', Counter(map(len,blocks)))
        first = next(b for b in blocks if (0,0) in b)
        for k in range(5):
            for others in combinations(blocks-{first}, k):
                S = first.union(*others)
                if len(S) == 11:
                    counts = [len(S & line) for line in lines]
                    assert 4 in counts or counts.count(5) >= 2


def geometry():

    types = set()
    for rest in combinations(V-vertical[0],6):
        S = vertical[0].union(rest)
        if all(len(S & line) <= 3 for line in lines[1:]):
            types.add(tuple(sorted(Counter(x for x,y in rest).values())))
    print('Possible height multiplicities',sorted(types))

    edges = list(combinations(range(6),2))

    def record(v):
        sizes = [v.count(x) for x in v]
        parallel = double = midpoint = 0
        for bit,(i,j) in enumerate(edges):
            if v[i] == v[j]:
                parallel |= 1 << bit
                if sizes[i] == 2:
                    double |= 1 << bit
            if (v[i]+v[j]) % 5 == 0:
                midpoint |= 1 << bit
        scores = tuple(2*sizes[i]+v.count(3*x % 5) for i,x in enumerate(v))
        return parallel, double, midpoint, scores, sizes.count(3)//3

    def allowed(v):
        return tuple(sorted(Counter(v).values())) in types

    vectors = [v for v in product(range(1,5), repeat=6) if allowed(v)]
    choices = {record(v) for v in vectors if v[0] == 1}
    stages = [0]*4
    for A in [record(v) for v in vectors if tuple(sorted(v)) == v]:
        for B in choices:
            if A[0] & B[0]:
                continue
            for C in choices:
                if (A[0] | B[0]) & C[0]:
                    continue
                stages[0] += 1
                rows = (A,B,C)
                if any(sum(row[3][i] for row in rows) < 16 for i in range(6)):
                    continue
                stages[1] += 1
                common = 15 - sum(row[1].bit_count() for row in rows)
                if sum(row[2].bit_count()+row[4] for row in rows) < 2*common:
                    continue
                stages[2] += 1
                if any(not ((A[0]|B[0]|C[0]) & (1 << bit)) and
                       sum((row[2] >> bit) & 1 for row in rows) < 2
                       for bit in range(15)):
                    continue
                stages[3] += 1
    print('Height filters', stages)
    assert stages[-1] == 0


if __name__ == '__main__':
    shared()
    midpoint(sys.argv[1])
    geometry()
