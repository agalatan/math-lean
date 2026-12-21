# research/burnside-factors/Corners.py
"""codex-2127. Vertex tests for arbitrary subgroups, independent of the HWW table.
The last four paired obstructions use the separate Rows.mjs replay.
"""
from collections import Counter
import csv
from functools import lru_cache
from itertools import product
from pathlib import Path

CAT = Path(__file__).resolve().parent.parent / 'burnside-infinity/shlepkin/Shlepkin-89.csv'
D = 9
END = 2 ** (D+1)
INV = (0, 1, 3, 2, 4)
J1 = 'aabAABaBBabAbbABababABABaBabAbABabbabABBAB'
J2 = 'aabABABaBBabAbABababABBABaBabAABabbabAbbAB'
P21 = 'abAABBaBabABBABBababAbABBaBBabABABBaabAbbABBabb'
P23 = 'abAABBababABBABBaBBabAbABBaabABABBabbabAbbABBaB'


def add(row, src, c=1):
    for i, t in src.items():
        v = (row.get(i, 0) + c*t) % 5
        if v:
            row[i] = v
        else:
            row.pop(i, None)


def insert(pivots, v):
    while v:
        j = min(v)
        if j not in pivots:
            pivots[j] = {i: x*INV[v[j]] % 5 for i, x in v.items()}
            return True
        add(v, pivots[j], -v[j])
    return False


def algebra():
    # A monomial is a leading 1 followed by bits X=0 and Y=1.
    basis = {}

    def impose(v):
        if not insert(basis, v):
            return
        short = [(i, t) for i, t in v.items() if 2*i < END]
        for k in (0, 1):
            impose({2*i+k: t for i, t in short})
            impose({i+((1+k) << (i.bit_length()-1)): t for i, t in short})

    for n in range(1, D+1):
        for w in product((0, 1), repeat=n):
            # N(w) = (w-1)^4, in signed-free positive generators 1+X,1+Y.
            v = {1: 1}
            for _ in range(4):
                t = v.copy()
                for k in w:
                    add(t, {2*i+k: x for i, x in t.items() if 2*i < END})
                add(t, v, -1)
                v = t
            impose(v)
    assert END - 1 - len(basis) == 164

    @lru_cache(None)
    def normal(i):
        if i >= END:
            return {}
        if i not in basis:
            return {i: 1}
        v = {}
        for j, t in basis[i].items():
            if j != i:
                add(v, normal(j), -t)
        return v

    # v is an element of the quotient. Positive letters act by right multiplication.
    def step(v, c):
        for _ in range(1 if c.islower() else 4):
            t = v.copy()
            for i, x in v.items():
                add(t, normal(2*i+int(c.lower() == 'b')), x)
            v = t
        return v
    return step


def inspect(w, step):
    assert set(w) == set('abAB') and w[0].lower() != w[-1].lower()
    turns, rows = [], {}
    v = {1: 1}
    for j, c in enumerate(w):
        if c.lower() != w[j-1].lower():
            sign = 1 if c.lower() == 'a' else -1
            for i, t in v.items():
                rows.setdefault(i, {})[len(turns)] = sign*t % 5
            turns.append(j)
        v = step(v, c)
    assert v == {1: 1}
    pivots = {}
    for row in rows.values():
        insert(pivots, row)
    free = sorted(set(range(len(turns))) - pivots.keys())
    masks = []
    for bits in product((0, 1), repeat=len(free)):
        z = dict(zip(free, bits))
        for i in sorted(pivots, reverse=True):
            z[i] = -sum(c*z[j] for j, c in pivots[i].items() if j != i) % 5
        if max(z.values()) < 2:
            masks.append(tuple(z[i] for i in range(len(turns))))

    # Equal columns of the binary masks force the same vertex. Fold the path
    # only along a letter or its inverse, without imposing finite orders.
    vertex = list(range(len(w)))

    def identify(j, k):
        a, b = vertex[j], vertex[k]
        if a != b:
            vertex[:] = [a if i == b else i for i in vertex]

    first = {}
    for j, key in zip(turns, zip(*masks)):
        identify(j, first.setdefault(key, j))
    while True:
        old = vertex[:]
        edge = {}
        for j, c in enumerate(w):
            k = (j+1) % len(w)
            identify(k, edge.setdefault((vertex[j], c), k))
            identify(j, edge.setdefault((vertex[k], c.swapcase()), j))
        if vertex == old:
            return len(turns), len(free), len(masks), vertex


def main():
    step = algebra()
    for name, word in [('J1', J1), ('J2', J2), ('P21', P21), ('P23', P23)]:
        n, d, m, vertices = inspect(word, step)
        assert (n, d, m, len(set(vertices))) == (36, 1, 2, 1)
        print(name, 'rank', n-d, 'of', n, 'vertices', len(set(vertices)))
    counts = Counter()
    with CAT.open() as f:
        for r in csv.DictReader(f):
            i, w = int(r['catalogue_id']), r['signed_relator']
            assert w == r['left_ab'] + r['right_ab'][::-1].swapcase()
            n, d, m, vertices = inspect(w, step)
            counts[m] += 1
            if i in (250, 251, 1859, 1893):
                assert m == 8 and len(set(vertices)) == 3
                assert len(set(vertices[::2])) == 1
                assert {w[j:j+2] for j in range(0, len(w), 2)} == {'ab', 'ba', 'AB', 'BA'}
            else:
                assert m == 2 and len(set(vertices)) == 1
    assert counts == {2: 85, 8: 4}
    print('Binary mask counts across the original 89 spellings:', dict(counts))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
