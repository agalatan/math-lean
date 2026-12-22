#!/usr/bin/env python3
"""codex-8e3d / j2_bridge. Exact replay for JointAxes.md.

Only permutations and partial maps on the grid enter the checks. The group-theoretic
inputs and the interpretation of each stage are in the accompanying note.
Use Python 3.10+ and the standard library. Run with --detail for witnesses.
"""

import argparse
from collections import Counter
from itertools import combinations, product

S = range(5)
NZ = range(1, 5)
V = tuple(product(S, repeat=2))
ZERO = (0, 0)
WORDS = """
A1B0A3B0A3B2A0B2A0B4A2B4A2B1 B3A0B4A0B4A1B0A1B0A2B1A2B1A4
B0A2 A0B3 B0A3 B0A1B0A1B0A1 A0B0 B3B4A4B0A0B0 B0A4 A0B1
A2A3B2A1B0A3 B0A1B0A3 B1A4B3A1B0A4 B0A1 B2A4B0A1 B0A2B4A1B0A1
B4A0B0A2 A4B1A2B4A0B2 A0B4 B0A1B0A1 A0B2 A2A1B1A0B0A3 B2A3B0A1B0A3
""".split()


def add(p, q):
    return ((p[0] + q[0]) % 5, (p[1] + q[1]) % 5)


def sub(p, q):
    return ((p[0] - q[0]) % 5, (p[1] - q[1]) % 5)


def reflection(k, d, slope):
    """The underlying permutation on grid indices. Both maps invert values.

    slope 0 gives A = beta, slope 1 gives B = rho. A missing key certifies
    that the image is outside the grid, using the exact mixed table.
    """
    exchange = {0: 0, k: 3*k % 5, 3*k % 5: k}
    table = {}
    for t, b in V:
        col = (b - slope*t) % 5
        if col in exchange:
            time = (-t - (d if col else 0)) % 5
            table[t, b] = (time, (exchange[col] + slope*time) % 5)
    assert len(table) == 15
    assert all(table[w] == v for v, w in table.items())
    return table


def normalized(points):
    return tuple(sub(p, points[0]) for p in points)


def short_cycle(A, B, n):
    """Seek an even word inducing a nontrivial n-cycle, n = 2 or 3.

    All translations are available. We normalize at the first vertex after
    each step. Retaining only horizontal shifts before a reflection suffices
    for the witnesses. We only need actual paths giving a contradiction.
    """
    for tail in combinations(V[1:], n-1):
        start = (ZERO,) + tail
        target = normalized(start[1:] + start[:1])
        queue = [(start, "")]
        seen = set()
        for points, path in queue:
            parity = len(path) // 2 % 2
            if (points, parity) in seen:
                continue
            seen.add((points, parity))
            if not parity and points == target:
                return start, path
            for letter, M in [("A", A), ("B", B)]:
                for s in S:
                    moved = tuple(add(p, (0, s)) for p in points)
                    if all(p in M for p in moved):
                        image = normalized([M[p] for p in moved])
                        queue.append((image, path + str(s) + letter))
    return None


def fifth_failure(A, B, r, word):
    """Read from left to right. Each digit translates horizontally AFTER
    the preceding reflection. A final time shift kills the outer exponent.
    """
    assert len(word) % 4 == 0
    data = {"A": (A, 0), "B": (B, r)}
    first = data[word[0]][0]
    tail = {p: p for p in V}
    f = 0
    for i in range(0, len(word), 2):
        M, outer = data[word[i]]
        f = (outer - f) % 5
        if i:
            tail = {p: M[w] for p, w in tail.items() if w in M}
        tail = {p: add(w, (0, int(word[i+1]))) for p, w in tail.items()}
    tail = {p: sub(w, (f, 0)) for p, w in tail.items()}
    # g = tail after first. Every stored image has a complete grid path.
    g = {p: tail[w] for p, w in first.items() if w in tail}
    for p, v in tail.items():
        w = v
        for _ in range(4):
            w = g.get(w)
            if w is None:
                break
        # g^4(v) = w and tail(p) = v force first(w) = p by injectivity.
        # Unknown tail inputs are never used as evidence for rejection.
        if w is not None and first.get(w) != p:
            return word, p, v, w
    return None


def positive(k, d, slope):
    # Only use known domains, whether or not further matches exist.
    table = {}
    for t, b in V:
        col = (b-slope*t) % 5
        if col in (0, k):
            time = (-t - (d if col else 0)) % 5
            table[t, b] = (time, (col+slope*time) % 5)
    assert all(table[w] == v for v, w in table.items())
    return table


def joint(detail):
    counts, remaining = Counter(), set()
    for d, k, e in product(S, NZ, S):
        A, B = reflection(1, d, 0), reflection(k, e, 1)
        for n in (2, 3):
            witness = short_cycle(A, B, n)
            if witness is not None:
                counts[n] += 4
                if detail:
                    print('Cycle', n, d, k, e, witness)
                break
        else:
            for r in NZ:
                for word in WORDS:
                    witness = fifth_failure(A, B, r, word)
                    if witness is not None:
                        counts[5] += 1
                        if detail:
                            print('Fifth', r, d, k, e, witness)
                        break
                else:
                    remaining.add((r, d, k, e))
    assert counts == {2:64, 3:256, 5:64}
    assert remaining == {(r,d,k,d) for r in NZ for d,k in [(0,1),(2,4),(3,3),(4,2)]}
    for _, d, k, e in remaining:
        A, B = reflection(1, d, 0), reflection(k, e, 1)
        fixed = {p for p in A if B.get(A[p]) == p}
        if d == 2:
            assert {(4,1),(4,3),(1,3),(2,1)} <= fixed
        else:
            assert any((0,i) in fixed for i in NZ)
    print('Mixed pairs by obstruction: 64 two-cycles, 256 three-cycles, '
          '64 fifth powers, 16 commuting translates')


def both_positive(detail):
    counts, remaining = Counter(), Counter()
    for d, k, e in product(S, NZ, S):
        A, B = positive(1, d, 0), positive(k, e, 1)
        for n in (2, 3):
            witness = short_cycle(A, B, n)
            if witness is not None:
                counts[n] += 1
                if detail:
                    print('Positive cycle', n, d, k, e, witness)
                break
        else:
            remaining[d, (-e*pow(k,-1,5)) % 5] += 1
    assert counts == {2:52, 3:8}
    assert [[remaining[i,j] for j in S] for i in S] == [
        [4,2,4,0,0], [2,4,0,0,4], [4,0,2,0,4], [0,0,0,0,0], [0,4,4,0,2]]
    print('Positive pairs: 52 two-cycles, 8 three-cycles, 40 left by these tests')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--detail', action='store_true')
    args = parser.parse_args()
    joint(args.detail)
    both_positive(args.detail)
