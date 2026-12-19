"""Replay the six-generator calculation of notes/MEMBERSHIP.md.

codex-8e3d, #70. Python 3, no dependencies. The marked quotient calculation
takes the repository's Havas–Wall–Wamsley commutator table as input.
"""
from itertools import permutations, product
import json
from pathlib import Path


# A conjugating word is p^j x^i. The first three entries occur in the witness.
GENERATORS = [(0, 0), (1, -1), (-1, -2), (-1, -1), (-2, -1), (-2, -2)]
SLOTS = [4, 6, 9, 11, 15, 16]


def lines():
    # Edge E(i,j) is the product over l=1,...,j of q^(p^-l x^(-i-1)).
    # The same product through l=5 is the identity. Test both ends.
    known = set()
    generators = {(a % 5, b % 5) for a, b in GENERATORS}
    for i, j in product(range(5), repeat=2):
        terms = [((-i-1) % 5, -l % 5) for l in range(1, 6)]
        if set(terms[:j]) <= generators or set(terms[j:]) <= generators:
            known.add((i, j))
    assert known == {(i, 0) for i in range(5)} | {
        (0, 1), (0, 2), (1, 1), (1, 2), (3, 1), (4, 4)
    }

    def line(slope, height):
        return {(i, (height + i*slope) % 5) for i in range(5)}

    def fill(points):
        for point in points:
            assert any(line(a, b) - known == {point} for a, b in product(range(5), repeat=2))
            known.add(point)

    fill([(2, 3), (3, 4), (4, 3), (2, 4)])
    cycle = [(0, 3), (3, 2), (1, 3), (4, 1), (2, 1)]
    assert len(cycle) % 2 == 1
    for u, v in zip(cycle, cycle[1:] + cycle[:1]):
        assert any(line(a, b) - known == {u, v} for a, b in product(range(5), repeat=2))
    # See the note for the noncommutative odd-cycle argument.
    known.update(cycle)
    fill([(3, 3), (2, 2), (4, 2), (1, 4), (0, 4)])
    assert len(known) == 25
    print("All 25 Schreier edges covered.")


def finite_image():
    path = Path(__file__).resolve().parents[3] / "burnside-collision/checks/HWW.json"
    rules = {tuple(key): value for key, value in json.loads(path.read_text())}
    # In the subgroup on these indices the selected coordinates are additive.
    allowed = set(range(4, 35)) - {5, 7}
    for (j, i), word in rules.items():
        if j in allowed and i in allowed:
            assert set(word) <= allowed and all(k > 16 for k in word)

    def mul(*words):
        # Positive collection using g_j g_i = g_i g_j [g_j,g_i] for j > i.
        v = [0]*35

        def append(i):
            v[i] = (v[i]+1) % 5
            first = next((j for j in range(i+1, 35) if v[j] and (j, i) in rules), 35)
            tail = v[first:]
            v[first:] = [0]*len(tail)
            for j, count in enumerate(tail, first):
                for _ in range(count):
                    append(j)
                    for k in rules.get((j, i), ()):
                        append(k)

        for word in words:
            for i in word:
                append(i)
        return [i for i in range(1, 35) for _ in range(v[i])]

    def inv(u):
        return mul(u, u, u, u)

    def conj(u, v):
        return mul(inv(v), u, v)

    def comm(u, v):
        return mul(inv(u), inv(v), u, v)

    x, y = [1], [2]
    p = comm(y, x)
    q = comm(p, x)
    assert p == [3] and q == [4]
    gens = [conj(q, mul(p*(j % 5), x*(i % 5))) for i, j in GENERATORS]
    assert all(set(g) <= allowed for g in gens)
    rows = [[g.count(j) for j in SLOTS] for g in gens]
    determinant = 0
    for perm in permutations(range(6)):
        term = (-1)**sum(a > b for i, a in enumerate(perm) for b in perm[i+1:])
        for i, j in enumerate(perm):
            term *= rows[i][j]
        determinant += term
    print("Projected HWW rows", rows, "determinant mod 5", determinant % 5)
    assert determinant % 5 == 4

    c, d = conj(q, x*2), conj(q, x*3)
    b = comm(p, y)
    w = mul(inv(d), c, d, inv(c))
    T = mul(b, w, inv(b))
    assert T == comm(mul(q, q, gens[1]), gens[2])
    assert T == [19]*3 + [23]*2 + [24, 25, 29] + [30]*3 + [32]*3
    D = mul(inv(w), T)
    assert D == [32]*4 + [34]
    assert not comm(D, x) and not comm(D, p)
    assert comm(D, y) == [34]*3
    print("Verified the witness and w^(-1) T =", D, "in R.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    lines()
    finite_image()
