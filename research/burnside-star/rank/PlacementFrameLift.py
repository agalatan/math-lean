# research/burnside-star/rank/PlacementFrameLift.py
"""Use the integer area-lattice basis to lift a residue placement."""

import json
import random
import sys

from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form


def main(matrix_path, basis_path, witness_path):
    with open(matrix_path) as f:
        matrix = json.load(f)
    with open(basis_path) as f:
        basis = json.load(f)
    with open(witness_path) as f:
        witness = json.loads(f.readlines()[-1])

    denominator = basis["denom"]
    inverse = [
        [(i, x) for i, x in enumerate(row) if x] for row in basis["inverse"]
    ]

    def convert(column):
        area = [column[i] for i in basis["indices"]]
        scaled = [sum(x * area[i] for i, x in row) for row in inverse]
        assert all(x % denominator == 0 for x in scaled)
        return tuple(x // denominator for x in scaled)

    target = witness["areaCoordinates"]
    assert all(x % 5 == 0 for x in target)
    target = Matrix([-x // 5 for x in target])
    columns = [convert(col) for col in matrix["columns"]]
    ordered = {}
    for i, col in enumerate(columns):
        if any(col):
            ordered.setdefault(col, i)

    selected = []
    hnf = Matrix(20, 0, [])
    for col, i in sorted(ordered.items(), key=lambda p: (sum(x*x for x in p[0]), p[0])):
        new_hnf = hermite_normal_form(hnf.row_join(Matrix(col)))
        if new_hnf != hnf:
            selected.append(i)
            hnf = new_hnf
            if hnf.is_Identity:
                break
    assert hnf.is_Identity

    short = Matrix([columns[i] for i in selected]).T
    short_count = len(selected)
    reduced = (10000 * short.T).row_join(Matrix.eye(short_count)).lll()
    assert reduced[:short_count-20, :20].is_zero_matrix
    lift = reduced[short_count-20:, 20:].T
    right_inverse = lift * (short * lift).inv()
    assert short * right_inverse == Matrix.eye(20)
    assert all(x.q == 1 for x in right_inverse)

    best = None
    best_norm = None
    rng = random.Random(823)
    candidates = list(ordered.values())
    for _ in range(32):
        large_indices = rng.sample(candidates, 20)
        large = Matrix([columns[i] for i in large_indices]).T
        if large.det() == 0:
            continue
        approximate = Matrix([round(x) for x in large.inv() * target])
        correction = right_inverse * (target - large * approximate)
        assert all(x.q == 1 for x in correction)
        e = {}
        for i, x in zip(large_indices + selected, list(approximate) + list(correction)):
            e[i] = e.get(i, 0) + int(x)
        norm = sum(abs(x) for x in e.values())
        if best_norm is None or norm < best_norm:
            best, best_norm = e, norm
    assert best is not None
    assert sum((x * Matrix(columns[i]) for i, x in best.items()), Matrix.zeros(20, 1)) == target
    print("Nonzero integer corrections:", sum(bool(x) for x in best.values()), file=sys.stderr)
    print("Absolute sum before fifth scaling:", best_norm, file=sys.stderr)
    json.dump(
        {"plan": witness["plan"], "fifthCorrections": [[i, x] for i, x in best.items() if x]},
        sys.stdout,
    )
    print()


if __name__ == "__main__":
    main(*sys.argv[1:])
