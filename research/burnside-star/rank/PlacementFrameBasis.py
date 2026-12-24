# research/burnside-star/rank/PlacementFrameBasis.py
"""Reproduce the exact lattice basis from PlacementFrameAreas.cjs --integer-matrix."""

import json
import sys

from sympy import Matrix, ilcm
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_form


def main():
    data = json.load(sys.stdin)
    indices = [25 * i + k for i in range(5) for k in range(4)]
    for row in data["columns"] + [data["target"]]:
        for n, (i, j, k) in enumerate(data["frames"]):
            assert row[n] == row[25 * i + (k - i * j) % 5]
        assert all(sum(row[25 * i : 25 * i + 5]) == 0 for i in range(5))

    def restrict(row):
        return tuple(row[i] for i in indices)

    columns = list(dict.fromkeys(map(restrict, data["columns"])))
    # If all columns have integral coordinates in the HNF of a subset,
    # the subset already generates the whole lattice.
    prefix = list(dict.fromkeys(map(restrict, data["columns"][:1000])))
    hnf = hermite_normal_form(Matrix(prefix).T)
    assert hnf.shape == (20, 20)
    inverse = hnf.inv()
    denominator = int(ilcm(*(x.q for x in inverse)))
    scaled = [
        [(i, int(x)) for i, x in enumerate(row) if x]
        for row in (denominator * inverse).tolist()
    ]

    def convert(column):
        entries = [sum(x * column[i] for i, x in row) for row in scaled]
        assert all(x % denominator == 0 for x in entries)
        return [x // denominator for x in entries]

    for col in columns:
        convert(col)
    target = convert(restrict(data["target"]))
    print("Smith diagonal:", list(smith_normal_form(hnf).diagonal()), file=sys.stderr)
    print("Exact target:", target, file=sys.stderr)
    json.dump(
        {
            "inverse": (denominator * inverse).tolist(),
            "denom": denominator,
            "target": [x % 5 for x in target],
            "indices": indices,
        },
        sys.stdout,
        default=int,
    )
    print()


if __name__ == "__main__":
    main()
