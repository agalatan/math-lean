# research/burnside-star/rank/PlacementFivePairBasis.py
"""Select literal commutator directions for the normalized Gamma_8 image."""

import json
import sys

from sympy import Matrix, eye
from sympy.matrices.normalforms import hermite_normal_form


def independent(entries):
    basis = {}
    selected = []
    for vector, recipe in entries:
        row = [int(x) % 5 for x in vector]
        for i, pivot in sorted(basis.items()):
            c = row[i]
            if c:
                row = [(x-c*y) % 5 for x, y in zip(row, pivot)]
        i = next((i for i, x in enumerate(row) if x), None)
        if i is not None:
            basis[i] = [x*pow(row[i], -1, 5) % 5 for x in row]
            selected.append((Matrix([int(x) % 5 for x in vector]), recipe))
    return selected


data = json.load(sys.stdin)
hnf = hermite_normal_form(Matrix(data["gamma"]).T, D=5**9)
inverse = hnf.inv()
actions = [inverse * (eye(20) - Matrix(a).T) * hnf for a in data["actions"]]
assert all(x.q == 1 for action in actions for x in action)
columns = independent((inverse*Matrix(v), (i, "")) for i, v in enumerate(data["gamma"]))
ranks = [len(columns)]
depth = int(sys.argv[1]) if len(sys.argv)>1 else 5
for _ in range(depth):
    columns = independent((action*v, (i, sequence+letter))
                          for v, (i, sequence) in columns
                          for action, letter in zip(actions, "ab"))
    ranks.append(len(columns))
assert ranks == [20, 18, 15, 13, 10, 8][:depth+1]
json.dump([recipe for _, recipe in columns], sys.stdout)
