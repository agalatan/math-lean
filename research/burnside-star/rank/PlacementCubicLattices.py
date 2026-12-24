# research/burnside-star/rank/PlacementCubicLattices.py
"""Verify that the two BF37 translation lattices have 5-power index."""

import json
import sys

from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_form


def determinant_bound(columns):
    basis = {}
    independent = []
    for column in columns:
        row = [x % 7 for x in column]
        for i in sorted(basis):
            c = row[i]
            if c:
                row = [(x-c*y) % 7 for x, y in zip(row, basis[i])]
        first = next((i for i, x in enumerate(row) if x), None)
        if first is None:
            continue
        scale = pow(row[first], -1, 7)
        basis[first] = [(x*scale) % 7 for x in row]
        independent.append(column)
        if len(independent) == 20:
            return abs(int(Matrix(independent).det(method="domain-ge")))
    raise ArithmeticError("Translation lattice has rank below 20 modulo seven")


data = json.load(sys.stdin)
expected = {
    "gamma": [1]*11 + [5]*9,
    "cells": [1] + [5]*14 + [25]*5,
}
for key, diagonal in expected.items():
    columns = data[key]
    hnf = hermite_normal_form(Matrix(columns).T, D=determinant_bound(columns))
    actual = list(smith_normal_form(hnf).diagonal())
    assert actual == diagonal
    print(key, actual)
