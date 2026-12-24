# research/burnside-star/rank/PlacementMagnusWeight.py
"""Reduce normalized translation and restricted Magnus rows over F_5."""

import json
import sys

from sympy import Matrix, eye
from sympy.matrices.normalforms import hermite_normal_form


def reduce_row(row, basis):
    result = [int(value) % 5 for value in row]
    for pivot, other in sorted(basis.items()):
        factor = result[pivot]
        if factor:
            result = [(x - factor * y) % 5 for x, y in zip(result, other)]
    return result


def echelon(rows):
    basis = {}
    for row in rows:
        result = reduce_row(row, basis)
        pivot = next((i for i, value in enumerate(result) if value), None)
        if pivot is not None:
            scale = pow(result[pivot], -1, 5)
            basis[pivot] = [value * scale % 5 for value in result]
    return basis


def complete_row(row, basis):
    for pivot, other in sorted(basis.items(), reverse=True):
        row[pivot] = -sum(x * y for x, y in zip(other[pivot + 1:], row[pivot + 1:])) % 5
    return row


def verify_separator(target, rows, expected_rank):
    basis = echelon(rows)
    assert len(basis) == expected_rank
    residual = reduce_row(target, basis)
    coordinate = next(i for i, value in enumerate(residual) if value)
    dual = [0] * len(target)
    dual[coordinate] = 1
    complete_row(dual, basis)

    def evaluate(row):
        return sum(a * b for a, b in zip(row, dual)) % 5

    assert not any(evaluate(row) for row in rows)
    assert evaluate(target) == residual[coordinate]
    return [(i, value) for i, value in enumerate(dual) if value], evaluate(target)


def verify_magnus(data):
    target = data["target"]
    entries = [(i, value) for i, value in enumerate(target) if value]
    assert len(entries) == 11
    first = entries[0][0]
    assert (first, target[first], bin(data["free"][first])[3:]) == (95, 1, "0010110011011")
    assert all(data["free"][i].bit_length() == 14 for i, _ in entries)
    print("Nonzero target entries:", entries)
    for name, rows, rank in [("Translation kernel", data["restricted"], 0),
                             ("All weight-five rows", data["all"], 2)]:
        separator, value = verify_separator(target, rows, rank)
        print(f"{name}, rank {rank}: separator {separator}, target value {value}")


def translation_kernel(data):
    hnf = hermite_normal_form(Matrix(data["gamma"]).T)
    inverse = hnf.inv()
    actions = [inverse * (eye(20) - Matrix(a).T) * hnf for a in data["actions"]]
    assert all(value.q == 1 for action in actions for value in action)
    current = echelon(inverse * Matrix(v) for v in data["gamma"])
    ranks = [len(current)]
    for _ in range(3):
        current = echelon(action * Matrix(v) for v in current.values() for action in actions)
        ranks.append(len(current))
    assert ranks == [20, 18, 15, 13]

    vectors = [reduce_row(inverse * Matrix(v), current) for _, v in data["weightFive"]]
    equations = echelon(zip(*vectors))
    assert len(equations) == 2
    kernel = []
    for j in range(len(vectors)):
        if j in equations:
            continue
        row = [0] * len(vectors)
        row[j] = 1
        complete_row(row, equations)
        assert not any(sum(x * y for x, y in zip(row, column)) % 5 for column in zip(*vectors))
        kernel.append(row)
    json.dump({"kernel": kernel, "words": [word for word, _ in data["weightFive"]]}, sys.stdout)


data = json.load(sys.stdin)
if "target" in data:
    verify_magnus(data)
else:
    translation_kernel(data)
