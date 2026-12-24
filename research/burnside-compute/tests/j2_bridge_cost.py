"""Projection cost of a bridge between the two light beams (codex-8e3d, #861).

Standalone check. Uses the independent JS collector and replays the traces
and affine four-occurrence obstruction in balanced_audit.py. Run without -O.
"""
from itertools import product
import json
from pathlib import Path

import balanced_audit as audit
from j2_contacts import ROOTS, inv, rotations

K = range(5)
LEE = (0, 1, 2, 2, 1)
EXTRA = ("AABAb", "AABaB", "ABBAb", "ABBaB")
VISIBLE = set(audit.T + audit.U)


def catalogue():
    # Keep arbitrary primitive cyclic spellings in the free group, including
    # runs which shorten in the free product. No contact constraints.
    roots = sorted({min(rotations(r) | rotations(inv(r))) for r in ROOTS})
    assert len(ROOTS) == 348 and len(roots) == 41
    proper = [r * n for r in roots for n in range(2, 6) if n * len(r) <= 5]
    rows = audit.Width.rows([r * 5 for r in roots + proper])
    assert len(rows) == len(roots) + len(proper)
    columns = dict(zip(roots, rows))
    for z in rows[len(roots):]:
        assert not any(z[4:]) and sum(map(bool, z)) <= 1
    axes = set()
    for r, col in columns.items():
        if r not in VISIBLE:
            for swap in (False, True):
                assert not any(any(v) for v in audit.Cut.translations(r * 5, swap))
        support = [i for i, c in enumerate(col) if c]
        if len(support) == 1:
            i, = support
            assert col[i] in (1, 4)
            assert (r in VISIBLE) == (i in (14, 16, 17, 19, 20, 22))
            axes.add(i)
        else:
            assert r in EXTRA and len(support) > 1
    assert axes == set(range(23))
    assert {r for r, col in columns.items() if sum(map(bool, col)) > 1} == set(EXTRA)
    for v in product(K, repeat=4):
        row = tuple(sum(a * columns[r][i] for a, r in zip(v, EXTRA)) % 5 for i in range(23))
        yield row, sum(LEE[a] for a in v), sum(LEE[a] for a, r in zip(v, EXTRA) if r in VISIBLE)


def cost(x, y, table):
    """Minimum in the 23-coordinate model and lower bound with >=4 visible factors."""
    d = [(a - b) % 5 for a, b in zip(x, y)]
    assert len(d) == 23 and not any(d[13:])
    raw = joint = proper = free_product = 100
    for row, base, visible in table:
        axis = [LEE[(a - b) % 5] for a, b in zip(d, row)]
        visible += sum(axis[i] for i in (14, 16, 17, 19, 20, 22))
        total = base + sum(axis)
        raw = min(raw, total)
        combined = total + max(0, 4 - visible)
        joint = min(joint, combined)
        # Squares can realize residue 2 in slots 0..3. Passing to D
        # additionally allows arbitrary moves in slots 0 and 1 for free.
        proper = min(proper, combined - sum(axis[:4]) + sum(map(bool, axis[:4])))
        free_product = min(free_product, combined - sum(axis[:4]) + sum(map(bool, axis[2:4])))
    return raw, joint, proper, free_product


def main():
    audit.check_columns()
    table = list(catalogue())
    assert len(table) == 625
    results = [(35, (9, 13), (13, 17), (12, 15), (11, 13)),
               (36, (13, 16), (14, 19), (14, 18), (13, 16))]
    assert len(results) == len(audit.CASES)
    for case, expected in zip(audit.CASES, results):
        audit.check_case(None, *case)
        trace = Path(__file__).with_name(case[0] + ".jsonl")
        records = [json.loads(line) for line in trace.read_text().splitlines()]
        coords = audit.Width.rows([r["word"] for r in records])
        a, b = [[z for r, z in zip(records, coords) if r["arm"] == label] for label in "AB"]
        pairs = [cost(x, y, table) for x, y in product(a, b)]
        result = (len(pairs), *((min(col), max(col)) for col in zip(*pairs)))
        print(case[0], "pairs, central, combined, proper powers allowed, free product:", result)
        assert result == expected


if __name__ == "__main__":
    main()
