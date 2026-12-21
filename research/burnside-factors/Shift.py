# research/burnside-factors/Shift.py
"""codex-2127. Relative products on a fixed pair and the shift table."""
import csv
from RusFixed import CAT, free, inv, key, paths, proofs, rules, value

if not __debug__:
    raise RuntimeError("Enable assertions")


def crossing(i):
    p, q = "v"*i + "W"*i, "W"*i + "v"*i
    return p + q + inv(p) + inv(q)


with open(CAT) as file:
    words = {int(r["catalogue_id"]): r["left_vw"] + inv(r["right_vw"])
             for r in csv.DictReader(file)}

x, y = crossing(1), crossing(2)
tape = rules()
for h, row, goal in [("v", 274, 1), ("W", 232, 2)]:
    t = inv(h) + x + h
    source = inv(t) + inv(y) + t + y
    assert key(source) == key(words[row])
    factors = proofs(source, paths(source, tape))(words[goal])
    assert all(n == 5 or (n == 1 and root in (source, inv(source)))
               for _, root, n in factors)
    assert value(factors) == free(words[goal])
    counts = [sum(n == k for _, _, n in factors) for k in (1, 5)]
    assert counts == [2, 22]
    print(h, "row", row, "to", goal, "copies and fifths", counts)

for j in range(1, 5):
    pairs = [(i, l) for i in (0, j) for l in (0, -2*j % 5) if (i-l) % 5 == 3]
    assert pairs == {1: [(1, 3)], 2: [], 3: [(3, 0)], 4: [(0, 2)]}[j]
    print("shift", j, pairs)
