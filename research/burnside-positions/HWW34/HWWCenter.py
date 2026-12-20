# codex-2f29. Exact leading commutator maps, using the repository HWW data.
# python3 HWWCenter.py /path/to/math-lean
from pathlib import Path
import json
import re
import sys
if not __debug__:
    raise RuntimeError('Assertions are required')

repo = Path(sys.argv[1]) / 'research'
data = (repo / 'burnside-5/Burnside5/Core/HWWData.lean').read_text()
rows = json.loads((repo / 'burnside-pentagon/hww.json').read_text())
assert rows == [[[int(j), int(i)], json.loads(t)] for j, i, t in
                re.findall(r'\(\((\d+),(\d+)\),(\[[,\d]+\])\)', data)]
rel = {tuple(p): tail for p, tail in rows}
assert len(rel) == len(rows)
assert all(1 <= i < j <= 34 and all(j < k <= 34 for k in t)
           for (j, i), t in rel.items())
parent = {t[0]: p for p, t in rel.items() if len(t) == 1}
assert len(parent) == sum(len(t) == 1 for t in rel.values()) == 32
weight = {1: 1, 2: 1}
spelling = {1: 'x', 2: 'y'}
for k in range(3, 35):
    j, i = parent[k]
    assert i in (1, 2)
    weight[k] = weight[j] + weight[i]
    spelling[k] = spelling[j] + spelling[i]
assert all(weight[k] >= weight[j] + weight[i]
           for (j, i), t in rel.items() for k in t)
assert max(weight.values()) == 12 and weight[34] == 12
print('g34 left-normed', spelling[34])

def layer(d):
    return [k for k in weight if weight[k] == d]

# For each d form rows of the two-output map. Report a nonsingular minor.
def rows_at(d):
    for i in [1, 2]:
        for k in layer(d+1):
            yield (i, k), [
                ((1 if j > i else -1) *
                 rel.get((max(j, i), min(j, i)), []).count(k)) % 5
                for j in layer(d)]

for d in range(1, 12):
    piv = {}
    witness = []
    for label, row in rows_at(d):
        while any(row):
            j = next(j for j, v in enumerate(row) if v)
            if j in piv:
                row = [(x-row[j]*y) % 5 for x, y in zip(row, piv[j])]
            else:
                piv[j] = [x*pow(row[j], -1, 5) % 5 for x in row]
                witness.append(label)
                break
    assert len(piv) == len(layer(d))
    print(d, 'basis', layer(d), 'rank', len(piv), 'minor rows', witness)
assert layer(12) == [34] and not any(j == 34 for j, i in rel)
print('Z(R) = gamma_12(R) = <g34>, order 5')
