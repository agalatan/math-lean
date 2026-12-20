"""Write the power-commutator presentation of R (hww.json) in the text format that pq.cpp reads.
usage: pq_input.py <output file>"""
import json, sys
from pathlib import Path
REL = {tuple(k): t for k, t in json.loads((Path(__file__).parent / 'hww.json').read_text())}
DEF = {}
for (j, i), t in sorted(REL.items()):
    if len(t) == 1 and t[0] not in DEF:
        DEF[t[0]] = (j, i)
D = set(DEF.values())
with open(sys.argv[1], 'w') as f:
    f.write('34\n')
    for (j, i), t in sorted(REL.items()):
        f.write('c %d %d %d : %s\n' % (j, i, (j, i) in D, ' '.join(map(str, t))))
