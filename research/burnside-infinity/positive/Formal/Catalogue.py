from itertools import product
from pathlib import Path
import re
d=Path(__file__).parent
rows=re.findall(r'\(word "([ab]+)", code ([0-4 ]+)\)', (d/'Power.lean').read_text())
assert len(rows)==len(dict(rows))==127
codes={s:t.replace(' ','') for s,t in rows}
exp={}
for line in (d/'../Checks55/Four.expected').read_text().splitlines():
 if re.fullmatch('[ab]{9} [0-4]{6}',line):
  w,c=line.split()
  exp[w]=c
assert {s:t for s,t in codes.items() if t!='000000'}==exp and len(exp)==24
used=set()
for k in range(1,10):
 for w in map(''.join,product('ab',repeat=k)):
  p=next(w[:l] for l in range(1,k+1) if w[:l]*(k//l)==w)
  r=min(p[i:]+p[:i] for i in range(len(p)))
  used.add(r)
assert used==set(codes)
print('1022 words, 127 primitive rotation classes, 24 nonzero labels')
