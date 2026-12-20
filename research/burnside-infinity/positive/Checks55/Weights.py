# codex-2f29. Check the lower central filtration against the literal PC table.
from pathlib import Path
import json
d=Path(__file__).parent
rows=json.loads((d/'../Checks/HWW.hpp').read_text().split('R"hww(')[1].split(')hww"')[0])
book=json.loads((d/'../../../burnside-collision/checks/HWW.json').read_text())
assert rows==book
wt={1:1,2:1}
for j in range(3,35):
 wt[j]=max(wt[a]+wt[b] for (a,b),t in rows if t==[j])
for (a,b),t in rows:
 assert all(wt[c]>=wt[a]+wt[b] for c in t),(a,b,t)
assert [i for i in wt if wt[i]==3]==[4,5]
assert [i for i in wt if wt[i]==7]==list(range(15,19))
assert [i for i in wt if wt[i]==9]==list(range(23,29))
assert [i for i in wt if wt[i]>=10]==list(range(29,35))
print('weights checked',list(wt.values()))
