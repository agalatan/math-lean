"""Cross-check every prefix by applying the HWW swaps to a list of indices."""
import json,csv
from collections import Counter
from pathlib import Path
if not __debug__: raise RuntimeError('Assertions required')
here=Path(__file__).parent
words=list(csv.reader((here/'prefix.csv').read_text().splitlines()))[1:]
relations={tuple(key):tail for key,tail in json.loads((here/'../../../../burnside-pentagon/hww.json').read_text())}
assert len(relations)==151
normal=[]; counts=Counter()
def append(i):
    cut=len(normal)
    while cut and normal[cut-1]>i:cut-=1
    tail=normal[cut:]
    del normal[cut:]
    if cut>=4 and normal[cut-4]==i:
        del normal[-4:]
        counts[('power',i)]+=1
    else:normal.append(i)
    for j in tail:
        counts[j,i]+=1
        if not normal or normal[-1]<j:normal.append(j)
        else:append(j)
        for k in relations.get((j,i),()):
            if not normal or normal[-1]<k:normal.append(k)
            else:append(k)
target=(here.parent/'J2.txt').read_text().strip()
assert len(words)==len(target)+1
for d,(k,w,*vec) in enumerate(words):
    assert int(k)==d and w==target[:d]
    if w:
        for _ in range(4 if w[-1].isupper() else 1):
            append(1 if w[-1].lower()=='a' else 2)
    assert normal==[index for index,v in enumerate(vec,1) for _ in range(int(v))]
    if d>=38:print('step',d,'stored indices',normal)
assert normal==[]
print('All 43 prefix rows agree, including the empty prefix.')
print('Swaps with a nonempty commutator tail',sum(counts[k] for k in relations))
print('Commuting swaps',sum(v for k,v in counts.items() if isinstance(k[0],int) and k not in relations))
print('Fifth powers erased',sum(v for k,v in counts.items() if k[0]=='power'))
print('x34 fifth powers erased',counts['power',34])
