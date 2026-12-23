"""Run python3 -B CheckPC.py /path/to/math-lean with assertions enabled."""
from pathlib import Path
import json
import sys
import re

assert __debug__
research = Path(sys.argv[1]) / 'research'
pairs = json.loads((research/'burnside-pentagon/hww.json').read_text())
raw = (research/'burnside-infinity/positive/Checks/HWW.hpp').read_text()
assert pairs == json.loads(re.search('R"hww\\((.*?)\\)hww"', raw, re.S).group(1))
table = {tuple(p): tail for p,tail in pairs}
assert len(table) == len(pairs) == 151
names = {1:'a', 2:'b'}
for (j,i),t in sorted(table.items()):
    assert 1 <= i < j <= 34 and all(j < k <= 34 for k in t)
    if len(t) == 1:
        assert i <= 2 and t[0] not in names
        names[t[0]] = names[j]+names[i]
assert set(names)==set(range(1,35))
check = [(j,i) for j in range(2,35) for i in [1,2] if i<j and len(table.get((j,i),[]))!=1]
assert len(check) == 33
assert [names[k] for k in [3,5,8,10,13,16,34]] == ['ba','bab','babb','babba','babbaa','babbaaa','babbababb'+'aaa']
assert table[16,1] == [34,34] and (34,1) not in table and (34,2) not in table
assert table[11,1] == [29,32] and (29,1) not in table and (32,1) not in table

def red(s):
    out=[]
    for c in s:
        if out and out[-1]==c.swapcase(): out.pop()
        else: out.append(c)
    return ''.join(out)

def inv(s): return s[::-1].swapcase()
def bracket(x,y): return red(inv(x)+inv(y)+x+y)
def chain(s,a='a',b='b'):
    m={'a':a,'b':b}
    x=m[s[0]]
    for c in s[1:]: x=bracket(x,m[c])
    return x

def cyc(s):
    while len(s)>1 and s[0]==s[-1].swapcase(): s=s[1:-1]
    return s
assert chain(names[8],'ba')==chain(names[8])
assert bracket(chain(names[16]),'a') == chain('babb'+'aaaa')
print('PC actor rows after definitions',len(check),check)
for label,s in [('u',names[8]),('T',names[16]+'a'),('test',names[16]+'aa'),('literal commutator',names[34]+'a')]:
    word=chain(s)
    print(label,s,len(word),len(cyc(word)))
print('All checks passed')
