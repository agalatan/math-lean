"""Print the HWW collision, the free reduction, and the cyclic reduction."""
import json,sys
from pathlib import Path
assert __debug__
table=Path(sys.argv[1])/'research/burnside-pentagon/hww.json'
entries={tuple(p):v for p,v in json.loads(table.read_text())}
def inv(w):
    return w[::-1].swapcase()
def reduce(w):
    a=[]
    for i in w:
        if a and a[-1]==i.swapcase():
            a.pop()
        else:
            a.append(i)
    return ''.join(a)
def bracket(u,v):
    return reduce(inv(u)+inv(v)+u+v)
marks={1:'a',2:'b'}
for k,j,i in [(3,2,1),(5,3,2),(7,5,1),(9,7,1),(11,9,1)]:
    assert entries[j,i]==[k]
    marks[k]=bracket(marks[j],marks[i])
    print('x'+str(k),len(marks[k]),marks[k])
assert (11,9) not in entries
r=bracket(marks[11],marks[9])
print('Freely reduced',len(r),r)
assert len(r)==102
c=''
while len(r)>1 and r[0]==r[-1].swapcase():
    c+=r[0]
    r=r[1:-1]
assert c=='AA' and len(r)==98
assert c+r+inv(c)==bracket(marks[11],marks[9])
print('Cyclically reduced',len(r),r)
print('Conjugating prefix',c)
