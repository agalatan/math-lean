from Probe import *
from Tags import tag, rk
words=[U,V,W,Z]
ts=list(map(tag,words))
root=pos("yXYxx")
routes=start[:1125]+[walk(0,root*5)[1]]+[walk(0,marks[k])[1] for k in (0,2,3,4,1)]
def fullrow(j):
    d=row(routes[j])
    if j==1130:d[256]=4
    return d
def getTag(t):
    return {250+i:x for i,x in enumerate(t[1:]+t[:1]) if x}
def eq(t,piv):
    d=getTag(t);e={}
    while d:
        k=min(d)
        a,b=piv[k]
        e=add(e,b,d[k])
        d=add(d,a,-d[k])
    acc={}
    for i,c in e.items():acc=add(acc,fullrow(i),c)
    assert acc==getTag(t)
    return e
piv={}
for j in range(len(routes)):
    insert(j,fullrow(j),piv)
    if j in [999,1124,1125,1130]:print('rank',j,len(piv))
assert len(piv)==130
P=[eq(t,piv) for t in ts]
for e in P:print(len(e),sum(e.values()),[e.get(i,0) for i in range(1125,1131)])
print('total distinct',len(set.union(*(set(e) for e in P))))


def ls(ns):return '['+','.join(map(str,ns))+']'
def vec7(t):return 'fun i => '+''.join(f'if i.val = {i} then {c} else ' for i,c in enumerate(t[:-1]))+str(t[-1])
o="""import Audit3.Rows
namespace Wheel125.Polynomial.Area
set_option linter.style.longLine false
set_option maxHeartbeats 32000000
set_option maxRecDepth 32768
"""
for u,t,e in zip('UVWZ',ts,P):
    js=[j for j in sorted(e) for _ in range(e[j])]
    counter=Counter(i for j in js for i in routes[j])
    more=[k for k in sorted(counter) for _ in range(-counter[k]%5)]
    assert all(k in zeros for k in more)
    counter.update(more)
    assert all(t%5==0 for t in counter.values())
    pad=[i for i in sorted(counter) for _ in range(counter[i]//5)]
    print(u,len(js),len(more),len(pad),len(set(js)))
    o+=f"""
def t{u} : Z := {vec7(t)}
private def js{u} : List ℕ := {ls(js)}
private def more{u} : List ℕ := {ls(more)}
private def pad{u} : List ℕ := {ls(pad)}
private theorem c{u} : valid js{u} more{u} pad{u} = true := by decide +kernel
private theorem v{u} : ∀ i, (js{u}.map area).sum i = t{u} i := by decide +kernel
theorem force{u} (h : Included) : t{u} ∈ defects :=
  certificate js{u} more{u} pad{u} c{u} t{u} v{u} h
#print axioms force{u}
"""
    if u=='U' and 'test' in sys.argv: break
Path(__file__).with_name('Proof.lean').write_text(o+'\nend Wheel125.Polynomial.Area\n')
