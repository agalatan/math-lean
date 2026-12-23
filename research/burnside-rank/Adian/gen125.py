from collections import Counter,deque
from itertools import product
from pathlib import Path
import sys,random
def step(n,b):
    i,j,k=n//25,n//5%5,n%5
    if b=="x":return ((i+1)%5)*25+j*5+(k+j)%5
    return i*25+(j+3*(i-2)**2)%5*5+(k+j+(0,3,3,2,2)[i])%5
def nextgen(p,q):
    return [p[i]+q[(i+1)%3]+p[(i+2)%3] for i in range(3)],[q[(i+2)%3]+p[(i+1)%3]+q[i] for i in range(3)]
p,q=nextgen(*nextgen(*[['xy','xyx','xyyx']]*2))
def red(w):
    s=''
    for c in w:
        if s and s[-1]==c.swapcase():s=s[:-1]
        else:s+=c
    return s
def pos(w):
    return ''.join(c if c.islower() else c.lower()*4 for c in red(w))
marks=[pos(x+p[0][::-1].upper()) for x in p[1:]]+[p[0]+y for y in q]
def walk(u,w):
    out=[]
    for c in w:
        out.append(2*u+(c=='y'))
        u=step(u,c)
    return u,out
def edge(u,w):
    v,out=walk(u,w)
    assert u==v
    return trim(Counter(out))
def trim(d):return {i:c%5 for i,c in d.items() if c%5}
def add(d,e,c):
    a=Counter(d)
    for i,b in e.items(): a[i]+=c*b
    return trim(a)
def tree(order='xy'):
    reps={0:''}
    q=deque([0])
    z=[]
    while q:
        u=q.popleft()
        for c in order:
            v=step(u,c)
            if v not in reps:
                reps[v]=reps[u]+c
                q.append(v)
                z.append(2*u+(c=='y'))
    assert len(reps)==125
    return reps,z
reps,zeros=tree()
unknown=[i for i in range(250) if i not in zeros]
def data():
    ds=[];seen=set()
    for word in ('x','y','xy','xyy','xxy','xxxy','xyyy','xxyy','xxyxyyyy'):
        for u in range(125):
            d=edge(u,word*5)
            if not d or tuple(sorted(d.items())) in seen:continue
            seen.add(tuple(sorted(d.items())))
            ds.append((word,u,{i:b for i,b in d.items() if i in unknown}))
    return ds
ds=data()
rows=[{i:c for i,c in edge(0,m).items() if i in unknown} for m in marks]
def test():
    print([len(m) for m in marks],len(ds), len(zeros))
    eq=[a[2] for a in ds]+[rows[i] for i in [0,2,3,4]]
    rem=set(unknown)
    while True:
        t={i for d in eq if len(d.keys()&rem)==1 for i in d.keys()&rem}
        if not t:break
        print(len(rem),len(t))
        rem-=t
    print(len(rem),'remaining', [len(r) for r in rows])
def solve(rows):
    # least fill
    ps=[]; ops=0; sizes=0
    while rows:
        counts=Counter(k for d in rows for k in d)
        keys=[((len(d)-1)*(counts[k]-1),len(d),counts[k],k,idx) for idx,d in enumerate(rows) for k in d]
        if not keys:break
        _,_,_,k,i=min(keys)
        u=rows.pop(i)
        ps.append((k,u))
        sizes+=len(u)
        for j,r in enumerate(rows):
            if k in r:
                rows[j]=add(r,u,-r[k]*pow(u[k],-1,5))
                ops+=1
                sizes+=len(rows[j])
    print("pivots",len(ps),"ops",ops,"size",sizes,"max",max(len(u) for k,u in ps))
if __name__=="__main__":
    test()
    solve([a[2] for a in ds]+[rows[i] for i in [0,2,3,4]])
