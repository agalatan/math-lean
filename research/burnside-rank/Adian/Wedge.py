# Uses the S130 cochains and the class-two area rows of Audit3/Probe.py.
from itertools import combinations
def step(p,c):
    i,j,k=p
    if c=='x':return ((i+1)%5,j,(k+j)%5)
    return (i,(j+3*(i-2)**2)%5,(k+j+2*i**3+i)%5)
def add(a,b,m=1):return tuple((x+m*y)%5 for x,y in zip(a,b))
def cost(p,c):
    if c=='x':return (0,0,0,0)
    i,j,k=p
    g=i**4+2*i*j+(i+3)*k
    return ((2+i+4*g)%5,(i+2*i**3+g)%5,(4+3*i+i**3+4*g)%5,(i+2*i**3)%5)
points=[(0,0,0)]
potential={points[0]:(0,0,0,0)}
edges={}
for p in points:
    for c in 'xy':
        q=step(p,c)
        w=add(potential[p],cost(p,c))
        if q not in potential:
            potential[q]=w
            points.append(q)
            edges[p,c]=(q,-1,(0,0,0,0))
        else:
            edges[p,c]=(q,len(edges)-len(points)+1,add(w,potential[q],-1))
assert len(points)==125
pairs=list(combinations(range(4),2))
def row(p,word):
    v=(0,0,0,0)
    r=[0]*132
    q=p
    for c in word:
        q,l,w=edges[q,c]
        if l<0:continue
        r[l]=(r[l]+1)%5
        for g,(i,j) in enumerate(pairs):
            r[g+126]=(r[g+126]+3*(v[i]*w[j]-v[j]*w[i]))%5
        v=add(v,w)
    assert q==p and not any(v)
    return r
piv={}
def reduce(r):
    for i,b in enumerate(r):
        if b:
            if i not in piv:
                return i,[(x*pow(b,-1,5))%5 for x in r]
            a=piv[i]
            for j in range(i,len(r)):
                r[j]=(r[j]-b*a[j])%5
    return -1,r
def test(w):
    l=len(piv)
    for p in points:
        i,t=reduce(row(p,w*5))
        if i>=0:piv[i]=t
    if len(piv)!=l:print(w,len(piv),[t[-6:] for i,t in piv.items() if i>=126],flush=True)
for w in ('x','y','xy','xyy','xxy','xxxy','xyyy','xxyy','xxyxyyyy'):test(w)
test('xxyxyy')
assert len(piv)==125 and sum(i<126 for i in piv)==122
r=(1,4,1,0)
for k in range(4):
    row0=[0]*126+[(r[i]*(k==j)-r[j]*(k==i))%5 for i,j in pairs]
    assert reduce(row0)[0]==-1
print('all four radical rows vanish')
def sm(*vs):return [sum(k)%5 for k in zip(*vs)]
def minus(v):return [(-i)%5 for i in v]
def det(vs):
 if len(vs)==1:return vs[0][0]
 return sum((-1)**i*v[0]*det([u[1:] for j,u in enumerate(vs) if i!=j]) for i,v in enumerate(vs))%5
a,b,c,d,e=vec=[[1,0,0,0],[3,3,3,4],[0,1,0,0],[0,0,1,0],[0,0,0,1]]
r=sm(a,minus(c),d)
p=[[0]*4,a,b]
q=[c,d,e]

assert [''.join(t) for t in combinations('abcde',3) if det([*(vec['abcde'.index(i)] for i in t),r])==0]==['acd','bce']
for k in range(2,8):
    if k==3:p3,q3=p,q
    if k==7:assert p==p3[1:]+p3[:1] and q==q3[1:]+q3[:1]
    D=[sm(p[i],q[(i+1)%3]) for i in range(3)]
    assert det([*D,r])
    chars=[det([*D,v]) for v in vec]
    expect=[1,1,4,0,4] if k==2 else [2,1,3,0,4]
    assert chars==[(i*chars[1])%5 for i in expect]
    if k>=3:assert all(not det([*D,sm(t,u)]) for t in p for u in q)
    print(k,'det',det([*D,r]),'character',chars)
    p,q=([sm(p[i],q[(i+1)%3],p[(i+2)%3])for i in range(3)],
         [sm(q[(i+2)%3],p[(i+1)%3],q[i])for i in range(3)])
p=points[0]
v=(0,0,0,0)
for c0 in 'yxyyXy':
    for _ in range(1 if c0.islower() else 4):
        p,j,t=edges[p,c0.lower()]
        v=add(v,t)
assert p==points[0] and v==(2,4,1,1)
print('h',v)
print('Repeat with roots of signed length at most five')
piv.clear()
for w in ('x','y','xy','xyy','xxy','xxxy','xyyy','xxyy','XyxxY','XXyXY'):
    test(''.join(c if c.islower() else c.lower()*4 for c in w))
assert len(piv)==125 and sum(i<126 for i in piv)==122
for k in range(4):
    row0=[0]*126+[(r[i]*(k==j)-r[j]*(k==i))%5 for i,j in pairs]
    assert reduce(row0)[0]==-1
print('short replay passed')
