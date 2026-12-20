"""Literal LR^-1. Solve every homogeneous equation through 9 and assess
the scalar, quadratic and cubic constraints of the J2 calculation."""
import csv
import Lower as L
from Lower import *
from functools import cache
assert __debug__
with open("Catalogue.csv") as f: rows=list(csv.DictReader(f))
assert len(rows)==len({r["catalogue_id"] for r in rows})==89
def word(r):return r['left_ab']+r['right_ab'][::-1].upper()
def get(r):
 L.target=L.series(word(r))
 assert all(not part(i) for i in range(1,6))
 p={}
 for n in range(5,10):
    v,ker=solve([1],n)
    assert all(all(x[2:] in deg5 for x in h) for h in ker)
    p.update({t:v.get('z1'+t,0) for t in tags[n]})
 return p
def ints(w):
 r={'':1}
 for ch in w:
    f={ch.lower()*i:Fraction((-1 if ch.isupper() else 1)**i,factorial(i)) for i in range(5)}
    r=mul(r,f,4)
 del r['']
 assert all(x.numerator%5==0 for x in r.values())
 z=reduced({s:(x.numerator//5*pow(x.denominator,-1,5))%5 for s,x in r.items()})
 return tuple(k*z.get(u,0)%5 for k,u in [(1,'ab'),(1,'aab'),(-1,'abb'),(1,'aaab'),(-1,'aabb'),(1,'abbb')])
@cache
def choices(n):
 opts=defaultdict(list)
 for r in combinations_with_replacement(product(range(5),range(1,5)),n):
    m=tuple(sum(l*c**j for c,l in r)%5 for j in range(5))
    if m[0]==0:opts[m].append(r)
 return opts
def points(rs,rhs):
 n=len(rs)
 M=[[l*pow(c,j,5)%5 for c,l in rs]+[v] for j,v in enumerate(rhs)]
 p=0;free=[]
 for j in range(n):
    k=next((k for k in range(p,len(M)) if M[k][j]),None)
    if k==None: free.append(j);continue
    M[p],M[k]=M[k],M[p]
    M[p]=[h*pow(M[p][j],-1,5)%5 for h in M[p]]
    for i in range(len(M)):
        if i!=p:M[i]=[(a-M[i][j]*b)%5 for a,b in zip(M[i],M[p])]
    p+=1
 if any(m[-1] for m in M[p:]):return
 piv=sorted(set(range(n))-set(free))
 z=[0]*n
 for f in product(range(5),repeat=len(free)):
    for i,x in zip(free,f): z[i]=x
    for i,m in zip(piv,M):
        z[i]=(m[-1]-sum(x*m[j] for j,x in zip(free,f)))%5
    yield tuple(z)

def fit(rs,p):
 if len({c for c,l in rs})==1:
    c=rs[0][0]
    if any((p['C'+t]-c*p[t])%5 for t in 'FHJ'):return
 def sweep(t):
    return [v for v in points(rs,[p[t],p['C'+t],p['CC'+t]]) if sum(l*x*x for (_,l),x in zip(rs,v))%5==p[t+t]]
 dx=sweep('D')
 if not dx:return
 ex=sweep('E')
 for d in dx:
    for e in ex:
        if sum(l*x*y for (_,l),x,y in zip(rs,d,e))%5==p['DE']:
            return rs,d,e
def one_line(p,lim=6):
 for i in range(2,lim+1):
    for r in choices(i)[tuple(p['C'*k] for k in range(5))]:
        a=fit(r,p)
        if a:return i,a
 return lim+1,None
def pairs():
 for lines in combinations(range(6),2):
    vs=[solve(lines,n) for n in range(5,10)]
    if not all(vs): continue
    assert all(not ker for _,ker in vs[:-1])
    v = {k:a for t,_ in vs for k,a in t.items()}
    ks=[d for d in vs[-1][-1] if any(k[2:] not in deg5 for k in d)]
    assert len(ks)<=4
    for tup in product(range(5),repeat=len(ks)):
        def val(key):return (v.get(key,0)+sum(d.get(key,0)*b for d,b in zip(ks,tup)))%5
        ps=[{t:val('z'+str(i)+t) for n in tags for t in tags[n]} for i in lines]
        if all(one_line(p,2)[1] for p in ps):return lines,ps

opts=defaultdict(set)
for n in (2,3,4):
 for roots in combinations_with_replacement(product(range(5),range(1,5)),n):
    if sum(l for c,l in roots)%5: continue
    moments=tuple(sum(l*c**j for c,l in roots)%5 for j in (1,2,3))
    opts[moments].add((n,tuple(sorted({c for c,l in roots})),tuple(sum(l for c,l in roots if c==x)%5 for x in range(5))))
def configs(lines,r,intv,budget):
 v=projections(lines,False)
 sys=[v['C'],v['CC'],v['CCC']]
 if intv is not None:
    if any(not any(sum(u)%5==m for u in v[t]) for t,m in zip('CDEFHJ',intv)):return
    sys[0]=[u for u in sys[0] if sum(u)%5==intv[0]]
 for z in product(*sys):
    choices=[[(n,s,b) for n,s,b in opts[m] if n<=budget+2-2*len(lines)] for m in zip(*z)]
    if sum(min((p[0] for p in V),default=100) for V in choices)>budget:continue
    for cells in product(*choices):
        if sum(n for n,labels,b in cells)>budget:continue
        yield cells
