"""The coarse commuting graph on classes xi in T/T' = F_5^5 (coordinates: exponents of t_0..t_4).

 Lambda(xi) = fifth power of an element of class xi, modulo gamma_9(R)  (layer 8 of R, four coordinates);
 omega(xi, xi') = (xi_i xi'_{i+2} - xi_{i+2} xi'_i)_i  modulo the all-ones vector: the commutator modulo gamma_3(T).
Vertices: chi(xi) != 0 and Lambda(xi) = 0.  Edges: omega = 0.  Prints the components.
"""
import itertools, random, json
from twisted import *
random.seed(2)
ts=[gw('A'*i+'s'+'a'*i) for i in range(5)]
def rep(xi, shuffle=False):
    order=list(range(5))
    if shuffle: random.shuffle(order)
    r=GONE
    for i in order: r=gmul(r,gpow(ts[i],xi[i]))
    return r
def Lam(xi, shuffle=False):
    f=gpow(rep(xi,shuffle),5); assert f[1]==0
    assert depth(f[0])>=8
    return tuple(f[0][i] for i in LAYER[8])
def omega(x,y):
    D=[(x[i]*y[(i+2)%5]-x[(i+2)%5]*y[i])%5 for i in range(5)]
    return len(set(D))==1
V=[]; table={}
for xi in itertools.product(range(5),repeat=5):
    if sum(xi)%5==0: continue
    L=Lam(xi); table[xi]=L
    if random.random()<0.05: assert Lam(xi,True)==L
    if not any(L): V.append(xi)
print('classes with chi != 0:',4*5**4,' with Lambda = 0:',len(V))
# components
idx={v:i for i,v in enumerate(V)}; par=list(range(len(V)))
def find(i):
    while par[i]!=i: par[i]=par[par[i]]; i=par[i]
    return i
for i,x in enumerate(V):
    for j in range(i):
        if omega(x,V[j]): par[find(i)]=find(j)
comps={}
for i,x in enumerate(V): comps.setdefault(find(i),[]).append(x)
named={'g1':(1,1,0,1,4),'g2':(2,1,0,1,3),'t0':(1,0,0,0,0),'C1':(1,4,1,0,0),'t0t2':(1,0,1,0,0)}
print('components:',sorted(len(c) for c in comps.values()))
for n,x in named.items():
    print(n,x,'Lambda',table[x],'component size',len(comps[find(idx[x])]) if x in idx else None, 'same as t0:', x in idx and find(idx[x])==find(idx[named['t0']]))
json.dump({''.join(map(str,k)):v for k,v in table.items()},open('/dev/null','w'))
big=comps[find(idx[named['t0']])]
others=[c for c in comps.values() if c is not big]
print('support sizes in the component of t0:',sorted(set(sum(1 for q in x if q) for x in big)))
for c in sorted(others,key=len)[:12]: print(len(c),c[:6])
