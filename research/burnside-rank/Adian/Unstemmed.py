"""python3 -B Unstemmed.py path/to/math-lean path/to/Proof725"""
from collections import Counter
from functools import lru_cache
from itertools import product
from pathlib import Path
from runpy import run_path
import json
import sys
import subprocess

assert __debug__
repo,pack=map(Path,sys.argv[1:3])
if len(sys.argv)==3:
    for stems in ('12','13','23'):
        subprocess.run([sys.executable,'-B',*sys.argv,stems],check=True)
    sys.exit(0)
assert len(sys.argv)==4 and sys.argv[3] in ('12','13','23')
extra=list(map(int,sys.argv[3]))
print('additional stems',extra,flush=True)
cover=run_path(str(repo/'research/burnside-5/code/shear/adian-cover.py'))
ed,nv,ts=cover['incidence'](cover['fold'](cover['words']()))
weights=dict(zip(sorted(ed),map(int,(pack/'Angles.txt').read_text().splitlines()[1].split()),strict=True))
assert len(ed)==100
def rev(p):
    return tuple(5-p[-k] for k in range(len(p)))
def rotate(p,k):
    return p[k:]+p[:k]
def canon(w):
    return min(rotate(a,j) for a in (w,rev(w)) for j in range(0,len(w),2))
def cyclic(w):
    chain=[]
    def consume(c,k):
        if chain and chain[-1][0]==c:k+=chain.pop()[1]
        if k%5:chain.append((c,k%5))
    for a in w:
        assert a in 'abAB'
        consume(a.lower(),1 if a.islower() else -1)
    while len(chain)>1 and chain[0][0]==chain[-1][0]:consume(*chain.pop(0))
    if chain[0][0]=='b':chain.append(chain.pop(0))
    assert all(c=="ab"[j%2] for j,(c,k) in enumerate(chain))
    return tuple(v for c,v in chain)

words=json.loads(subprocess.check_output([sys.executable,'-B',str(pack/'Tagged.py'),str(repo),'--words']))
T={k:cyclic(x) for k,x in words.items()}
assert len(T)==194 and len(T['J1'])==36 and min(map(len,T.values()))==36
R=range(1,5)
roots=[p for m in (2,4) for p in product(R,repeat=m) if m==2 or p[:2]!=p[2:]]
periods=sorted({canon(p) for p in roots})
assert len(roots)==256 and len(periods)==68

paths=[w*5 for w in roots]+[(j+1,)+(1,)*9+(5-j,) for j in extra]
def fold():
    G=[{}]
    parent=[0]
    def new():
        m=len(parent);parent.append(m);G.append({});return m
    def find(i):
        while parent[i]!=i:
            parent[i]=parent[parent[i]];i=parent[i]
        return i
    def merge(i,j):
        todo=[(i,j)]
        while todo:
            i,j=map(find,todo.pop())
            if i==j:continue
            if i>j:i,j=j,i
            parent[j]=i
            for t,e in G[j].items():
                if t not in G[i]:G[i][t]=e
                else:todo.extend(zip(G[i][t],e,strict=True))
    for w in paths:
        q=0
        for i,s in enumerate(w):
            t=i%2
            if t not in G[q]:
                orbit=[q]+[new() for _ in range(4)]
                for j,d in enumerate(orbit):G[d][t]=rotate(orbit,j)
            q=find(G[q][t][s])
        merge(0,q)
    vertices=set()
    edges={i for i in range(len(G)) if find(i)==i and len(G[i])==2}
    A={}
    for i in edges:
        for t in (0,1):
            orbit=list(map(find,G[i][t]))
            assert orbit[0]==i and len(set(orbit))==5
            vertices.add((t,min(orbit)))
            for j,d in enumerate(orbit):
                assert list(map(find,G[d][t]))==rotate(orbit,j)
            A[i,t]={r:v for r,v in enumerate(orbit) if r and v in edges}
            assert A[i,t]
    tracks=[]
    for w in paths:
        q=0
        track=[]
        for i,s in enumerate(w):
            q=A[q,i%2][s]
            track.append(q)
        assert q==0
        tracks.append(track)
    counts=Counter(v for path in tracks for v in path)
    assert set(counts)==edges
    private=min(sum(counts[v]==1 for v in path) for path in tracks)
    assert private>0 and len(edges)-len(vertices)+1==len(paths)
    assert (len(edges),len(vertices),len(paths),private)==(3341,3084,258,2)
    print('graph edges vertices rank minimum-private',len(edges),len(vertices),len(paths),private)
    return A

A=fold()

@lru_cache(None)
def cmax(i,j,t):
    # Every possible stop of synchronous core walks. Cycles would fail recursion.
    return weights[j]+max([0]+[cmax(A[i,t][d],k,1-t) for d,k in ts[j,t].items() if d in A[i,t]])

cost=max(cmax(i,j,t)for i,t in A for j in ed)
assert cost*3<=55*64000
print('C maximum',cost,'/ 64000')
cmax.cache_clear()

def longest(axes):
    # Trie of the first 28 turns from all directed phases.
    pool={0:{},1:{}}
    for p in axes:
        for q in (p,rev(p)):
            a=q+q
            for i in range(len(q)):
                node=pool[i%2]
                for d in a[i:i+28]:node=node.setdefault(d,{})
    def rec(i,t,node):
        return 1+max((rec(j,1-t,node[d]) for d,j in A[i,t].items() if d in node),default=0)
    return max(rec(i,t,pool[t]) for i,t in A)

a=longest([p for k,p in T.items() if k!='J1'])
b=longest([T['J1']])
assert (a,b)==(20,13)
print('T maxima, others and J1',a,b)

def heavy():
    p=T['J1'];arcs=set()
    for i,t in A:
        for q in (p,rev(p)):
            for l in range(t,len(q),2):
                j,r=i,t
                for k in range(1,14):
                    if k>=10:
                        for u in A[j,r].values():arcs.add(((i,t),k,(u,1-r)))
                    j=A[j,r].get(q[(l+k-1)%len(q)]);r=1-r
                    if j is None:break
    starts={i for i,k,j in arcs}
    both=max((k+kk for i,k,j in arcs if j in starts for jj,kk,u in arcs if jj==j),default=0)
    assert both<=24,both
    print('J1 heavy arcs with successor, max consecutive sum',len(arcs),both)
heavy()

def move(i,t,word):
    for d in word:
        i=A[i,t].get(d)
        if i is None:return
        t=1-t
    return i

def depth(p):
    g=[]
    for i,t in A:
        if t!=1:continue
        j=move(i,1,rotate(p,1)*5)
        if j is None:continue
        assert i==j
        j=move(i,1,(p*5)[1:-1])
        assert j is not None
        for a,b in [(0,2 if p[0]==4 else 1),(2 if p[-1]==4 else 1,0)]:
            k=move(j,1,[(p[-1]+a)%5,(p[0]+b)%5])
            if k is not None:g.append((i,k))
    stable={i for i,t in A if t==1}
    for n in range(6):
        stable={i for i,k in g if k in stable}
        if not stable:return n
    raise AssertionError('six consecutive padded blocks')

hist=Counter(depth(p)for p in periods)
assert max(hist)<=5
print('P depth histogram',sorted(hist.items()))
