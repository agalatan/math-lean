"""Cross-characteristic affine lifts of exponent-five 5x5 monomial images."""
from itertools import product
from math import prod
from collections import Counter

def rotations(p):
    for i in range(len(p)):
        yield p[i:]+p[:i]

def canonical(p):
    return min(tuple(a*x%5 for x in q) for q in rotations(p) for a in range(1,5))

def rels(n):
    for k in range(1,n+1):
        for t in product('ab',repeat=k):
            s=''.join(t)
            if all(s<s[i:]+s[:i] for i in range(1,k)):
                yield s

def relation(p,t,s,r,skip):
    j,rho=r,0
    v=[0]*20
    for ch in s:
        if ch=='a': j=(j+1)%5; continue
        if rho<4: v[4*j+rho]+=1
        else:
            for k in range(4):v[4*j+k]-=1
        rho=(rho+p[j])%5
        j=(j+t)%5
    assert (j,rho)==(r,0)
    return v[:4*skip]+v[4*skip+4:]

def gaussian(row,B):
    for i in range(len(row)):
        if not row[i]: continue
        if B[i] is None:
            B[i]=row
            return
        while row[i]:
            a=B[i]
            q=a[i]//row[i]
            B[i]=row
            row=[u-q*v for u,v in zip(a,row)]

def order(B):
    if any(v is None for v in B): return 0
    d=abs(prod(v[i] for i,v in enumerate(B)))
    while d%5==0:d//=5
    return d

def lift(p,t,length=9):
    skip=next(i for i,k in enumerate(p) if k)
    B=[None]*16
    for w in rels(length):
        for r in range(5):
            v=relation(p,t,w*5,r,skip)
            if not any(v):continue
            for i in range(4):
                gaussian(v,B)
                v=[((v[e-1] if e%4 else 0)-v[4*(e//4)+3]) for e in range(len(v))]
        if order(B)==1:return len(w),1
    return length,order(B)

if __name__=='__main__':
    hist=Counter()
    for p in product(range(5),repeat=5):
        if sum(p)%5 or len(set(p))==1 or canonical(p)!=p: continue
        for t in range(5):
            k,d=lift(p,t)
            if d!=1: print('EXCEPTION',p,t,k,d,flush=True)
            hist[k,d]+=1
    assert sum(hist.values())==155 and all(d==1 and k<=7 for k,d in hist)
    print('degree 5, pivots at lengths',sorted(hist.items()))
