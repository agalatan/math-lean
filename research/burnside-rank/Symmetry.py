"""codex-2f29. Exact moments on roots inverted by a change of marks."""
from itertools import product
from math import comb

def normal(w):
    out=[]
    for c,e in w:
        if out and out[-1][0]==c:
            e+=out.pop()[1]
        if e%5:
            out.append((c,e%5))
    return tuple(out)

def inverse(w):
    return tuple((c,5-e) for c,e in w[::-1])

def gamma(w,i):
    if i==0 or i==5:
        return tuple((c,5-e if c==int(i==5) else e) for c,e in w)
    return tuple((1-c,(-e*(i if c==0 else pow(i,-1,5)))%5) for c,e in w)

def moments(w,x,y):
    # ell is the coordinate whose displacement is one on our unit vectors.
    ell=int(x==0)
    h=0
    m=[0]*4
    for c,e in w:
        t=(x if c else -y)*e
        if c==ell:
            for r in range(4):
                m[r]+=e*sum(comb(r,k)*h**(r-k)*t**k*pow(k+1,-1,5) for k in range(r+1))
        h=(h+t)%5
    assert h==0 and m[0]%5==1
    return m[1]%5, 2*(m[3]-3*m[1]*m[2]+2*m[1]**3)%5

def search(i):
    c=int(i==5)
    x,y=(0,1) if c else (1,i)
    found={}
    for n in range(1,9):
        for exps in product(range(1,5),repeat=n):
            t=tuple((c^(j%2),e) for j,e in enumerate(exps))
            q=normal(t+inverse(gamma(t,i)))
            if not q or q[0][0]!=c:
                continue
            if tuple(sum(e for k,e in q if k==a)%5 for a in range(2))!=(x,y):
                continue
            assert gamma(q,i)==inverse(q)
            z,k=moments(q,x,y)
            if k:
                found.setdefault((z,k),q)
        if len(found)==20:
            break
    assert len(found)==20
    for (z,k),q in sorted(found.items()):
        assert len(q)<=12
        print(i,z,k,''.join('ab'[a]*e for a,e in q))

for i in range(6):
    search(i)
