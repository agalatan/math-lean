"""Direct expansion of a certificate in the five-generator Magnus algebra.
No solver, imported repository modules, or generated matrices are needed.
"""
from pathlib import Path
from collections import Counter
import itertools

def alphabet(i):
    return {'':1, str(i):1}

def mul(a,b):
    v=Counter()
    for u,c in a.items():
        for w,d in b.items():
            if len(u+w)<=5: v[u+w]+=c*d
    return {u:c%5 for u,c in v.items() if c%5}

def power(g,n):
    t={'':1}
    for _ in range(n): t=mul(t,g)
    return t

def add(scale,p):
    total.update({w:c*scale for w,c in p.items()})

def linear(vec):
    return {str(i):u%5 for i,u in enumerate(vec) if u%5}

total=Counter()
charged=0
counts=Counter()
for line in Path(__file__).with_name('Witness.txt').read_text().splitlines():
    k,tag,key,*args=line.split()
    k=int(k)
    assert 0<k<5
    counts[tag]+=1
    if tag=='V':
        # Tensor of elements in ker Z. Each comes from a difference h-1 on the subgroup.
        assert len(key)==5 and set(key)<=set('0234') and not args
        p={'':1}
        for u in map(int,key):
            d=[0]*5
            d[u]=1
            d[1]-=u
            assert sum(i*x for i,x in enumerate(d))%5==0
            p=mul(p,linear(d))
        add(k,p)
    elif tag=='P':
        # Only the coefficient of degree five remains for a fifth power.
        assert len(key)==5 and key[1:]=='1000' and not args
        assert int(key[0]) in range(5)
        v=list(map(int,key))
        add(k,power(linear(v),5))
        if sum(v)%5==0: charged+=k*sum(i*x for i,x in enumerate(v))
    else:
        assert tag=='C' and len(args)==2
        d,j=map(int,args)
        assert 1<=d<=4 and 0<=j<5 and 1<=len(key)<=3 and set(key)<=set('01234')
        N={'':1}
        for r in range(5):
            for i in map(int,key): N=mul(N,alphabet((i+r*d)%5))
        # Geometric series before quotienting by the fifth powers X_j^5.
        inv={str(j)*i:(-1)**i for i in range(6)}
        add(k,mul(mul(alphabet(j),N),inv))
        add(-k,N)
assert charged%5==2
assert all(total[''.join(w)]%5==0 for n in range(6) for w in itertools.product('01234',repeat=n))
print('Checked all 3906 coefficients.',dict(counts),'Charge modulo five:',charged%5)
