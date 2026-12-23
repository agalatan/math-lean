"""Orbits and the short fifth-power subspace. Input is the output of Extra.cpp."""
import itertools
import sys
from functools import cache

def axpy(x, a, y):
    return [(u + a*v) % 5 for u,v in zip(x,y)]

def zero(n):
    return [0]*n

def basis(rows):
    pivots = {}
    for row in rows:
        while any(row):
            p = next(i for i,t in enumerate(row) if t)
            if p not in pivots:
                pivots[p] = [x*pow(row[p], -1, 5)%5 for x in row]
                break
            row = axpy(row, -row[p], pivots[p])
    return [pivots[p] for p in sorted(pivots)]

def rk(rows):
    return len(basis(rows))

def digits(w):
    return ''.join(str(sum(1 if c.islower() else -1 for c in group)%5)
                   for _, group in itertools.groupby(w,str.lower))

def rotate(w,k):
    return w[k:]+w[:k]

@cache
def signed(w):
    t = ''.join(str(5-int(c)) for c in w[::-1])
    p = min(rotate(w,i) for i in range(0,len(w),2))
    q = min(rotate(t,i) for i in range(1,len(w),2))
    assert p != q
    return (p,1) if p < q else (q,-1)

def main():
    lines = sys.stdin.read().splitlines()
    assert lines[0] == 'checks 7140 rank 562 of 595'
    rows = {w:list(map(int,v)) for w,v in map(str.split,lines[1:])}
    assert all(len(v)==31 for v in rows.values())
    f = [w for w in rows if not w.isdigit()]
    assert len(f)==rk([rows[w] for w in f])==31
    for z in f:
        u = digits(z)
        if len(u)<=4:
            assert rows[z]==rows[u]
    filled = sorted(signed(digits(z))[0] for z in f if len(digits(z))<=4)
    words = sorted(w for w in rows if w.isdigit() and len(w)<=4 and
                   (len(w)==2 or w[:2]!=w[2:]) and signed(w)[0]==w)
    missing = [w for w in words if w not in filled]
    assert len(words)==68 and len(filled)==29 and len(missing)==39
    assert rk([rows[w] for w in words])==rk([rows[w] for w in filled])==29
    print('classes 68, finite rank 29, complement 39')
    eqs = basis([rows[w]+[int(w==u) for u in words] for w in filled])
    def defect(w):
        a = rows[w]+[int(w==u) for u in words]
        for b in eqs:
            j = b.index(1)
            a = axpy(a,-a[j],b)
        assert not any(a[:31])
        return a[31:]
    def vector(v):
        return [v.get(w,0) for w in words]
    def reduced(a):
        return [a[words.index(w)] for w in missing]
    group = list(itertools.product(range(1,5),range(1,5),range(2)))
    def transport(g,w):
        a,b,s = g
        z = ''.join(str(int(c)*(b if i%2 else a)%5) for i,c in enumerate(w))
        return signed(rotate(z,s))
    action = [[(words.index(u),t) for u,t in (transport(g,w) for w in words)] for g in group]
    def orbit(d):
        out = []
        for perm in action:
            y = zero(68)
            for x,(i,k) in zip(d,perm):
                y[i] = x*k%5
            z = zero(31)
            for w,t in zip(words,y):
                if t:
                    z = axpy(z,t,rows[w])
            assert not any(z)
            out.append(reduced(y))
        return out
    def projected(orb):
        q = zero(39)
        for (a,b,f),v in zip(group,orb):
            q = axpy(q,(-1)**f*a*b,v)
        return q
    elem = orbit(vector({'1112':1,'1121':1}))
    assert rk(elem)==8 and not any(projected(elem))
    orbs = {w:orbit(defect(w)) for w in missing}

    from Check import decode, parse, signed as cyclic
    from collections import Counter
    from pathlib import Path
    with open(Path(__file__).with_name('Products.txt')) as inp:
        for line in inp:
            d,m,r,*words0=line.split()
            if d=='2444':
                rel=Counter()
                for u,i in [(decode(d),1)]+[(parse(w),-1) for w in words0]:
                    a,b=cyclic(u)
                    rel[a]+=b*i
                break
    extra=orbit(vector(rel))
    base=basis(elem+extra)
    from Check import reduce_word as mul
    A,B = orbs['1223'],orbs['1243']
    mix=[axpy(x,1,y) for x,y in zip(A,B)]
    assert len(base)==16 and rk(base+A+B)==39
    assert rk(base+[projected(A),projected(B)])==18
    assert rk(base+mix)==38 and rk(base+mix+[projected(A)])==39
    for (a,b,f),v in zip(group,A):
        assert rk(base+mix+[axpy(v,-pow(((-1)**f*a*b)%5,-1,5),A[0])])==38
    print("ranks: base 16, plus two weighted lines 18, plus mixed orbit alone 38, both orbits 39")
    @cache
    def canon(w):
        while len(w)>1 and w[0][0]==w[-1][0]:
            w=mul(w[1:],w[:1])
        if len(w)<=1:return '',0
        if w[0][0]:w=w[1:]+w[:1]
        z=''.join(str(i) for _,i in w)
        for i in range(2,len(w)+1,2):
            if z[:i]*(len(z)//i)==z:
                name,sign=signed(z[:i]);return name,(len(z)//i)*sign%5
    def minus(t):
        return tuple((i,5-k) for i,k in reversed(t))
    @cache
    def repeated(t,k):
        return mul(*([t]*k if k<=2 else [minus(t)]*(5-k)))
    @cache
    def project(p):
        a,b=p
        v=[canon(a),canon(b)]
        x,y=v
        for w in words:
            z=mul(*(repeated(p[i%2],int(q)) for i,q in enumerate(w)))
            v.append(canon(z))
        return v
    def applyrow(v,d):
        a={}
        for i,q in enumerate(d):
            if q==0:continue
            u,t=v[i]
            if t:a[u]=(a.get(u,0)+q*t)%5
        return {k:x for k,x in a.items() if x}
    def lift(d):
        ab=[0,0]
        for q,w in zip(d,words):
            for i,z in enumerate(w):ab[i%2]-=q*int(z)
        return [v%5 for v in ab]+d
    def test(name, maps):
        # Work first on the missing columns and lift with the finite-kernel basis.
        V=base.copy()
        if name:
            V+=[[sum(c*orbs[w][i][j] for w,c in name)%5 for j in range(len(missing))] for i in range(32)]
        V=basis(V)
        def fromMiss(v):
            d=zero(len(words))
            for w,x in zip(missing,v):
                if x:d=axpy(d,x,defect(w))
            return lift(d)
        D=[fromMiss(v) for v in V]
        piv={}
        def add(row):
            while row:
                p=max(row,key=lambda s:(len(s),s))
                if p not in piv:
                    piv[p]={k:v*pow(row[p],-1,5)%5 for k,v in row.items()}
                    return
                c=row[p]
                for k,v in piv[p].items():
                    row[k]=(row.get(k,0)-c*v)%5
                    if not row[k]:del row[k]
        for p in maps:
            T=project(p)
            for d in D:add(applyrow(T,d))
        assert sum(len(w)<=4 for w in piv)==len(D)
        print('span',name,len(D),sum(len(w)<=4 for w in piv), 'total rank',len(piv), 'cols',len(set().union(*piv.values())),flush=True)
    maps=[]
    for a,b,f in group:
        X=((f,a),);Y=((1-f,b),)
        maps += [(X,Y),(X,X+Y),(X+Y,X),(X+Y,Y+X)]
        for u in range(1,5):
            for v in range(1,5):
                maps.append((X,X*u+Y*v))
                maps.append((X+Y,X*u+Y*v))
    maps=list(dict.fromkeys([(mul(z),mul(w)) for z,w in maps]))
    print(len(maps))
    for name in [[('1223',1),('1243',1)],[],[('1223',1)],[('1243',1)]]:
        test(name,maps)

if __name__=='__main__':main()
