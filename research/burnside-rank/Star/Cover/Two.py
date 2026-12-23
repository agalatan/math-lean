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
    base = basis(elem)
    for w in ('1223','1243'):
        print('defect',w,*[f'{t}*{z}'for t,z in zip(defect(w),words) if t])
    A,B = orbs['1223'],orbs['1243']
    assert [rk(base+A),rk(base+B),rk(base+A+B)]==[27,28,39]
    P = [projected(O) for O in orbs.values()]
    assert rk(P)==rk([projected(A),projected(B)])==2
    print('elementary 8, with 1223 27, with 1243 28, with both 39')
    print('weighted projection rank 2')
    small = {w:basis(O) for w,O in orbs.items()}
    pairs = {(a,b) for a,b in itertools.combinations(missing,2)
             if rk(base+small[a]+small[b])==39}
    eligible = ['1132','1223','1231','1233','2132','2133','2231','2234']
    assert pairs == {tuple(sorted((a,b))) for a in eligible for b in ['1243','2233']}
    print('successful pairs',len(pairs))
if __name__=='__main__':
    main()
