"""Partial centrality on the G-stable family of 116 roots. Input from Extra.cpp."""
from Two import signed, digits, rotate, axpy, zero, rk, basis
import itertools
import sys

def main():
    lines = sys.stdin.read().splitlines()
    assert lines[0] == 'checks 7140 rank 562 of 595'
    rows = {w:list(map(int,v)) for w,v in map(str.split,lines[1:])}
    assert all(len(v)==31 for v in rows.values())
    f = [w for w in rows if not w.isdigit()]
    assert len(f)==rk([rows[w] for w in f])==31
    group = list(itertools.product(range(1,5),range(1,5),range(2)))
    def transport(g,w):
        a,b,s = g
        z = ''.join(str(int(c)*(b if i%2 else a)%5) for i,c in enumerate(w))
        return signed(rotate(z,s))
    filled = sorted(signed(digits(z))[0] for z in f)
    for z in f:
        w,t = signed(digits(z))
        assert rows[z]==[t*x%5 for x in rows[w]]
    short = {w for w in rows if w.isdigit() and len(w)<=4 and
             (len(w)==2 or w[:2]!=w[2:]) and signed(w)[0]==w}
    extra = [{transport(g,u)[0] for g in group} for u in ('111144','211141')]
    assert len(short)==68 and list(map(len,extra))==[16,32]
    words = sorted(short | extra[0] | extra[1])
    missing = [w for w in words if w not in filled]
    assert len(words)==116 and len(filled)==31 and len(missing)==85
    print('classes 68 + 16 + 32, finite rank 31, complement 85')
    eqs = basis([rows[w]+[int(w==u) for u in words] for w in filled])
    def defect(w):
        a = rows[w]+[int(w==u) for u in words]
        for b in eqs:
            j = b.index(1)
            a = axpy(a,-a[j],b)
        assert not any(a[:31])
        return a[31:]
    action = [[(words.index(u),t) for u,t in (transport(g,w) for w in words)] for g in group]
    def orbit(d):
        out = []
        for perm in action:
            y = zero(116)
            for x,(i,k) in zip(d,perm):
                y[i] = x*k%5
            z = zero(31)
            for w,t in zip(words,y):
                if t:
                    z = axpy(z,t,rows[w])
            assert not any(z)
            out.append([y[words.index(w)] for w in missing])
        return out
    def projected(orb):
        q = zero(85)
        for (a,b,f),v in zip(group,orb):
            q = axpy(q,(-1)**f*a*b,v)
        return q
    elem = orbit([int(w in ('1112','1121')) for w in words])
    assert rk(elem)==8 and not any(projected(elem))
    base = basis(elem)
    projections = []
    dims = []
    for w in ('1223','1243','111213','121243'):
        orb = orbit(defect(w))
        projections.append(projected(orb))
        base = basis(base+orb)
        dims.append(len(base))
        print('adjoin',w,'rank',len(base))
    assert len(base)==85 and rk(projections)==4
    print('weighted projection rank 4')
if __name__=='__main__':
    main()
