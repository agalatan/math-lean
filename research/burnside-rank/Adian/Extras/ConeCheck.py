"""Local arithmetic for ConeCheck.md, independent of the LP tables."""
from itertools import product
from fractions import Fraction as Q
assert __debug__
def shift(p,k):
    return p[k:]+p[:k]
def rev(p):
    return tuple(5-p[-i] for i in range(len(p)))
def orbit(p):
    return {p,rev(p),shift(p,2),shift(rev(p),2)}
def family(p):
    return min(tuple(v*(a if i%2==0 else b)%5 for i,v in enumerate(shift(r,s)))
      for r,s,a,b in product((p,rev(p)),range(4),(-1,1),(-1,1)))
types={min(orbit(p)) for p in product(range(1,5),repeat=4) if p[:2]!=p[2:]}
active={tuple(map(int,t)) for t in ('1114','1124','1242','2223')}
short={p for p in types if family(p) in active}
assert min(orbit((1,2,4,2))) in short
assert all((a+c==5)!=(b+d==5) for a,b,c,d in short)
gap=types-short
print(len(types), 'types,',len(short),'short,',len(gap),'padded')
for t in range(2):
    owner={}
    for p in types:
        for i in (0,1):
            for j in (0,2):
                v=shift(rev(p) if i else p,j+t)
                assert v not in owner
                owner[v]=(p,i,j)
    assert len(owner)==240
print('two colors, four distinct directed phases per primitive type')
assert 2*4+4<=4*100-1  # 12 internal turns see at most one defect
assert 2*(8*100+1)+2<=16*100+10 # equal M coefficients
assert 2*Q(16*100+10,100*100)<=1
# Exact minima after paying all ends at l>=2 or a mixed marked vertex.
# Twice the slack after paying the ends is 59l+3r-120+24(k-r).
for l,k,r in product(range(1,14),range(14),range(14)):
    if not ((k==0 and r==0) or (1<=r<=min(l,k))): continue
    spare=60*(l+k-2)-36*(k-r)-(l-r)-58*r
    assert spare==59*l+3*r-120+24*(k-r)
    assert spare>=-96
    if l>=2 and l+k>=3: assert spare>=1
assert 10+2*16+18==60 and 18*5==90
assert (-Q(119,10)) > -60+48
print('arc estimates, large vertex bounds, and strict Euler gap passed')
# Extra exterior E, using half units. The two incident rays face
# small (S includes the core) or padded (L) sectors. For the case
# of two S rays test here only the case with L also present.
for k in range(2,7):
    for v in product("SL",repeat=k):
        d=k+1
        left=60*(d-2)
        for a,b in zip(v,v[1:]):
            left-=36 if a==b=="S" else 1 if a==b=="L" else 19
        left-=int(v[0]=="L")+int(v[-1]=="L")
        if v[0]==v[-1]=="S":
            if "L" in v:
                assert left>=72
        elif v[0]==v[-1]=="L":
            assert left>=56
        else:
            assert left>=40
# Degrees >= 8 have 12(d-2)-1 >= 71 units.
assert 12*(8-2)-1>=71
print('distinguished boundary transition budgets passed')
