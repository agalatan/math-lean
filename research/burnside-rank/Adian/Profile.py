from collections import Counter
import csv,sys
from pathlib import Path
p=Path(sys.argv[1])/'research'/'burnside-infinity'
t=list(map(int,Path(sys.argv[2]).read_text().split()))
assert len(t)==12500
def shift(s):
    v=c=0
    for a in s:
        for j in range(1 if a.islower() else 4):
            i=4*v+2*(a.lower()=='y')
            v=t[i];c+=t[i+1]
    assert not v
    return c%5
def inv(s):return s[::-1].swapcase()
def bracket(a,b):return inv(a)+inv(b)+a+b
def sub(w,x,y):
    d=dict(a=x,b=y,A=inv(x),B=inv(y))
    return ''.join(d[c]for c in w)
def chart(w):
    return [shift(sub(w,x,y))for x,y in [('x','y'),('y','x'),('x','Y'),('Y','x'),('X','y'),('y','X'),('X','Y'),('Y','X')]]
j1='aabAABaBBabAbbABababABABaBabAbABabbabABBAB'
j2=(p/'j2'/'search'/'J2.txt').read_text().strip()
rows=list(csv.DictReader((p/'shlepkin'/'Shlepkin-89.csv').open()))
assert len(rows)==89
for w in (j1,j2):
    print(w,chart(w))
for key in ('signed_relator','changed_generators_relator'):
    hits={r['catalogue_id']:chart(r[key]) for r in rows}
    print(key,len(hits),Counter(v[0]for v in hits.values()))
    print('nonzero in some marking',[k for k,v in hits.items() if any(v)])
    for k,v in hits.items():
        if v[0]:print(k,v)
l=['xy','xyx','xyyx']
h=l
for level in range(2):
    l,h=([l[i]+h[(i+1)%3]+l[(i+2)%3]for i in range(3)],
         [h[(i+2)%3]+l[(i+1)%3]+h[i]for i in range(3)])
marks=[l[1]+inv(l[0]),l[2]+inv(l[0])]+[l[0]+y for y in h]
targets=["eccdBDBEEDbDAecBDcbDeDEEAEcddaEBDaCeADBED","abEDBeAcEdadEBCaBabCDBBCBDaccbddBAeBebcdeAc","dBcdAAbEBdEcecbEDABcBeaBdEBEaEaDBCCaCbcecEaC","dEcecdBcdAAbEbbeeBADbeBBDCbdEEBdecAAeebCEcbdAc"]
for w in targets:
    s=''.join(marks['abcde'.index(c.lower())] if c.islower() else inv(marks['abcde'.index(c.lower())])for c in w)
    print(len(w),shift(s))
g='y'
for c in 'xyyxyxyyxxx':g=bracket(g,c)
print('34',shift(g),shift(bracket(g,'x')))
for k in range(3,8):
    l,h=([l[i]+h[(i+1)%3]+l[(i+2)%3]for i in range(3)],
         [h[(i+2)%3]+l[(i+1)%3]+h[i]for i in range(3)])
    d=[l[i]+h[(i+1)%3] for i in range(3)]
    p,q,r=[d[(2-k+i)%3]for i in range(3)]
    a,b=p+inv(q),q+inv(r)
    rho=bracket(bracket(b,a),a)
    print('level',k,len(rho),shift(rho))
    assert shift(rho)==2**(k-3)%5


def twist(w):
    return [shift(sub(w,'x','y'+'x'*i))for i in range(5)]
def flip(w):
    return [shift(sub(w,'x'+'y'*i,'y'))for i in range(5)]
assert twist(j2)==[0,1,1,4,4] and flip(j2)==[0]*5
assert twist(j1)==[0,0,1,4,0]
print("J1 twist",twist(j1),flip(j1))
print("J2 twist",twist(j2),flip(j2))
for key in ('signed_relator','changed_generators_relator'):
    hit=[r['catalogue_id'] for r in rows if any(twist(r[key])+flip(r[key]))]
    print(key,'nonzero on either shear family',len(hit),','.join(hit))
def e(s):return [shift(sub(s,x,y)) for x,y in [('x','y'),('x','yx'),('x','yxx'),('xy','y'),('xyy','y')]]
for w in targets:
    s=''.join(marks['abcde'.index(c.lower())] if c.islower() else inv(marks['abcde'.index(c.lower())])for c in w)
    print('tuple',len(w),e(s.translate(str.maketrans('xyXY','abAB'))))

def fill(w):
    s=''.join(marks['abcde'.index(c.lower())] if c.islower() else inv(marks['abcde'.index(c.lower())])for c in w)
    return s.translate(str.maketrans('xyXY','abAB'))
def phi(w):return twist(w)[:4]+[flip(w)[1]]
from itertools import product
V=list(map(phi,[*map(fill,targets),j1,j2]))
print('five columns UVWZ J1 J2',V)
def dot(x,y):return sum(i*j for i,j in zip(x,y))%5
A=[t0 for t0 in product(range(5),repeat=5)if [dot(t0,z)for z in V]==[0,0,0,0,0,1]]
assert len(A)==1
def beta(w):return dot(phi(w),A[0])
print('isolating covector',A)
for key in ('signed_relator','changed_generators_relator'):
    print(key,'nonzero beta',[(r['catalogue_id'],beta(r[key])) for r in rows if beta(r[key])])
roots="X Y Xy XY Xyy XXy XXY XYY XXyy XXYY XYxy XYxY XYXy XyXyy XXyxy XXyxY XXyXy XXyXY XXYxy XXYxY XXYXy XXYXY XYxyy XYxYY XYXyy XYXYY XYYxy XYYxY XYYXy".translate(str.maketrans('xyXY','abAB')).split()
print('short powers with nonzero beta',[(w,beta(w*5)) for w in roots if beta(w*5)])
