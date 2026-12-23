"""python3 -B Test16.py path/to/Proof725/Law"""
from pathlib import Path
import sys
assert __debug__
pack=Path(sys.argv[1])
def mul(*args):
 z=[]
 for w in args:
    for c,u in w:
        if z and z[-1][0]==c:u+=z.pop()[1]
        if u%5:z.append((c,u%5))
 return z
def inv(w):
 return [(c,5-u)for c,u in reversed(w)]
def power(w,i):
 return mul(*([w if i>=0 else inv(w)]*abs(i)))
def spell(w):
 return ''.join('xy'[c]*u if u<3 else 'XY'[c]*(5-u) for c,u in w) or '-'
def digits(s):
 return [(i%2,int(u))for i,u in enumerate(s)]
def signed(s):
 return mul([(int(c.lower()=='y'),1 if c.islower() else 4) for c in s])
def canon(w):
 w=w[:]
 while len(w)>1 and w[0][0]==w[-1][0]:
    f=w.pop(0)
    w=mul(w,[f])
 assert len(w)>=2
 return min(spell(v[i:]+v[:i])for v in [w,inv(w)]for i in range(len(v)) if v[i][0]==0)
laws={canon(signed(l.split()[-1])):l.split()[-1] for l in (pack/'Basis.check').read_text().splitlines() if l.startswith('basis ') and int(l.split()[1])>564}
cand=(pack/'Short.check').read_text().splitlines()[1].split()[1:]
assert len(laws)==31 and len(cand)==156
print('candidate z h chosen-law radii(z_0,z_1,z_2,z_-2,z_-1,h) upper')
killed={11:[],13:[]}
for line in """
1112 xy
1211 xy
1314 xY
1323 xYY
1413 xY
2122 xxy
2221 xxy
2313 xxYYX
3242 XXyyx
3334 XXY
3433 XXY
4142 Xy
4232 Xyy
4241 Xy
4344 XY
4443 XY
""".strip().splitlines():
 s,u=line.split()
 assert s in cand
 g,z=digits(s),signed(u)
 h=mul(power(z,-5),g)
 assert canon(z) in laws and canon(h) in laws
 placement=lambda j:mul(power(g,j),z,power(g,-j))
 p=[placement(j)for j in (0,1,2,-2,-1)]+[h]
 radii=[len(v)for v in p]
 assert max(radii)<=19
 n=sorted(radii)[-2]
 killed[n].append(s)
 # h^5 = z_0^(-5) ... z_4^(-5) g^5
 assert power(h,5)==mul(*(power(placement(j),-5)for j in range(5)),power(g,5))
 for j in (1,2):
    assert placement(j-5)==mul(power(g,-5),placement(j),power(g,5))
 print(s,u,spell(h),laws[canon(h)],*radii,n)
assert all(len(a)==8 for a in killed.values())
print('by radius 11',*killed[11])
print('by radius 13 also',*killed[13])
