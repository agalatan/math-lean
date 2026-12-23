from Check import parse, reduce_word as mul, decode
from pathlib import Path
laws=[parse(l.split()[2]) for l in Path('../Law/Basis.check').read_text().splitlines() if l.startswith('basis ') and int(l.split()[1])>564]
def inv(w):
    return tuple((c,5-k) for c,k in reversed(w))
def conj(g,w):
    return mul(g,w,inv(g))
def find(t):
    g=()
    r=t
    while r[0][0]==r[-1][0]:
        g=mul(g,r[:1])
        r=mul(r[1:],r[:1])
    assert conj(g,r)==t
    for i,b in enumerate(laws):
        for s,q in [(False,b),(True,inv(b))]:
            for j in range(len(q)):
                if q[j:]+q[:j]==r:
                    u=mul(g,inv(q[:j]))
                    assert conj(u,q)==t
                    return '('+enc(u)+','+str(s).lower()+','+str(i)+')'
    raise ValueError(t)
def enc(w):
    return '['+','.join('('+str(bool(c)).lower()+','+str(k)+')' for c,k in w)+']'
print('''import Audit7.Local
/-! Exact implications of the 31 listed mixed fifth powers. Each factor is
a conjugator, an inversion flag and a zero-based index in the table. -/
namespace Wheel125.Local
open Wheel125.Polygon

variable {G : Type*} [Group G] {x y : G}
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
''')
for line in Path('Products.txt').read_text().splitlines():
    d,m,r,*words=line.split()
    assert len(words)==int(m)
    print('def fs'+d+' : List Factor :=\n  ['+',\n   '.join(find(parse(t)) for t in words)+']')
    print('theorem code'+d+' (hx : x^5 = 1) (hy : y^5 = 1) (l : Laws x y) :')
    print('    val x y '+enc(decode(d))+' ^ 5 = 1 :=')
    print('  verify hx hy l '+enc(decode(d))+' fs'+d+' (by decide +kernel)')
    print('#print axioms code'+d+'\n')
print('end Wheel125.Local')
