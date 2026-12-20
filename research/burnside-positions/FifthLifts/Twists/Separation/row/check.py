"""codex-2f29. Check five linear functionals per twist against all ideal generators."""
from itertools import product, permutations, combinations_with_replacement
W = "YXyXYxxyXXYxxyXYXyxYxyXYXyxxYXXyxxYXyXYxyx"
E = "YXYxyXyx"
plus=["yxyyxxyxy","XYX","yxyyXXyXXyxy","","yxyyx","yxyy",
     "XYXXYxYXX","XYXYXYYXX","yxyyxyxy","YXYX","yxyyXXyXXyxyX","yxyyxxyXX"]
minus=["yxyyxxyxy","XYXYXYxy","yxyyx","XYXYXXyx","yxyyxxyXyx","yxyyxYX","XYXYXYYXyyxy",
     "yxyyXYxx","XYXYXYYX","XYXYXXyyx","yxYx","yxyyxxyxyx","yxyyXyx","yxyyXYxYx"]
from pathlib import Path
D=6
I={():1}
X=list(range(5))
def addto(a,b,t=1):
    for w,c in b.items():
        u=(a.get(w,0)+c*t)%5
        if u: a[w]=u
        elif w in a:del a[w]
    return a
def mul(a,b):
    v={}
    for x,t in a.items():
        for y,s in b.items():
            if len(x)+len(y)<=D:
                z=x+y
                v[z]=(v.get(z,0)+t*s)%5
    return {i:c for i,c in v.items() if c}
def elem(i,n):
    import math
    return {(i,)*j:math.comb(n%5,j)%5 for j in range((n%5)+1)}
def expand(w,i=0):
    a=I.copy()
    for c in w:
       if c=='x': i=(i-1)%5
       if c=='X': i=(i+1)%5
       if c=='y': a=mul(a,elem(i,1))
       if c=='Y': a=mul(a,elem(i,-1))
    return a
def twist(k,i):
    a=elem(i,1); z=mul(mul(elem((i+1)%5,1),elem(i,k)),elem((i+2)%5,-1))
    return addto(mul(a,z),mul(z,a),-1)
def polar(T):
    r={}
    for o in set(permutations(T)):
        w=sum(o,())
        r[w]=(r.get(w,0)+1)%5
    return {w:c for w,c in r.items() if c}
def fifths():
    for s in combinations_with_replacement(X,5):yield polar(tuple((i,) for i in s))
    for s in combinations_with_replacement(X,4):
      for t in product(X,repeat=2):yield polar(tuple((i,) for i in s)+(t,))
def code(w):
    n=0
    for i in w:n=5*n+i+1
    return n

def test(k):
    raw=Path(__file__).with_name(f"row{k}.txt").read_text().split()
    z=bytes(int(c) for c in ''.join(raw))
    assert len(z)==5*19531 and max(z)<5
    def apply(r):
        r=[(code(w),a) for w,a in r.items()]
        return [sum(z[t*19531+i]*c for i,c in r)%5 for t in X]
    n=0
    for r in [twist(k,i) for i in X]+list(fifths()):
        if not r:continue
        d=min(map(len,r))
        for t in range(D-d+1):
            for v in product(X,repeat=t):
                for j in range(t+1):
                    q={v[:j]+w+v[j:]:c for w,c in r.items() if len(w)<=D-t}
                    assert apply(q)==[0]*5
                    n+=1
    assert n==21686
    for i in X:
        a=expand(W,i)
        assert min(len(w) for w in a if w)==4
        for j in X:
            b=expand(E,j)
            assert min(len(w) for w in b if w)==2
            assert apply(addto(mul(a,b),mul(b,a),-1))==[int(i==0 and j==t) for t in X]
    words=plus if k==2 else minus
    assert [g for g in words if (g.count('X')-g.count('x'))%5==1]==['yxyyxxyxy']
    print(f"k={k}: {n} ideal rows annihilated, 25 commutator values verified")
if __name__=="__main__":
    if not __debug__:raise Exception("Run without -O")
    for k in (2,-2):test(k)
