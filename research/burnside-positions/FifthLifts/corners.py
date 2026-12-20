"""Small independent check of the path in Fifth.Marker.H. Uppercase denotes inverse."""
from math import comb
w="YXyXYxxyXXYxxyXYXyxYxyXYXyxxYXXyxxYXyXYxyx"
e=(0,0,0,0)
def mul(g,h):
    t,a,b,c=g
    r,d,s,v=h
    return tuple(i%5 for i in [t+r,a+d,b+s+t*d,c+v+t*s+comb(t,2)*d])
def powers(g):
    h=e
    for _ in range(5):
        h=mul(h,g)
        yield h
p=e
walk=[]
corners=[]
for i,l in enumerate(w):
    walk.append(p)
    if w[i-1].lower()!=l.lower():
        corners.append((i,p,1 if l.lower()=='y' else -1))
    v=1 if l.islower() else -1
    p=mul(p,(v,0,0,0) if l.lower()=='x' else (0,v,0,0))
assert p==e and e not in walk[1:] and len(w)==42
assert len(corners)==len({p for i,p,v in corners})==36
print("Transition counts",sum(v==1 for i,p,v in corners),sum(v==-1 for i,p,v in corners))
for name,S in [('all',set(walk)),('corners',{p for i,p,v in corners}),('positive',{p for i,p,v in corners if v==1})]:
    print(name,len(S),[g for g in S if g!=e and set(powers(g)) <= S])
