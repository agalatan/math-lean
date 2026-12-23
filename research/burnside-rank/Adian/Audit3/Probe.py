from pre125 import *
from itertools import combinations as pairs
alpha='abcde'
vec=[(1,0,0,0),(-2,-2,-2,-1),(0,1,0,0),(0,0,1,0),(0,0,0,1)]
U,V,W,Z=["eccdBDBEEDbDAecBDcbDeDEEAEcddaEBDaCeADBED","abEDBeAcEdadEBCaBabCDBBCBDaccbddBAeBebcdeAc","dBcdAAbEBdEcecbEDABcBeaBdEBEaEaDBCCaCbcecEaC","dEcecdBcdAAbEbbeeBADbeBBDCbdEEBdecAAeebCEcbdAc"]
def coord(j):
    i,h,k=j//25,(j//5)%5,j%5
    g=i**4+2*i*h+(i+3)*k
    return ((2+i+4*g)%5,(i+2*i**3+g)%5,(4+3*i+i**3+4*g)%5,(i+2*i**3)%5)
def weight(l):
    return [sum(coord(j//2)[i] for j in l if j%2)%5 for i in range(4)]
potential=[weight(walk(0,reps[i])[1]) for i in range(125)]
def cost(j):
    k=step(j//2,'xy'[j%2])
    return [(x+v-y)%5 for x,y,v in zip(potential[j//2],potential[k],weight([j]))]
weights=[cost(j) for j in range(250)]
def area(L):
    v=[0]*4
    z=[0]*6
    for e in L:
        z=[(x+3*(v[k]*e[l]-v[l]*e[k]))%5 for x,(k,l) in zip(z,pairs(range(4),2))]
        v=[(a+b)%5 for a,b in zip(v,e)]
    return v,z
def delta(edges):
    return area(weights[j] for j in edges)
def row(edges):
    v,z=delta(edges)
    return {**trim(Counter(j for j in edges if j in unknown)),**{250+i:x for i,x in enumerate(z) if x}}
def insert(u,d,piv):
    f={u:1}
    while d:
        k=min(d)
        if k not in piv:
            t=pow(d[k],-1,5)
            piv[k]=add({},d,t),add({},f,t)
            return
        a,b=piv[k]
        f=add(f,b,-d[k])
        d=add(d,a,-d[k])
def word(w):
    return [j for c in w for j in walk(0,marks[alpha.index(c.lower())])[1]*(1 if c.islower() else 4)]
def solve(edges,piv):
    d=row(edges); e={}
    while d:
        k=min(d)
        if k not in piv:return d
        a,b=piv[k]
        e=add(e,b,d[k])
        d=add(d,a,-d[k])
    return e
def init():
    piv={}
    for i,r in enumerate(start[:1125]):
        insert(i,row(r),piv)
        if i%125==124:print(i,len(piv),[a for k,(a,b) in piv.items() if k>=250])
    for u in U,V,W,Z:
        e=solve(word(u),piv)
        print(len(u),len(e),sum(e.values()),row(word(u)).get(250))
    return piv
if __name__=="__main__":init()
