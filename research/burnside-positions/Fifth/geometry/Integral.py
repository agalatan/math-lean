"""Finite incidence identities for Integral.md. Uses only Python's standard library."""
from itertools import product


def mod(g):
    return tuple(x % 5 for x in g)


def mul(x,y):
    a,b,c,d=x
    e,f,g,h=y
    return mod((a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h))


def det(u,v):
    return (u[0]*v[1]-u[1]*v[0])%5


def neg(v):
    return mod(-i for i in v)


def apply(g,v):
    a,b,c,d=g
    x,y=v
    return mod((a*x+b*y,c*x+d*y))


def move(g,f):
    return frozenset(apply(g,v) for v in f)


I,S,R,T=map(mod,[(1,0,0,1),(0,1,1,0),(-1,0,0,1),(1,1,0,1)])


def subgroup(*gens):
    found={I}
    while True:
        enlarged=found | {mul(g,s) for g in found for s in gens}
        if enlarged==found:
            return found
        found=enlarged


H={g for g in product(range(5),repeat=4) if det(g[:2],g[2:]) in (1,4)}
assert len(H)==240 and H==subgroup(S,R,T)
J=mul(S,R)
A=mul(J,T)
assert mul(J,J)==neg(I) and mul(A,mul(A,A))==I and mul(R,mul(T,R))==mod((1,-1,0,1))
V=set(product(range(5),repeat=2))-{(0,0)}
u,v,w=(1,0),(0,1),(1,1)
D=frozenset([u,v,neg(w)])
F={move(g,D) for g in H}
C=subgroup(T)
assert (len(V),len(F),len(C))==(24,40,5)
assert {g for g in H if move(g,D)==D}==subgroup(S,neg(mul(T,R)))
assert {g for g in H if apply(g,w)==w}==subgroup(S,mul(T,mul(T,R)))
assert {f for f in F if u in f}=={move(g,D) for g in C}
phi=[0,2,-1,1,-2]
selected={move(mul(g,mul(S,T)),D) for g in C}
for f in F:
    assert sum(phi[v[1]] for v in f)==5*((f in selected)-(move(neg(I),f) in selected))
neighbors={v:{z for z in V if det(v,z)==1} for v in V}
assert neighbors[u]=={apply(g,w) for g in C}
for v,w in product(V,repeat=2):
    n=sum(w in neighbors[z] for z in neighbors[v])
    assert n==(1 if det(v,w) else 5 if w==neg(v) else 0)
print("240 matrices, 40 signed triangles, 24 signed vertices")
print("Signed triangle weight sums and all 576 signed path counts agree")
