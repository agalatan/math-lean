"""Finite module check for Vanishing.md, using only the Python standard library."""
from itertools import product


def canon(g):
    g = tuple(x % 5 for x in g)
    return min(g, tuple(-x % 5 for x in g))


def mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return canon((a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h))


I, S, R, T = map(canon, [(1,0,0,1), (0,1,1,0), (-1,0,0,1), (1,1,0,1)])
G = sorted({canon((a,b,c,d)) for a,b,c,d in product(range(5), repeat=4)
            if (a*d-b*c) % 5 in (1,4)})
index = {g:i for i,g in enumerate(G)}
assert len(G) == 120
seen = {I}
while True:
    more = seen | {mul(g,s) for g in seen for s in (S,R,T)}
    if more == seen:
        break
    seen = more
assert seen == set(G)
J = mul(S,R)
A = mul(J,T)
assert mul(J,J) == mul(S,S) == mul(R,R) == mul(A,mul(A,A)) == I
assert mul(R,S) == mul(S,R) and mul(mul(R,T),R) == canon((1,-1,0,1))


from itertools import combinations


def subgroup(*gens):
    found = {I}
    while True:
        enlarged = found | {mul(g,s) for g in found for s in gens}
        if enlarged == found:
            return found
        found = enlarged


def apply(g,v):
    a,b,c,d = g
    x,y = v
    return canon((a*x+b*y,c*x+d*y))


def move(g,f):
    return frozenset(apply(g,v) for v in f)


def edge(v,w):
    a,b = v
    c,d = w
    return (a*d-b*c)%5 in (1,4)


V = {canon(v) for v in product(range(5), repeat=2) if v != (0,0)}
F = {frozenset(f) for f in combinations(V,3)
     if all(edge(v,w) for v,w in combinations(f,2))}
u,v,w = (1,0),(0,1),(1,1)
D = frozenset([u,v,w])
C = subgroup(T)
assert (len(V),len(F),len(C)) == (12,20,5)
assert {move(g,D) for g in G} == F
assert {apply(g,w) for g in G} == V
assert {g for g in G if move(g,D) == D} == subgroup(S,mul(T,R))
assert {g for g in G if apply(g,w) == w} == subgroup(S,mul(T,mul(T,R)))
assert {f for f in F if u in f} == {move(g,D) for g in C}
A2 = {v for v in V if v[1] in (2,3)}
assert len(A2) == 5
triangles = {f for f in F if len(A2 & f)%2}
assert triangles == {move(mul(g,mul(S,T)),D) for g in C}
assert len(triangles) == 5
neighbors = {v:{z for z in V if edge(v,z)} for v in V}
assert neighbors[u] == {apply(g,w) for g in C}
for v,w in product(V,repeat=2):
    assert len(neighbors[v] & neighbors[w])%2 == (v==w)
print("120 group elements, 20 triangles, 12 vertices")
print("Five vertex sums leave exactly the five T^i ST triangles")
print("Adjacency squared equals the binary identity")
