"""An exact Z/125 assignment to the finite equations in Barrier.md."""
from Integral import I,S,T,H,V,F,D,apply,move,mul,mod,neg,det

# The four rows are the power substitutions (1,1), (2,1), (1,2), (2,2).
triangles = [
    [1,0,0,0,124,2,0,0,13,110,1,11,111,0,0,13,112,75,37,40],
    [2,0,0,10,113,14,20,75,16,0,122,112,2,30,100,36,59,100,104,60],
    [1,0,0,0,124,22,55,45,78,50,1,1,121,0,0,23,102,0,102,0],
    [2,10,115,0,123,99,100,120,71,110,122,122,2,115,5,16,14,0,99,5]
]
vertices = [
    [0,50,25,0,0,0,0,100,50,0,0,0],
    [5,40,30,120,0,0,100,95,5,115,105,55],
    [15,45,15,10,0,75,0,110,115,95,15,115],
    [75,25,40,120,10,110,120,120,5,60,60,5]
]


def opposite(f):
    return tuple(sorted(neg(v) for v in f))


def signed(tables,items,reverse):
    keys = sorted(a for a in items if a<reverse(a))
    result = []
    for row in tables:
        assert len(row)==len(keys)
        labels = dict(zip(keys,row))
        for a in keys:
            labels[reverse(a)] = -labels[a]
        result.append(labels)
    return result


L = signed(triangles,[tuple(sorted(f)) for f in F],opposite)
Y = signed(vertices,V,neg)
for row in range(4):
    for v in V:
        assert sum(label for f,label in L[row].items() if v in f)%125 == 0
        assert (5*sum(Y[row][z] for z in V if det(v,z)==1))%125 == 0


def chart(i,j,swap,g):
    # Evaluate after (a,b) -> (a^i,b^j), optionally exchanging the inputs.
    row = abs(i)-1 + 2*(abs(j)-1)
    sign = mod((1 if i>0 else -1,0,0,1 if j>0 else -1))
    h = mul(sign,mul(S,g) if swap else g)
    return row,h


def d(i,j,swap,g):
    row,h = chart(i,j,swap,g)
    return L[row][tuple(sorted(move(h,D)))]


def x(i,j,swap,g):
    return d(i,j,swap,g) + d(i,j,swap,mul(g,mul(S,T)))


def z(i,j,swap,g):
    row,h = chart(i,j,swap,g)
    return Y[row][apply(h,(1,1))] + 2*d(i,j,swap,g)


def scale(i):
    return {1:2,2:-1,-1:-2,-2:1}[i]


from itertools import product
from Integral import R,C

for i,j,swap,g in product([1,2,-1,-2],[1,2,-1,-2],[False,True],C):
    here = i,j,swap
    squared = (i,scale(j),swap) if swap else (scale(i),j,swap)
    t = mul(g,g)
    assert (d(*squared,g)-d(*here,t)-d(*here,mul(t,T)))%125 == 0
    assert (x(*squared,g)-z(*here,t))%125 == 0
    assert (z(*squared,g)-x(*here,mul(t,R)))%125 == 0
assert d(1,1,False,I) == 1
print("Four signed label tables and 480 power comparisons all agree modulo 125")
print("The seed triangle has label 1 and hence order 125")
