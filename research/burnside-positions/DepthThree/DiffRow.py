"""codex-2f29. An abelian first difference row forces the fourth Engel identity.
This proof uses 78 central errors, no external group data or packages.
The 14-generator candidate was obtained by projecting the HWW table.
Run with Python 3 and assertions enabled.
"""
from functools import lru_cache
from itertools import combinations

# The listed row (j,i) is a proposed expression for [g_j,g_i].
# Unlisted commutators with j>i are proposed to be trivial.
table = {
(2,1):[3],
(3,1):[4],
(3,2):[5],
(4,1):[6],
(4,2):[7,9,11,12,13,14,14,14],
(5,1):[7],
(5,2):[8],
(5,3):[9,9,9,9,10,11,11,11,11,12,12,12,13,14,14,14,14],
(5,4):[10,10,13,14,14,14],
(6,2):[12,12,12,13,13,13,14,14],
(7,1):[10,12,12,12,14,14],
(7,2):[9,9,10,10,11,11,13,13,13,13],
(7,3):[10,10,12,12,12,12,13,13,13,13,14,14],
(7,5):[12,12,12,12,13,14,14,14,14],
(8,1):[9],
(8,2):[11,12,12,12,12,14],
(8,3):[11,11,11,11,12,12,12,12,13,13,13,14,14],
(8,4):[12,12,13,14,14],
(8,5):[13,13,13,13,14,14,14,14],
(8,7):[13,13],
(9,1):[10],
(9,2):[11],
(9,3):[12,12,13,13,13,13,14,14,14],
(9,5):[13,13,13],
(9,8):[14,14,14,14],
(10,2):[12,12,12,12,13,13,14,14],
(11,1):[12],
(11,2):[13,14,14,14,14],
(11,3):[13,13,13,13],
(11,5):[14,14,14,14],
(12,2):[13],
(13,2):[14],
}
parents = {(2,1),(3,1),(3,2),(4,1),(5,1),(5,2),
           (8,1),(9,1),(9,2),(11,1),(12,2),(13,2)}
assert sorted(table[p][0] for p in parents if len(table[p]) == 1) == list(range(3,15))
letters = range(1,15)
for (j,i),w in table.items():
    assert 1 <= i < j <= 14 and all(j < k <= 14 for k in w)
assert (4,3) not in table
pairs = [(j,i) for i,j in combinations(letters,2) if (j,i) not in parents and (j,i)!=(4,3)]
assert len(pairs) == 78
# Error vectors are packed in base 2^32. The last coordinate counts every
# use of a central error so that no digit can ever carry to the next.
base = 2**32
columns = {p:base**i + base**78 for i,p in enumerate(pairs)}
def unpack(z):
    assert z < base**79
    return [(z >> (32*i) & (base-1)) % 5 for i in range(78)]

@lru_cache(maxsize=65536)
def append(w,i):
    if not w or w[-1] < i:
        return w+(i,),0
    j = w[-1]
    if j == i:
        return (w[:-4] if w[-4:] == (i,)*4 else w+(i,)),0
    # w = w0 j. Replace j i by i j [j,i]. Then collect left to right.
    u,e = append(w[:-1],i)
    for symbol in (j,*table.get((j,i),())):
        u,f = append(u,symbol)
        e += f
    return u,e + columns.get((j,i),0)

def collect(w):
    u,e = (),0
    for i in w:
        u,f = append(u,i)
        e += f
    return u,e

basis = {}
def add(z,r=0):
    row = [(a-b)%5 for a,b in zip(unpack(z),unpack(r))]
    for i,s in sorted(basis.items()):
        if row[i]:
            row = [(a-b*row[i])%5 for a,b in zip(row,s)]
    if any(row):
        i = next(i for i,t in enumerate(row) if t)
        basis[i] = [a*pow(row[i],-1,5)%5 for a in row]

# Compare the two bracketings of g_k g_j g_i.
for i,j,k in combinations(letters,3):
    a,e = collect((j,i))
    w,f = collect((k,*a))
    b,g = collect((k,j))
    u,h = collect((*b,i))
    assert u == w
    add(e+f,g+h)
assert len(basis) == 68
print('364 associativity tests, rank',len(basis))
for root in ['12','112','122','132','223','233','1112','1122','1132','11112']:
    w,e = collect(tuple(map(int,root))*5)
    assert w == ()
    add(e)
assert len(basis) == 78
print('10 fifth powers, total rank',len(basis))
