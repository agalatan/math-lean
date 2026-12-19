"""Joint cubic correction, independently in tensors through degree 3. codex-8e3d, #74."""
from itertools import product

if not __debug__:
    raise SystemExit("Enable assertions.")

alphabet = "abc"
field = range(5)
words = ["".join(w) for n in range(4) for w in product(alphabet, repeat=n)]


def inverse(w):
    return w[::-1].swapcase()


def comm(g, h):
    return inverse(g) + inverse(h) + g + h


def triple(g, h, k):
    return comm(comm(g, h), k)


def tensor(w):
    # Right-multiply by 1+X, or solve b(1+X)=a for the inverse.
    a = {m: int(not m) for m in words}
    for c in w:
        assert c.lower() in alphabet
        for m in (words if c.isupper() else reversed(words)):
            if m.endswith(c.lower()):
                a[m] = (a[m] + (-1 if c.isupper() else 1)*a[m[:-1]]) % 5
    return a


def determinant(m):
    (a,b,c), (d,e,f), (g,h,i) = m
    return (a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)) % 5


def translate(m, n):
    return [[(v+n*(i == j)) % 5 for j,v in enumerate(row)] for i,row in enumerate(m)]


def multiply(x, y):
    return [[sum(a*b for a,b in zip(row,col)) % 5 for col in zip(*y)] for row in x]


def combine(x, y, z, i, j, k):
    return [[(i*a+j*b+k*c) % 5 for a,b,c in zip(p,q,r)] for p,q,r in zip(x,y,z)]


def cubic(m):
    pairs = ("bc", "ca", "ab")
    return "".join(triple(u,v,w)*n for (u,v),row in zip(pairs,m)
                   for w,n in zip(alphabet,row))


t = "AABAACCaBcAAbcbcBCb"
target = tensor(t)
assert all(target[w] == 0 for w in words if 0 < len(w) < 3)
a = [[0,-1,-2], [1,-2,-1], [-1,-2,1]]
assert [determinant(translate(a,i)) for i in field] == [3,3,2,1,1]
assert all(tensor(cubic(translate(a,i))) == target for i in field)

p, q, r = "a", "aaBCC", "bbc"
engel = triple(q,r,q)*2 + triple(r,p,r)*2 + inverse(triple(p+q,q,p+q))
assert tensor(engel) == target
m = translate(a,2)
assert determinant([[1,0,0],[2,-1,-2],[0,2,1]]) == 3
identity = [[int(i == j) for j in range(3)] for i in range(3)]
square = multiply(m,m)
stab = []
for i,j,k in product(field, repeat=3):
    g = combine(identity,m,square,i,j,k)
    assert multiply(g,m) == multiply(m,g)
    if determinant(g) == 1:
        stab.append(tuple(map(tuple,g)))
assert len(set(stab)) == 31
print("Cubic tensor checked. Five nonsingular translates, 31 symmetries, three Engel factors.")
