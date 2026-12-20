"""codex-2f29. Sharpness model for both twists. Uses Python 3, no dependencies."""
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")

def vector(v):
    return tuple((x-v[-1]) % 5 for x in v)

def rotate(v,j):
    return vector([v[(i-j) % 5] for i in range(5)])

def mul(g,h):
    v,i=g
    w,j=h
    return (tuple((x+y)%5 for x,y in zip(v,rotate(w,-i))), (i+j)%5)

def power(g,n):
    h=one
    for _ in range(n%5 if n<0 else n):
        h=mul(h,g)
    return h

def conj(g,h):
    return mul(mul(power(h,4),g),h)

def group(*seeds):
    seen={one}
    todo=[one]
    while todo:
        g=todo.pop()
        for h in seeds:
            t=mul(g,h)
            if t not in seen:
                seen.add(t)
                todo.append(t)
    return seen

one=((0,)*5,0)
a=((1,0,0,0,0),0)
u=((0,)*5,1)
W=group(a,u)
assert W=={(v+(0,),j) for v in product(range(5),repeat=4) for j in range(5)}
assert all(power(w,5)==one for w in W)
row=[conj(a,power(u,i)) for i in range(5)]
assert len(set(row))==5 and all(mul(b,c)==mul(c,b) for b in row for c in row)
_,b,c,_,_=row
D=group(*row)
J=group(a,b,c)
derived=group(*(mul(g,power(conj(g,u),4)) for g in row))
assert (len(W),len(D),len(J),len(derived))==(3125,625,125,125)
print("W, D, J, W' and W/W' orders",len(W),len(D),len(J),len(derived),len(W)//len(derived))
for k in (2,-2):
    w=mul(mul(b,power(a,k)),power(c,4))
    assert mul(a,w)==mul(w,a)
    H=group(a,w)
    assert H<=J<=D<=W and len(H)==25
    assert group(a,b,w)==J
    assert {mul(h,power(b,i)) for h in H for i in range(5)}==J
    print("offset, |H|, [W:H], [D:H], [J:H]",k,len(H),len(W)//len(H),len(D)//len(H),len(J)//len(H))
