"""Finite bookkeeping for Mirror.md. No ordinary word problem oracle."""
from itertools import product, combinations

assert __debug__
def inv(w):
    return w[::-1].swapcase()
def red(w):
    a=[]
    for c in w:
        if a and a[-1]==c.swapcase():a.pop()
        else:a.append(c)
    return ''.join(a)
def cj(w,g):
    return red(inv(g)+w+g)
def eng(a,b,n):
    for _ in range(n):
        a=red(inv(a)+cj(a,b))
    return a
def subst(w,x,y):
    return red(w.translate(str.maketrans({'x':x,'X':inv(x),'y':y,'Y':inv(y)})))
for n in range(1,13):
    U,V=eng('x','y',n),eng('X','Y',n)
    assert subst(U,'Yx','y')==U and subst(V,'Yx','y')==cj(V,'y')
    assert subst(U,'xy','y')==cj(U,'y') and subst(V,'xy','y')==V
    assert subst(U,'X','Y')==V
print('Free-word shear identities through depth 12')
grid=set(product(range(5),repeat=2))
def diag(d):
    return {(i,j) for i,j in grid if (i-j-d)%5==0}
def add(p,q):
    return tuple((i+j)%5 for i,j in zip(p,q))
def neg(p):
    return tuple(-i%5 for i in p)
def s(p):
    return neg(p[::-1])
def path(d):
    w=[(0,d),(2*d,d),(2*d,3*d),(4*d,3*d),(4*d,0)]
    return [(i%5,j%5) for i,j in w]
def check(d):
    edges=diag(d)|diag(-d)
    seen={('u',0)}
    for _ in range(10):
        for i,j in edges:
            if ('u',i) in seen:seen.add(('v',j))
            if ('v',j) in seen:seen.add(('u',i))
    assert len(seen)==10 and len(edges)==10
    seq=path(d)
    assert set(seq)<=edges and seq[0][0]==seq[-1][1]==0
    assert all(seq[k][1-k%2]==seq[k+1][1-k%2] for k in range(4))
    assert {add(edge,(-1,-1)) for edge in edges}==edges
    print('d',d,'edges',len(edges),'path',seq)
for d in range(1,5):check(d)
pairs={'same diagonal':0,'path':0,'exception':0}
for p,q in combinations(sorted(grid),2):
    a,b=h=add(q,neg(p))
    d=(a-b)%5
    if not d:
        pairs['same diagonal']+=1
    elif (a+b)%5:
        assert h!=s(h) and {h,s(h)}<=diag(d)
        pairs['path']+=1
    else:
        orbit={(k*a%5,k*b%5) for k in range(5)}
        assert {(1,4),(4,1)}<=orbit
        pairs['exception']+=1
assert list(pairs.values())==[50,200,50]
print(pairs)
print('possible infinite-pair counts among the 25 indexed points',250,275,300)
