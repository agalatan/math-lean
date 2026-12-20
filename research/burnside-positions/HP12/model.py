# codex-2f29
from math import comb
from functools import reduce
from itertools import product
s='BBBACBBBACBBB'
n=len(s)+1
I=tuple(tuple(int(i==j) for j in range(n)) for i in range(n))
def aij(a,i,j):return int(i==j or j==i+1 and s[i]==a)
def shift(a):return tuple(tuple(aij(a,i,j) for j in range(n)) for i in range(n))
def mul(a,b):
    return tuple(tuple(sum(a[i][k]*b[k][j] for k in range(i,j+1))%5 for j in range(n)) for i in range(n))
def prod(*factors):return reduce(mul,factors,I)
def pw(a,m):
    r=I
    while m:
        if m%2:r=mul(r,a)
        m>>=1
        if m:a=mul(a,a)
    return r
def inv(a):return pw(a,24)
def cm(x,y):return prod(inv(mul(y,x)),x,y)
def show(t):
    return [(i+1,j+1,t[i][j]) for i in range(n) for j in range(i+1,n) if t[i][j]]
def hp(x,y,m=12):
    c=[I]
    for k in range(1,m+1):
        p=prod(*(pw(c[j],comb(k,j)) for j in range(1,k)))
        c.append(prod(inv(p),pw(x,k),pw(y,k)))
        assert mul(p,c[k])==mul(pw(x,k),pw(y,k))
    return c
def z(x,y):
    v=y
    for a in 'xyyxyxyyxxx':v=cm(v,x if a=='x' else y)
    return v
if __name__=="__main__":
    a,b,c=map(shift,'ABC')
    x=mul(a,inv(b)); y=mul(b,inv(c))
    for u,v in [(x,y),(y,x)]:
        print('u=',show(u),'v=',show(v))
        assert all(pw(t,5)==I for t in (u,v,mul(u,v),cm(u,v)))
        t=hp(u,v)
        assert all(pw(t[j],5)==I for j in range(5))
        assert all(t[j]==I for j in range(5,13))
        print('passed through 12')
        Z=z(u,v)
        print('z',show(Z),'[z,u]',show(cm(Z,u)),'[z,v]',show(cm(Z,v)))
        print('(u*v^2)^5',show(pw(prod(u,v,v),5))[:1])
