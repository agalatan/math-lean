"""Sharp cyclic commutator bound from 9-letter windows of U."""
from Test76 import U,w,s,cyc,cm,inv
def windows(n):
    starts={}
    for i in range(len(U)):
        starts.setdefault((U*2)[i:i+n],[]).append(i)
    return {f:ix for f,ix in starts.items() if len(ix)>1}
def necklace(x):
    y=cyc(x)
    return min((z+z)[i:i+len(z)] for z in (y,inv(y)) for i in range(len(z)))
assert not windows(9)
assert windows(8)=={'abABAbaB':[10,22],'aBAbABab':[33,45]}
r=cm(U,w)
rs=s(r)
assert necklace(r)!=necklace(rs)
for (i,j),expect in [(starts,rs if starts[0]==10 else r) for starts in windows(8).values()]:
    for l,h in [(i,j),(j,i)]:
        X=(U*2)[l:l+46]
        Y=X[:(h-l)%46]
        m=cm(X,Y)
        assert len(cyc(m))==76 and necklace(m)==necklace(expect)
        print(l,h,len(Y),Y,'s(r)' if expect==rs else 'r')
# The same lower bound in C5*C5, with each syllable counted by
# shortest single-letter length, i.e. cost 2 on squares.
from itertools import groupby
S=[''.join(t) for _,t in groupby(U)]
n=len(S)
assert n==44 and len({tuple((S*2)[i:i+8]) for i in range(n)})==n
def gain(a,b):
    assert a[0].lower()==b[0].lower() and a!=b
    x,y=[len(c)*(1 if c[0].islower() else -1) for c in (a,b)]
    return abs(x)+abs(y)-abs((x-y+2)%5-2)
attained=[]
for i in range(n):
    for j in range(i+2,n,2):
        if S[i-1]==S[j-1]:continue
        t=0
        while S[(i+t)%n]==S[(j+t)%n]:t+=1
        r=len(''.join((S*2)[i:i+t]))
        L=gain(S[i-1],S[j-1])
        H=gain(S[(i+t)%n],S[(j+t)%n])
        cost=92-2*r-L-H
        assert cost>=76
        if cost==76:
            x=''.join((S*2)[i:i+n])
            y=''.join(S[i:j])
            assert necklace(cm(x,y))==necklace(rs if i==10 else cm(U,w))
            attained.append((i,j,t,r,L,H))
assert attained==[(0,32,7,7,2,0),(10,22,7,7,2,0)]
print("C5*C5 minima",attained)
