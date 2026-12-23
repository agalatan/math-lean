"""Small spelling and finite arithmetic checks for CentralRoots.md."""
from collections import Counter
from itertools import product
assert __debug__
J1='aabAABaBBabAbbABababABABaBabAbABabbabABBAB'
J2='aabABABaBBabAbABababABBABaBabAABabbabAbbAB'
for tag,w in (('J1',J1),('J2',J2)):
    turns=[]
    for c in w:
        g=c.lower()
        n=1 if c==g else -1
        if turns and turns[-1][0]==g:
            _,a=turns.pop()
            n+=a
        if n%5:turns.append((g,n%5))
    assert turns[0][0]!=turns[-1][0]
    assert all(sum(a for t,a in turns if t==g)%5==0 for g in 'ab')
    period=min(i for i in range(1,len(turns)+1) if turns[i:]+turns[:i]==turns)
    assert period==len(turns)
    print(tag,len(w),'letters;',period,'syllables, primitive')
P=list(product(range(5),repeat=3))
def x(u):
    i,j,k=u
    return (i+1)%5,j,(k+j)%5
def y(u):
    i,j,k=u
    return i,(j+3*(i-2)**2)%5,(k+j+2*i**3+i)%5
O={(0,0,0)}
while True:
    S=O|set(map(x,O))|set(map(y,O))
    if S==O:break
    O=S
assert O==set(P)
d=(2,1,2,2,1)
a={(i,tuple(t*z%5 for z in d)) for t in range(1,5) for i in O}
assert len(a)+1==501
print(len(O),'labels,',len(a)+1,'single-label values including zero')
