"""Recover a literal free-group product from a saved search path."""
from pathlib import Path
if not __debug__: raise RuntimeError("Run with assertions enabled")
here=Path(__file__).parent
def inv(t):
    return t[::-1].swapcase()
def red(t):
    u=[]
    for c in t:
        if u and c==u[-1].swapcase(): u.pop()
        else: u.append(c)
    return ''.join(u)
def cyclic(t):
    v=red(t)
    i=0
    while i*2<len(v) and v[i]==v[~i].swapcase(): i+=1
    return v[i:len(v)-i], v[:i]
def conj(h,z):return red(h+z+inv(h))
def product(rs):return red(''.join(i*5 for i in rs))
J='aabAABaBBabAbbABababABABaBabAbABabbabABBAB'
import sys
src=here/(sys.argv[1] if len(sys.argv)>1 else 'seed50-steps.txt')
data=src.read_text().splitlines()
target,_,r,_=data[1].split(' ')
assert 1<=len(r)<=10 and r==red(r)
t,h=cyclic(r*5+J)
assert t==target
roots=[inv(r)]
L=[len(J),len(t)]
for s in data[2:]:
    u,i,r,k=s.split(' ');i=int(i);k=int(k)
    if u=='1':u=''
    a=t[i:]+t[:i]
    assert 0<=i<len(t) and a[:k]==(5*r)[:k] and 0<k<=5*len(r) and len(r)<=10
    h=min(red(h+t[:i]),red(h+inv(t[i:])),key=len)
    roots.append(conj(h,r))
    t,q=cyclic(inv((r*5)[k:])+a[k:])
    assert t==u
    h=red(h+q)
    assert red(product(roots)+conj(h,t))==J
    L.append(len(t))
assert not t and product(roots)==J
print('Lengths',L)
print('Growths', [(i+1,b,c) for i,(b,c) in enumerate(zip(L,L[1:])) if b<c])
print('roots',len(roots),'cost',sum(map(len,roots)))
assert roots == src.with_name(src.name.replace('-steps.txt','.txt')).read_text().splitlines()
