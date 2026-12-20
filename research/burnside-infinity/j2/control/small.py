"""A cyclically reduced product of four fifth powers requiring growth."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"search"))
from expand import red,inv,cyc
if not __debug__:raise RuntimeError('Assertions required')
P,R,L,U,K,D='abbabba','BBABBABB','ABBAB','BABBAB','BABBA','ABBABBB'
T=L+P+U+P+K+'bb'
f=red(L+'abb'+inv(L))
g=red(D*2+f+inv(D*2))
assert P+inv(R)=='abb'*5 and L+R+U==D*2+L
assert L+R+U+R+K+'bb'==red(D*5+'b'*5)
assert T==red(f*5+g*5+D*5+'b'*5)=='ABBABabbabbaBABBABabbabbaBABBAbb'
print(T, 'roots',f,g,D,'b')
for v in [T,T*2]:
    n=len(v);assert cyc(v)==(v,0)
    for m in range(1,n//2):
        k=min(n,(5*m+1)//2)
        assert all((v+v)[i:i+k-m]!=(v+v)[i+m:i+k] for i in range(n))
    print('No cyclic half-power match or whole-word period below half the length at',n)
# A single 7 -> 8 expansion unlocks three strict moves.
v=L+R+U+P+K+'bb'
print('growth',len(T),'->',len(v))
for p,k,i in [(D,19,0),('bba',15,8),('b',5,0)]:
    v=v[i:]+v[:i]
    assert v[:k]==(p*5)[:k] and 2*k>len(p)*5
    v=cyc(inv((p*5)[k:])+v[k:])[0]
    print('after',p,len(v))
assert not v
