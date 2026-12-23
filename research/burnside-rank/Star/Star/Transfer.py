"""Finite D calculations for the radius transfer. Pass the checkout root."""
from pathlib import Path
import sys
if not __debug__:
    raise RuntimeError("Enable assertions")
def inv(w):
    return w[::-1].swapcase()
def pwr(w,k):
    return w*k if k>=0 else inv(w)*(-k)
def D(w):
    out=[]
    for c in w:
        assert c in 'aAbB'
        l=c.lower()
        v=((1 if c==l else -1)+(out.pop()[1] if out and l==out[-1][0] else 0))%5
        if v:
            out.append((l,v))
    return out
def same(u,v):
    assert D(u)==D(v)
def at(u,v):
    return u+v+inv(u)
C='Aba'
L='abA'
def mark(i):
    return pwr(C,-i)+pwr('b',-i)+L+pwr('b',i-1)+pwr(C,i+1)
z,p,q,r,s=marks=[mark(i) for i in range(5)]
lengths=[len(D(w)) for w in marks]
assert lengths==[7,9,11,11,8]
print('marks',lengths)
roots=(Path(sys.argv[1])/'research/burnside-star/induction/data/Reverse.txt').read_text().split()
F=z+p+q+r+s
R=z+s+r+q+p
same(F,'abABB'*5)
same(R,''.join(w*5 for w in roots))
active=[len(D(w)) for w in roots if D(w*5)]
assert len(active)==20 and max(active)==45
print('reverse roots',len(roots),'active',len(active),'peak',max(active))
Fp=r+s+z+p+q
Rp=p+z+s+r+q
same(Fp,at(r+s,F))
same(Rp,at(p,R))
assert len(D(r+s))<=19 and len(D(p))<=9
print('cyclic bounds',4+2*19,45+2*9)
def shift(w,k):
    t='a'+pwr('b',-k)
    return at(pwr(C,-k)+pwr('b',-k),''.join({'a':t,'A':inv(t)}.get(c,c) for c in w))
def rho(w):
    return at(pwr(C,-2),w.translate(str.maketrans('bB','Bb')))
for i,w in enumerate(marks):
    for k in [-2,0,2]:
        same(shift(w,k),marks[(i+k)%5])
    same(rho(w),inv(marks[(1-i)%5]))
for k,letter in [(2,r),(-2,p),(0,q)]:
    cost=2*(len(D(pwr(C,-k)+pwr('b',-k)))+len(D(shift(letter,k))))
    print('shift',k,'extra cost',cost)
    assert cost=={2:22,-2:24,0:22}[k]
same(rho(at(z,q)),at(inv(p),inv(s)))
same(rho(at(inv(q),z)),at(s,inv(p)))
same(inv(p),q+r+s+inv(F)+z)
same(at(z,s+r+q),R+q+r+s+inv(F))
same(at(s,z+p+inv(r)),inv(r)+Fp+inv(Rp)+p+z)
same(q,inv(p)+inv(z)+inv(s)+inv(r)+Fp)
print('substitutions, reflections, pentagon rearrangements verified')
def free(w):
    out=[]
    for c in w:
        if out and out[-1]==c.swapcase():
            out.pop()
        else:
            out.append(c)
    return ''.join(out)
free_lengths=[len(free(w)) for w in marks]
assert free_lengths==[7,11,15,19,23]
print('free lengths',free_lengths)
for k,letter in [(2,r),(-2,p),(0,q)]:
    cost=2*(len(D(pwr(C,-k)+pwr('b',-k)))+len(D(shift(letter,k)))+2*len(D(shift(z,k))))
    assert cost=={2:66,-2:68,0:50}[k]
    print('compression shift',k,'extra cost',cost)
