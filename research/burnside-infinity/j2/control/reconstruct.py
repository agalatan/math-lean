"""Reconstruct the exact J1 certificate, by searching for a five-block shear.
Run with Python 3.10+ and assertions enabled. J1.txt is only read at the end.
Uppercase denotes inverse letters. Rotations use zero-based left offsets.
"""
from pathlib import Path
from collections import deque
import re
if not __debug__: raise RuntimeError("Enable assertions")
here=Path(__file__).parent

def inv(t): return t[::-1].swapcase()
def red(t):
    s=[]
    for c in t:
        assert c in 'abAB'
        if s and s[-1]==c.swapcase():s.pop()
        else:s.append(c)
    return ''.join(s)
def cyclic(t):
    t=red(t)
    i=0
    while 2*i<len(t) and t[i]==t[~i].swapcase():i+=1
    return t[i:len(t)-i],t[:i]
def rot(t,i):return t[i:]+t[:i]
def code(t):return min(rot(t,i) for i in range(len(t))) if t else ''
def product(rs):return red(''.join(i*5 for i in rs))
def conjugate(h,t):return red(h+t+inv(h))

def no_overlap(x):
    assert cyclic(x)==(x,'')
    n=len(x)
    w=x*3
    # In a cycle of length 2n a window longer than 2p requires p<n.
    for p in range(1,n):
        for i in range(n):
            assert w[i:i+p+1]!=w[i+p:i+2*p+1],(i,p)

def neighbors(t):
    """Only use cyclic overlaps strictly longer than half a fifth power."""
    n=len(t)
    if n%5==0 and t[:n//5]*5==t:
        yield '',(0,t[:n//5],n)
        return
    for m in range(1,(2*n-1)//5+1):
        for i in range(n):
            a=rot(t,i)
            if a[0]==a[m-1].swapcase() or a[-1]==a[m-1]:continue
            k=m
            while k<min(n,5*m) and a[k]==a[k-m]:k+=1
            if 2*k<=5*m:continue
            p=a[:m]
            u,_=cyclic(inv((p*5)[k:])+a[k:])
            yield u,(i,p,k)

def solve(t):
    if not t:return []
    queue=deque([(t,[])])
    seen={code(t)}
    while queue:
        v,path=queue.popleft()
        for w,step in neighbors(v):
            if not w:return path+[step]
            tag=code(w)
            if tag in seen:continue
            seen.add(tag)
            queue.append((w,path+[step]))
    raise RuntimeError('No path found')

def extract(t,steps,verbose=False):
    """Invariant: t = (fifth powers so far) * h v h^-1 in the free group."""
    h='';roots=[];v=t
    for i,p,k in steps:
        a=rot(v,i)
        assert 0<=i<len(v) and 2*k>5*len(p) and a[:k]==(p*5)[:k]
        h=red(h+v[:i])
        roots.append(conjugate(h,p))
        w,q=cyclic(inv((p*5)[k:])+a[k:])
        h=red(h+q)
        assert red(product(roots)+conjugate(h,w))==t
        if verbose:print(f'  {len(v):2} -> {len(w):2}   rotate {i:2}, root {p:5}, remove {k:2} of {len(p)*5:2}')
        v=w
    assert not v and product(roots)==t
    return roots

def interchange(s,j,to_right):
    x,y=s[j:j+2]
    # Move x to the right by changing its conjugator, or move y to the left.
    pair=[y,conjugate(inv(y)*5,x)] if to_right else [conjugate(x*5,y),x]
    return s[:j]+pair+s[j+2:]

def optimize(s):
    """Try every root and every new position. Take the largest saving."""
    changes=0
    while True:
        best=0
        for i in range(len(s)):
            for right in [False,True]:
                v=s
                for j in (range(i,len(s)-1) if right else range(i-1,-1,-1)):
                    v=interchange(v,j,right)
                    delta=len(s[i])-len(v[j+int(right)])
                    if delta>best:best=delta;winner=v
        if not best:return s,changes
        assert product(s)==product(winner)
        changes+=1
        s=winner

def sigma(t,i):
    images={'a':'a'+'B'*i,'A':'b'*i+'A','b':'b','B':'B'}
    return red(''.join(images[ch] for ch in t))
def mod_b(v):
    return ''.join(x if x[0] in 'aA' else ['','b','bb','BB','B'][
        ((1 if x[0]=='b' else -1)*len(x))%5] for x in re.findall('a+|A+|b+|B+',v))

J='aabAABaBBabAbbABababABABaBabAbABabbabABBAB'
# Try every nonempty prefix and each of the four nonzero shear steps.
def cuts():
    for k in range(1,5):
        for p in range(1,len(J)+1):
            t=J[:p]
            if ''.join(mod_b(sigma(t,k*i)) for i in range(5))==J:
                yield k,t

def words(n):
    if n==0:
        yield ''
        return
    for v in words(n-1):
        for x in 'aAbB':
            if not v or v[-1]!=inv(x):yield v+x

def short(t):
    # A sufficient search test. Check up to three strict moves.
    v=cyclic(t)[0]
    queue=deque([(v,0)])
    seen={v}
    while queue:
        v,k=queue.popleft()
        if not v:return True
        if k>=3:continue
        for x,_ in neighbors(v):
            if x not in seen:
                seen.add(x)
                queue.append((x,k+1))
    return False

def discover():
    ((k,w),)=cuts()
    for n in range(7):
        for c in words(n):
            if short(red(c+sigma(w,1)+inv(sigma(c,k))+inv(w))) and short(red(''.join(sigma(c,j) for j in range(5)))):
                return k,w,c
    raise RuntimeError('No commuting element found')
k,w,c=discover()
print('Discovered step',k,'prefix',w,'helper',c)
assert (k,w,c)==(2,'aabAAB','ABa')
# These two short words prove c sigma(w) = w sigma^2(c) and N(c) = 1.
exchange=red(c+sigma(w,1)+inv(sigma(c,2))+inv(w))
norm=red(''.join(sigma(c,j) for j in range(5)))
for name,t in [('exchange',exchange),('norm',norm)]:
    path=solve(t)
    print(name,t)
    extract(t,path,True)
no_overlap(J)
print('No cyclic segment longer than two periods in J or its square.')
D=[mod_b(sigma(w,2*j)) for j in range(5)]
assert ''.join(D)==J
z=red(w+inv(sigma(c,1))+inv(c))
# For H_j use s^(2j) (c s)^(-e_j) in the shear extension, where e_j is
# the representative of 2j modulo five between -2 and 2.
def bridge(j):
    e=(2*j+2)%5-2
    if e>=0:
        return red(mod_b(red(''.join(sigma(inv(c),k) for k in range(e-1,-1,-1)))))
    return red(mod_b(red(''.join(sigma(c,k%5) for k in range(e,0)))))
H=[bridge(j) for j in range(6)]
print('D',D,'H',H,'z',z)
P=[red(inv(H[i])+D[i]+H[i+1]+inv(z)) for i in range(5)]
assert [len(t) for t in P]==[0,35,20,33,32]
assert red(''.join(conjugate(z*j,t) for j,t in enumerate(P))+z*5)==J
R=[]
for j,t in enumerate(P):
    path=solve(t)
    print(f'P{j} "{t}"   {len(path)} fifth powers')
    for root in extract(t,path,True):R.append(conjugate(z*j,root))
R.append(z)
assert product(R)==J
print('Before optimization',len(R),sum(map(len,R)))
R,count=optimize(R)
print('After optimization',len(R),sum(map(len,R)), 'moves',count)
assert product(R)==J
assert R==(here/'../../../burnside-widths/data/J1.txt').read_text().splitlines()
print('All 23 roots equal the repository list in the same order.')
R2=(here/'../../../burnside-widths/data/J1-ten.txt').read_text().splitlines()
assert len(R2)==25 and product(R2)==J
print('The alternative 25-root product gives the same word.')
