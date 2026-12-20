"""A separate bounded change-of-generators search in the cyclically reduced free product."""
from collections import deque
from itertools import product
from functools import lru_cache
from pathlib import Path
normalize=(0,1,3,2,4)

def add(w,k,v):
    if w and w[-1][0]==k:v+=w.pop()[1]
    if v%5:w.append((k,v%5))
def base(s):
    w=[]
    for c in s:
        i=ord(c.lower())-97
        add(w,1,-i)
        add(w,0,1 if c.islower() else -1)
        add(w,1,i)
    return canonical(w)

def canonical(w):
    while len(w)>1 and w[0][0]==w[-1][0]:
        k,v=w.pop(0)
        add(w,k,v)
    if len(w)<=1:return tuple([1]*len(w))
    d=tuple(v for k,v in w)
    assert len(d)%2==0
    best=None
    for v in (d,d[::-1]):
        for i in range(len(d)):
            line=v[i:]+v[:i]
            scale=(normalize[line[0]],normalize[line[1]])
            a=tuple(scale[j%2]*c%5 for j,c in enumerate(line))
            if best is None or a<best:best=a
    return best

def image(s,p,q):
    # x^p and y^q are substituted before x is sent to xy.
    w=[]
    for j,k in enumerate(s):
        if j%2:add(w,1,q*k);continue
        n=(k*p+2)%5-2
        for _ in range(abs(n)):
            if n>0:
                add(w,0,1);add(w,1,1)
            else:
                add(w,1,-1);add(w,0,-1)
    return w

@lru_cache(None)
def neighbours(s,cap):
    out=set()
    for word in (s,s[1:]+s[:1]):
        for p,q in product(range(1,5),repeat=2):
            w=image(word,p,q)
            while len(w)>1 and w[0][0]==w[-1][0]:
                k,v=w.pop(0)
                add(w,k,v)
            if len(w)<=cap:out.add(canonical(w))
    return sorted(out)

def run(w):
    s=base(w)
    cap=len(s)+8
    q=deque([s]); seen={s}; shortest=s
    while q and len(seen)<1500:
        u=q.popleft()
        if len(u)<2:break
        for z in neighbours(u,cap):
            if z not in seen:
                q.append(z);seen.add(z)
                if (len(z),z)<(len(shortest),shortest):shortest=z
    print(w,len(s),len(shortest),len(seen),'limit' if q else 'done',''.join(map(str,shortest)),flush=True)

if __name__=="__main__":
    terms=set()
    for s in Path(__file__).with_name('descent.txt').read_text().splitlines():
        if s.startswith('start '):w=s.split()[1]
        if s.startswith('COMPLETE '):terms.add(w)
    for w in sorted(terms,key=lambda t:(len(t),t)):run(w)
