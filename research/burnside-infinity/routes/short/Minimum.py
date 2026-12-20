"""Verify the reduction moves and classify shorter lists in the long search outputs."""
import re
from collections import Counter, deque
from pathlib import Path
if not __debug__: raise RuntimeError("Run with assertions enabled")
def weight(s):return len(s)+sum(i in '23' for i in s)
def minweight(s):return len(s)+sum(min(k,len(s)//2-k) for k in [sum(c in '23' for c in s[i::2]) for i in (0,1)])
def norm(s):
    v=[pow(int(c),-1,5) for c in s[:2]]
    return ''.join(str(int(c)*v[i%2]%5) for i,c in enumerate(s))
def canon(s):
    if not s:return ''
    return min(norm(v[i:]+v[:i]) for v in (s,s[::-1]) for i in range(len(s)))
def powerlist(w):
    return ''.join(str(len(v) if v[0].islower() else 5-len(v)) for v in re.findall('x+|X+|y+|Y+',w))
named={'FortyTwo':'YXyXYxxyXXYxxyXYXyxYxyXYXyxxYXXyxxYXyXYxyx','SecondFortyTwo':'xYxyXYXXyXXYXXyXYxyxYXyXYxyxxYxxyxxYxyXYXy'}
tests={canon(powerlist(w)):label for label,w in named.items()}
def append(t,i,a):
    if t and t[-1][0]==i:a=(a+t.pop()[1])%5
    if a:t.append((i,a))
def cyclic(t):
    while len(t)>1 and t[0][0]==t[-1][0]:append(t,*t.pop(0))
    return ''.join(str(x[1]) for x in t)
def shear(s,first,shift,power):
    t=[]
    for i,c in enumerate(s):
        if i%2!=first:append(t,1-first,int(c));continue
        n=power*int(c)%5
        pair=[(first,1),(1-first,shift)]
        if n>2:pair=[(i,5-b) for i,b in pair[::-1]];n=5-n
        for g,b in pair*n:append(t,g,b)
    return cyclic(t)
def replace(s,i,m,k):
    a=s[i:]+s[:i]
    r=a[:m]*5
    assert a[:k]==r[:k]
    t=[]
    for j in range(len(r)-1,k-1,-1):append(t,j%2,5-int(r[j]))
    for j in range(k,len(a)):append(t,j%2,int(a[j]))
    return cyclic(t)

from itertools import product
def normalize(s,sign=True):
    pair=[1 if d in '12' else 4 for d in s[:2]] if sign else [pow(int(d),-1,5) for d in s[:2]]
    return ''.join(str(int(d)*pair[i%2]%5) for i,d in enumerate(s))
def sc(s):
    return min(normalize(v[i:]+v[:i]) for v in [s,s[::-1]] for i in range(len(s)))
def scaled(s):
    for a,b in product([1,2],repeat=2):
        v=''.join(str(int(c)*(a if i%2==0 else b)%5) for i,c in enumerate(s))
        if weight(v)==42:yield sc(v)
def grow(s):
    for i in range(len(s)):
        v=s[i:]+s[:i]
        b,a=map(int,v[2:0:-1])
        if b not in (1,4) or a not in (1,4):continue
        if list(map(int,v[:5]))!=[b*2%5,a,b,a,b*2%5]:continue
        t=''.join(str(z) for z in [b,5-a,5-b,5-a,5-b,5-a,b])+v[5:]
        assert weight(t)==42
        yield sc(t)

def signed(s):
 return ''.join(('xy'[i%2] if c in '12' else 'XY'[i%2])*min(int(c),5-int(c)) for i,c in enumerate(s))
def shorten(s):
    # All periods and overlaps measured in syllables. Signs kept throughout.
    seen={s};q=deque([(s,0)])
    while q:
        w,d=q.popleft()
        for m in (2,4,6):
            if 5*m//2>=len(w):continue
            for i in range(len(w)):
                a=w[i:]+w[:i]
                k=5*m//2
                if a[m:k]==a[:k-m]:
                    v=replace(w,i,m,k)
                    assert len(v)<len(w)
                    return 'd'+str(d)
                k-=1
                if a[m:k]==a[:k-m]:
                    v=replace(w,i,m,k)
                    if len(v)<len(w):return 'd'+str(d)
                    if v not in seen:
                        assert len(v)==len(s)
                        seen.add(v);q.append((v,d+1))
    if len(s)>=32:
        for sign in [1,4]:
            if len(shear(s,0,1,sign))<len(s):return 'shear'
    return 'unresolved'
def short42(s):
    # Seek a single move reducing below 36 syllables.
    for m in range(2,10,2):
        for i in range(len(s)):
            a=s[i:]+s[:i]
            k=min(len(a),5*m)
            while k>m and a[m:k]!=a[:k-m]: k-=1
            if len(a)+5*m-2*k-2>34:continue
            v=replace(s,i,m,k)
            if len(v)<=34:return ('power',i,m,k,v)
    for first,j,k in product([0,1],range(1,5),range(1,5)):
        v=shear(s,first,j,k)
        if len(v)<=34:return ('shear',first,j,k,v)
    raise AssertionError(s)
def check():
    reps=Path('two/representatives.txt').read_text().splitlines()
    for k in (34,36):reps+=Path('long/rep%d.txt'%k).read_text().splitlines()
    assert len(set(reps))==len(reps)==9613
    rest=set()
    for k in range(4,37,2):
        hist=Counter()
        for s in reps:
            if len(s)!=k:continue
            t=shorten(s)
            hist[t]+=1
            if t=='unresolved':
                assert len(s)==36
                rest.add(s)
        print(k,dict(hist))
    assert len(rest)==99 and min(map(minweight,rest))==42
    assert rest=={r.split()[1] for r in Path('long/log36.txt').read_text().splitlines() if r.startswith('unresolved ')}
    four={x for s in rest for x in scaled(s)}
    assert len(four)==4 and {canon(s) for s in four}>=tests.keys()
    for s in sorted(four):
        assert len(s)==36 and weight(s)==42
        assert not list(grow(s))
        print(s,signed(s),tests.get(canon(s),'additional'))
    # Reconstruct the signed prefix regression from two literal fifth powers.
    t=[]
    for c in 'xyXY'*5+'YXyx'*5:
        append(t,'xy'.index(c.lower()),1 if c.islower() else 4)
    regression=sc(cyclic(t))
    assert regression=='11311441144114411441131144114411441144'
    assert weight(regression)==40
    assert short42(regression)==('power',3,4,18,'41144114411441144114')
    # A signed-length scan uses only weight-preserving sign changes.
    for k,n in [(38,23),(40,47),(42,0)]:
        lists=Path('long/letters%d.txt'%k).read_text().splitlines()
        assert len(lists)==n
        if k==38:assert regression in lists
        for s in lists:
            assert sc(s)==s and len(s)==k and weight(s)<=42
            print(k,s,short42(s))
if __name__=='__main__':check()
