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
def neighbors(s,cap):
    n=len(s)
    for m in range(2,min(16,n//2+2),2):
        for i in range(n):
            a=s[i:]+s[:i]
            k=min(n,5*m)
            while k>m and a[m:k]!=a[:k-m]: k-=1
            if k>=m and n+5*m-2*k-2<=cap:
                v=replace(s,i,m,k)
                if len(v)<=cap:yield v,('P',i,m,k)
    for first in (0,1):
        for shift in range(1,5):
            for power in range(1,5):
                v=shear(s,first,shift,power)
                if len(v)<=cap:yield v,('S',first,shift,power)
