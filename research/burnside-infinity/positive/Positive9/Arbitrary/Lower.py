"""Magnus coefficients over F5 through eight, using exponential coordinates."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product, permutations, combinations, combinations_with_replacement
from math import factorial
from fractions import Fraction

assert __debug__
U='bbbaabbbababbbaabbbababbaaabbababb'
V='ababbaaabbababbbaabbbababbbaa'
T=U+V[::-1].upper()+'BBBBB'

def mul(a,b,cap=9):
    s=Counter()
    for i,x in a.items():
        for j,y in b.items():
            if len(i)+len(j)<=cap: s[i+j]+=x*y
    return s

def bracket(a,b):
    s=mul(a,b)
    s.subtract(mul(b,a))
    return {i:x for i,x in s.items() if x}

def reduced(v):
    return {i:x%5 for i,x in v.items() if x%5}

def series(word):
    # Substitution P(T) = 1+T+T^2/2!+...+T^4/4!, including genuine inverses.
    r={'':1}
    p=[pow(factorial(i),-1,5) for i in range(5)]
    q=[1]
    for i in range(1,10):
        q.append(-sum(p[j]*q[i-j] for j in range(1,min(4,i)+1))%5)
    for ch in word:
        f={ch.lower()*i:v for i,v in enumerate(q if ch.isupper() else p)}
        r=reduced(mul(r,f))
    return r
target=series(T)
def part(n):
    return {s:x for s,x in target.items() if len(s)==n}

def integral():
    # Coefficients of T minus 1 through degree three, divided by 5.
    r={'':1}
    for ch in T:
        f={ch.lower()*i:Fraction((-1 if ch.isupper() else 1)**i,factorial(i)) for i in range(4)}
        r=mul(r,f,3)
    del r['']
    z={s:(x.numerator//5*pow(x.denominator,-1,5))%5 for s,x in r.items()}
    assert all(x.numerator%5==0 for x in r.values())
    assert z['ab']==2

A,B={'a':1},{'b':1}
C=bracket(A,B)
D,E=bracket(A,C),bracket(B,C)
K=dict(C=C,D=D,E=E,F=bracket(A,D),H=bracket(A,E),J=bracket(B,E))
# In degree five we allow completely arbitrary coefficients.
deg5=[chr(128+i) for i in range(32)]
for name,mon in zip(deg5,product('ab',repeat=5)): K[name]={''.join(mon):1}

@lru_cache(None)
def column(k,tag):
    L=B if k==5 else {'a':1,'b':k}
    s=Counter()
    for placement in set(permutations(list(tag)+['']*(5-len(tag)))):
        r={'':1}
        for slot in placement: r=mul(r,K[slot] if slot else L)
        s.update(r)
    return reduced(s)

def eliminate(v,space):
    v=v.copy()
    while v:
        i=min(v)
        if i not in space: break
        c=v[i]
        for j,x in space[i].items():
            y=(v.get(j,0)-c*x)%5
            if y: v[j]=y
            else: v.pop(j,None)
    return v

def insert(v,space):
    v=eliminate(v,space)
    if v:
        i=min(v)
        z=pow(v[i],-1,5)
        space[i]={j:x*z%5 for j,x in v.items()}

tags={5:[''],6:['C'],7:['D','E','CC'],8:['F','H','J','CD','CE','CCC']}
def solve(lines,n):
    # Attach a distinct trailing coordinate z... to each input column.
    # A row reducing to just trailing coordinates is one nullspace vector.
    matrix={}
    kernel=[]
    for i in lines:
        for t in tags[n]:
            v=eliminate({**column(i,t),'z'+str(i)+t:1},matrix)
            if min(v).startswith('z'): kernel.append(v)
            else: insert(v,matrix)
    v=eliminate(part(n),matrix)
    if any(not i.startswith('z') for i in v): return None
    return {i:-c%5 for i,c in v.items()},kernel

def projections(lines):
    out={}
    for n in range(6,9):
        x,ker=solve(lines,n)
        for t in tags[n]:
            def read(v):return tuple(v.get('z'+str(i)+t,0) for i in lines)
            domain={read(x)}
            for q in ker:
                b=read(q)
                if any(b):
                    domain={tuple((u+m*v)%5 for u,v in zip(a,b)) for a in domain for m in range(5)}
            out[t]=domain
    return out


integral()
assert all(not part(i) for i in range(1,6))
