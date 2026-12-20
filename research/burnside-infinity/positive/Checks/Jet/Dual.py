# codex-2f29. An independent truncated Magnus certificate and linear realization.
from itertools import product
from pathlib import Path
from collections import Counter
if not __debug__: raise RuntimeError("Enable assertions")
U = 'bbbaabbbababbbaabbbababbaaabbababb'
V = 'ababbaaabbababbbaabbbababbbaa'
f={bin(int(i))[3:].translate(str.maketrans('01','ab')):int(c)
   for i,c in (l.split() for l in Path('witness.txt').read_text().splitlines())}
def count(t,w):
    v=[1]+[0]*len(t)
    for c in w:
        for i in range(len(t)-1,-1,-1):
            if t[i]==c: v[i+1]+=v[i]
    return v[-1]
def val(w):
    return sum(c*count(t,w) for t,c in f.items())%5
def roots(k):
    for i in range(1,k+1):
        for t in product('ab',repeat=i):
            yield ''.join(t)
def signature(w):
    # Coefficient in f of P ((1+x(w))^5-1) Q for every pair P,Q.
    p={'':1}
    for a in w*5:
        q=p.copy()
        for b,c in p.items():
            if len(b)<10 and (b+a) in subs:q[b+a]=(q.get(b+a,0)+c)%5
        p=q
    z=Counter()
    for t,c in f.items():
        for i in range(len(t)):
            for j in range(i+1,len(t)+1):
                z[t[:i],t[j:]]+=c*p.get(t[i:j],0)
    return {k:x%5 for k,x in z.items() if x%5}
subs={t[i:j] for t in f for i in range(len(t)) for j in range(i+1,len(t)+1)}
print('functional',len(f),val(U),val(V),flush=True)
assert val(U)!=val(V)
for w in roots(8):assert not signature(w),w
print('510 positive roots passed')
for w in roots(9):
    bad=signature(w)
    if bad:
        print('first failure',w,bad)
        break
def shift(v,c):
    return {t[1:]:x for t,x in v.items() if t.startswith(c)}
def sub(v,p,q):
    for i,x in q.items():v[i]=(v.get(i,0)-p*x)%5
    return {i:x for i,x in v.items() if x}
rows={}
def express(v):
    r=[]
    for i,x in list(rows.items()):
        c=v.get(i,0)
        if c:v=sub(v,c,x)
        r.append(c)
    if v:
        t=max(v,key=lambda s:(len(s),s))
        c=v[t]
        rows[t]={s:x*pow(c,-1,5)%5 for s,x in v.items()}
        r.append(c)
    return r
start=express(f)
A=[];B=[]
for i in range(200):
    if i==len(rows):break
    v=list(rows.values())[i]
    A.append(express(shift(v,'a')))
    B.append(express(shift(v,'b')))
n=len(rows)
def norm(r):return r+[0]*(n-len(r))
A=list(map(norm,A))
B=list(map(norm,B))
ini=norm(start)
out=[x.get('',0) for x in rows.values()]
print('rank',n,'initial',ini,'out',out)
def run(vec,w):
    for c in w:
        M=A if c=='a' else B
        vec=[(v+sum(x*y for x,y in zip(vec,col)))%5 for v,col in zip(vec,zip(*M))]
    return vec
for w in (U,V):
    v=run(ini,w)
    assert sum(x*y for x,y in zip(v,out))%5==val(w)
    print(w,v)
if __name__=='__main__':
    for c,M in zip('ab',[A,B]):
        for i,row in enumerate(M):print(c,i,[(j,k) for j,k in enumerate(row) if k])

# All exceptional positive roots of length 9, modulo cyclic shift.
if __name__=='__main__':
    failed={}
    for w in roots(9):
        if len(w)!=9: continue
        z=signature(w)
        if not z:continue
        assert set(z)=={('','')}
        u=min(w[i:]+w[:i] for i in range(len(w)))
        c=z['','']
        assert failed.setdefault(u,c)==c
    print('exceptions mod rotations',len(failed),failed)
    assert len(failed)==12
