"""python3 -B Prices.py < intermediate-data"""
from collections import Counter
import sys
assert __debug__
f=sys.stdin
assert next(f).strip()=="checks 7140 rank 562 of 595"
def data():
    s,v=next(f).split()
    assert len(v)==31 and set(v)<=set("01234")
    return s,list(map(int,v))
laws=[data()for _ in range(31)]
candidates=[data()for _ in range(156)]
d=31
def classify():
    base={}
    for i,(l,v) in enumerate(laws):
        z=v[:d]+[int(j==i)for j in range(d)]
        for k in range(d):
            val=z[k]%5
            if val:
                if k not in base:
                    base[k]=[x*pow(val,-1,5)%5 for x in z]
                    break
                z=[(x-y*val)%5 for x,y in zip(z,base[k])]
    assert len(base)==d
    return base
base=classify()
def solve(v):
    z=v[:d]+[0]*d
    for k in range(d):
        if z[k]: z=[(x-y*z[k])%5 for x,y in zip(z,base[k])]
    return tuple((-x)%5 for x in z[d:])
sol=[(label,solve(v))for label,v in candidates]
from itertools import combinations_with_replacement

def read(t):
 d=2 if t<8 else 4 if t<29 or t==31 else 6
 v=list(map(int,next(f).split()))
 assert len(v)==4*((1<<d)-1)
 return [None]+[v[j*((1<<d)-1):(j+1)*((1<<d)-1)]for j in range(4)]
A=[[read(t)for j in range(31)]+[None] for t in range(31)]+[[]]
choices={(r,w):[s for k in range(min(1,r),w+1) for s in combinations_with_replacement(range(1,5),k) if sum(s)%5==r] for r in range(5) for w in range(6)}
def gen(t,i,m):
 if i==31:
   if not m:yield [(31,4)]
   return
 r=t[i]
 for v in choices[r,m+bool(r)]:
   for row in gen(t,i+1,m+bool(r)-len(v)):
      yield row+[(i,u)for u in v]
def passes(row):
 for k,(i,e) in enumerate(row):
   u=pow(e,-1,5)
   t=[A[i][j][b*u%5] for m,(j,b) in enumerate(row)if k!=m]
   if any(sum(s)<10*z.bit_count()for z,s in enumerate(zip(*t),1)):return False
 return True
def check(l,t,n):
 for m in range(0,min(4,n-sum(x!=0 for x in t))+1):
   for row in gen(t,0,m):
     if passes(row):return len(row)-1
 return 1+min(n,sum(x!=0 for x in t)+4)
result=Counter()
bound=Counter()
signed=Counter()
small=[]
for l,t in sol:
    A[31]=[read(31)for j in range(31)]
    for j in range(31):A[j][31]=read(j)
    r=sum(x!=0 for x in t)
    assert r>0 and t[-2:]==(0,0)
    q=check(l,t,11) if r<=11 else r
    w=sum(min(x,5-x) for x in t)
    if q==6:small.append(l)
    else:assert q>=10
    result[r,q]+=1
    bound[q]+=1
    signed[max(w,q)]+=1
s=next(f).split()
assert s[0]=="weights" and len(s)==32 and max(map(int,s[1:]))<=8
print("private weight per target 22, maxima by law",*s[1:])
s=next(f).split()
assert s[0]=="private" and len(s)==157
p=list(map(int,s[1:]))
assert min(p)>=13
pairs=0
for row in f:
    i,j,b=map(int,row.split())
    if p[i]+p[j]>24+b:continue
    for q in range(1,5):
        assert sum((u+q*v)%5!=0 for u,v in zip(sol[i][1],sol[j][1]))>6
    pairs+=1
print("private edges per target",sorted(Counter(p).items()))
print("pairs requiring the central test for six terms",pairs)
assert len(small)==16
print("six placements"," ".join(small))
print("type support, lower bound and count",sorted(result.items()))
print("arbitrary coefficient placement lower bounds",sorted(bound.items()))
print("signed placement lower bounds",sorted(signed.items()))
