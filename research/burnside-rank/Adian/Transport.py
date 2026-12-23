from itertools import product,combinations
from collections import Counter
import sys
file=open(sys.argv[1])
assert next(file).strip()=="rank 700"
D=13
def val(s):return tuple(map(int,s))
def add(x,y,t=1):return tuple((a+t*b)%5 for a,b in zip(x,y))
z=(0,)*D
def mult(c,x):return tuple(c*a%5 for a in x)
def dot(a,M):return tuple(sum(u*v for u,v in zip(a,b))%5 for b in zip(*M))
def red(x,R):
 for row in R:
  i=next(i for i,v in enumerate(row)if v)
  if x[i]:x=add(x,row,-x[i])
 return x
mats=[[val(t) for t in next(file).split()] for _ in range(D)]
L=list(map(val,next(file).split()))
def rref(m,columns=D):
 m=list(m)
 j=0
 for i in range(columns):
  t=next((k for k in range(j,len(m))if m[k][i]),None)
  if t is None:continue
  m[t],m[j]=m[j],m[t]
  m[j]=mult([0,1,3,2,4][m[j][i]],m[j])
  for k in range(len(m)):
   if k!=j and m[k][i]:m[k]=add(m[k],m[j],-m[k][i])
  j+=1
 return m[:j]
lin=[[x[D:]for x in rref([m[0]+m[i] for m in mats])] for i in (1,2)]
R=rref(m[0] for m in mats)
assert len(R)==D
assert not any(any(dot(dot(dot(x,A),B),C))for x in R for A in lin for B in lin for C in lin)
def T(x):return add(dot(dot(x,lin[0]),lin[1]),dot(dot(x,lin[1]),lin[0]),-1)
def transport(x,j,t):
 for _ in range(t):x=add(x,dot(x,lin[int(j!=5)]))
 return x
C=[r[-D:] for r in rref([dot(x,lin[0])+dot(x,lin[1])+x for x in R],3*D) if not any(r[:-D])]
assert len(C)==7 and len(rref(map(T,R)))==4
A=[list(map(val,next(file).split()))for _ in range(6)]
B=[[rref([transport(x,j,t)for x in A[j]])for t in range(5)] for j in range(6)]
P=[rref(map(T,U))for U in A]
def digits(x):return ''.join(map(str,x))
def inside(x,S):return not any(red(x,S))
def span(S):return {dot(v,S) for v in product(range(5),repeat=len(S))}
Delta=rref(dot(x,Y) for x in R for Y in lin)
def project(x):return red(x,Delta)
assert len(Delta)==6 and len(rref(map(T,L)))==4
assert len(rref([dot(x,Y) for x in L for Y in lin]+[dot(dot(x,Y),Z) for x in L for Y in lin for Z in lin]))==6
print('target, reduced log, coinvariant representative, commutator signature')
for name,x in zip('UVWZ',L):print(name,digits(x),digits(project(x)),digits(T(x)))
print('module 13, differences 6, invariants 7, target span 4, target normal closure 10')
directions=[rref(map(project,U))for U in A]
for j in range(6):
 assert len(P[j])==2
 assert len(directions[j])==(2 if j in (0,5) else 4)
 for U in B[j]:assert len(rref(U+C))==9 and rref(map(T,U))==P[j]
 print('direction',j,'signature basis',*(digits(x[-4:])for x in P[j]))
keys=[k for k in product(range(5),repeat=4) if any(k)]
proj=[k for k in keys if next(x for x in k if x)==1]
target={k:dot(k,L) for k in keys}
net={k:project(x) for k,x in target.items()}
assert len(set(net.values())-{z})==624
singles={}
lifts={}
for j in range(6):
 for k in proj:
  if inside(net[k],directions[j]):
   assert k not in singles
   singles[k]=j
  if inside(T(target[k]),P[j]):
   for t in range(5):
    if inside(target[k],rref(B[j][t]+C)):
     assert k not in lifts
     lifts[k]=(j,t)
assert not set(singles).intersection(lifts)
assert all(k[3] for k in set(singles).union(lifts))
axes=rref(directions[0]+directions[5])
assert [k for k in proj if inside(net[k],axes)]==[val('1134')]
print('one contributing direction',*(digits(k)+'/'+str(j) for k,j in singles.items()))
print('one lifted exceptional direction on literal target',*(digits(k)+'/'+digits(t) for k,t in lifts.items()))
print('pair, rank, allowed projective net counts, allowed single words, literal exceptional lifts U V W Z')
for i,j in combinations(range(6),2):
 assert len(rref(P[i]+P[j]))==4
 Y=rref(directions[i]+directions[j])
 good=sum(inside(net[k],Y) for k in proj)
 names=''.join(c for c,x in zip('UVWZ',L)if inside(project(x),Y))or '-'
 pairs=[[]for _ in L]
 for m,n in product(range(5),repeat=2):
  Z=rref(B[i][m]+B[j][n]+C)
  for t,w in enumerate(L):
   if inside(w,Z):pairs[t].append(str(m)+str(n))
 print(i,j,len(Y),good,names,*(','.join(s)or '-' for s in pairs))

# Signed, freely cyclically reduced representatives, up to rotation and inversion.
cost={}
union=set().union(*(span(U) for U in directions))
for line in file:
 word,s=line.split()
 v=project(val(s))
 assert v in union
 if any(v):
  for k in (1,4):cost.setdefault(mult(k,v),len(word))
def distances(S):
 # Four bits per entry. A digit sum s in [0,8] needs correction iff s+3 has bit 3 set.
 def pack(x):return int(digits(x),16)
 mask=int('8'*D,16)
 pad=int('3'*D,16)
 steps=list(map(pack,S))
 dist={0:0}
 queue=[0]
 for x in queue:
  u=dist[x]+1
  for y in steps:
   v=x+y
   v-=(((v+pad)&mask)>>3)*5
   if v not in dist:dist[v]=u; queue.append(v)
 assert len(dist)==5**len(rref(S))
 return {k:dist.get(pack(y),-1) for k,y in net.items()}
def hist(m):return ' '.join(str(d)+'/'+str(n) for d,n in sorted(Counter(m.values()).items()))
units=[val(s)for s in ('1000','0100','0010','0001')]
for n in (6,7,8):
 S=[x for x,v in cost.items()if v<=n]
 Q=distances(S)
 if n==6:assert all((Q[k]<0)==bool((k[1]+k[3])%5)for k in keys)
 print('cutoff',n,'steps',len(S),'rank',len(rref(S)),'nonexceptional',sum(not any(T(x)) for x in S))
 print('distance/count',hist(Q))
 print('U V W Z',*(Q[k]for k in units),'maximum',max(Q.values()))
 if n<=7:print('maximizers',*(digits(k) for k in keys if Q[k]==max(Q.values())))

# All lengths allowed. Single contributing root is impossible for a literal target.
def price(y):return cost.get(y,10) if y in union and any(y) else 99
triples={}
for n in (6,7):
 S=[x for x,v in cost.items() if v<=n]
 S6=[x for x,v in cost.items() if v==6]
 for x,y in product(S6,S6):
  pair=add(x,y)
  for w in S:triples.setdefault(add(pair,w),12+n)
literal={k:min([triples.get(y,20)]+[v+price(add(y,x,-1))for x,v in cost.items()])for k,y in net.items()}
general={k:min(literal[k],price(y)) for k,y in net.items()}
print('total lengths lower bound/count, arbitrary conjugates',hist(general))
print('total lengths lower bound/count, literal products',hist(literal))
print('U V W Z',*(general[k]for k in units))
print('single matches up to length 9',*(digits(k) for k,y in net.items() if y in cost))
print('maximal length bound',max(general.values()),'on',*(digits(k) for k,v in general.items() if v==max(general.values())))
