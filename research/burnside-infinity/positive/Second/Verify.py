# codex-2f29. Check all conjugates in the second extension, allowing arbitrary conjugators.
from collections import Counter, defaultdict
from itertools import product
from sys import argv
def read(p):return {w:tuple(map(int,v)) for w,v in map(str.split,open(p))}
C,D=read('cols'),read('level2')
names=[l.split() for l in open('split.names')]
assert set(D)==set(C)|{'U','V'}
assert len(C)==sum([2,1,2,3,6,9,18,30,56])
tab={}
for row in list(open('run0/group2.txt'))[1:]:
 i,j,n,*r=map(int,row.split())
 assert len(r)==n
 tab[i,j]=r
assert tab[35,35]==[68] and tab[36,36]==[70]
def unpack(v):
 return [(v[0]+5*v[33])%25,(v[1]+5*v[35])%25]+list(v[2:33])+[v[34]]+list(v[36:])
def scale(v,k):return tuple(t*k%5 for t in v)
def add(a,b,k=1):return tuple((x+k*y)%5 for x,y in zip(a,b))
def disp(u,i):
 out=[0]*24
 for j,m in enumerate(D[u][:33],35):
  for t in tab.get((i,j),()):out[t-68]+=m
 return scale(out,1)
def piv(A):
 B={}
 for v in A:
  for i,s in enumerate(v):
   if v[i]:
    if i in B:v=add(v,B[i],-v[i])
    else:B[i]=scale(v,pow(v[i],-1,5));break
 return B
def reduce(B,v):
 for i in sorted(B):
  if v[i]:v=add(v,B[i],-v[i])
 return v
# The two collections need not have chosen the same basis for the first layer.
target=tuple(map(int,'243204443430114400424103312314433'))
bases={}
for v,t in [(C[w],D[w][:33]) for w in C]+[(target,add(D['U'][:33],D['V'][:33],-1))]:
 assert len(v)==len(t)==33
 for i in sorted(bases):
  a,b=bases[i]
  v,t=add(v,a,-v[i]),add(t,b,-v[i])
 if any(v):
  i=next(i for i,s in enumerate(v) if s)
  k=pow(v[i],-1,5)
  bases[i]=(scale(v,k),scale(t,k))
 else:assert not any(t)
assert len(bases)==len(piv([y for x,y in bases.values()]))==33
print('First-layer bases equivalent for 127 roots AND target')
for (i,j),r in tab.items():
 if j>=35 and r:
  assert (i<=2 or (i==j and i in (35,36))) and j<68 and all(68<=k<=91 for k in r)
def primitive(w):
 for i in range(1,len(w)+1):
  if w[:i]*(len(w)//i)==w:return (w[:i],len(w)//i)
Z=defaultdict(list)
for r in C:
 for n in range(1,10//len(r)+1):
  if len(r)*n>9:continue
  for s in (-1,1):
   Z[scale(C[r],s*n)].append((r,s*n))
def atom(s):
 sign=-1 if s[0]=='-' else 1
 v,m=primitive(s.strip('-'))
 return scale(C[v],m*sign)
def canon(ln):
 t=ln.split();assert t[0]=='witness'
 A=[]
 for j,(d,s) in enumerate(zip(map(int,t[3]),map(int,t[5]))):
  for k,x in enumerate((d+s,s-d)):
   c=(3*x+2)%5-2
   A.extend([scale(atom(names[j][k]),1 if c>0 else -1)]*abs(c))
 for z in map(int,t[7:]):A.append(scale(atom(names[21+z//2][0]),1-2*(z%2)))
 assert len(A)==int(t[1])
 assert tuple(sum(c)%5 for c in zip(*A))==tuple(map(int,'243204443430114400424103312314433'))
 return tuple(sorted(A))
totals=Counter()
def check(A):
 out,ct=Counter(),0
 H=tuple(x-y for x,y in zip(unpack(D['U']),unpack(D['V'])))
 for choice in product(*[Z[t] for t in A]):
  ct+=1
  if tuple(sum(w.count(c)*k for w,k in choice)for c in 'ab')!=(0,1):continue
  R=list(H);S=[]
  for w,k in choice:
   for j,x in enumerate(unpack(D[w])):R[j]-=k*x
   for i in [1,2]:S.append(disp(w,i))
  assert R[0]%25==R[1]%25==0 and not any(x%5 for x in R[2:33])
  v=[0,R[33],0]+R[34:]
  B=piv(S);t=reduce(B,scale(v,1));surv=not any(t)
  out[(len(B),surv)]+=1
  if surv:print('survivor',choice,flush=True)
 totals['cases']+=1
 totals['choices']+=ct
 totals['balanced']+=sum(out.values())
 totals['pass']+=sum(n for (rank,surv),n in out.items() if surv)
 return ct,out
solutions=set(canon(l) for l in open(argv[1]) if l.startswith('witness'))
print(len(solutions),'distinct signed multisets')
assert Counter(map(len,solutions))=={19:1,20:13}
assert all(max(Counter(A).values())<=2 for A in solutions)
for A in sorted(solutions):
 print('central',len(A),'options and rank test',check(A),flush=True)
zero=(0,)*33
print('null types',Z[zero])
for A in sorted(solutions):
 if len(A)==19:
  print('with one zero atom',check(A+(zero,)))
  cnt=Counter(A)
  for t,n in cnt.items():
   if n==2:
    a=list(A);a.remove(t);a.remove(t);a.extend([scale(t,4)]*3)
    print('with pair reversed 2 -> 3',check(a))

print('TOTAL',dict(totals))
assert totals==dict(cases=17,choices=1828,balanced=32,**{'pass':0})
