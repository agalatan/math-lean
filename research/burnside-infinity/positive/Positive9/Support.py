"""Enumerate minimal supports, six tests and signed four-factor witnesses."""
import json,itertools,csv
from collections import Counter,defaultdict
d=json.load(open("residues.json"))
def mul(t,v):return tuple(t*a%5 for a in v)
def add(a,t,b):return tuple((x+t*y)%5 for x,y in zip(a,b))
def show(v):return ''.join(map(str,v))
def image(s):return tuple(int(s[i])for i in d["keep"])
def dot(a,b):return sum(x*y for x,y in zip(a,b))%5
def line(v):return min(mul(j,v)for j in range(1,5))
w=image(d['w'])
assert w==(3,2,4,2,0,3)
E=[(u,image(v))for u,v in d['E']]
assert len(E)==24
print('Forms in the original HWW extension coordinates')
for f in d['forms']:print(f)
J=defaultdict(list)
for i,(u,v)in enumerate(E):J[line(v)].append(i)
B=[S[0]for S in J.values()]
labels='ABCDEFGHIJ'
assert len(B)==10
with open('Classes.csv','w')as f:
 W=csv.writer(f,lineterminator='\n')
 W.writerow(['line','root','scale','residual','test1','test2'])
 for r,S in zip(labels,J.values()):
  p=E[S[0]][1]
  for i in S:
   u,v=E[i]
   f=next(n for n in range(1,5)if mul(n,p)==v)
   W.writerow([r,u,f,show(v),dot(v,(0,0,4,0,2,0)),dot(v,(0,0,4,0,3,0))])
def solve(S,x=w):
 a=[list(a)for a in zip(*(E[i][1] for i in S),x)]
 for j in range(len(S)):
  k=next((k for k in range(j,6)if a[k][j]),None)
  if k is None:return
  a[k],a[j]=a[j],a[k]
  a[j]=list(mul(pow(a[j][j],-1,5),a[j]))
  for k in range(6):
   if j!=k:a[k]=list(add(a[k],-a[k][j],a[j]))
 if any(r[-1]for r in a[len(S):]):return
 return tuple(r[-1]for r in a[:len(S)])
sup=[]
with open('Supports.csv','w')as f:
 W=csv.writer(f,lineterminator='\n')
 W.writerow(['size','lines','coefficients'])
 for n in range(1,7):
  for S in itertools.combinations(B,n):
   r=solve(S)
   if r and all(r):
    sup.append((n,S,r))
    W.writerow([n,''.join(labels[B.index(i)]for i in S),show(r)])
assert Counter(n for n,S,r in sup)=={4:3,5:16,6:57}
print('Min supports by cardinality',Counter(n for n,S,r in sup))
M=defaultdict(list)
for terms in itertools.combinations_with_replacement([(i,s)for i in range(len(E)) for s in [1,4]],2):
 s=(0,)*6
 for i,j in terms:s=add(s,j,E[i][1])
 M[s].append(terms)
out=set()
for v,c in M.items():
 for a in c:
  for b in M.get(add(w,4,v),[]):out.add(tuple(sorted(a+b)))
expect=[[(0,1),(2,4)],[(5,1),(11,4)],[(7,1),(9,4)],[(16,4),(20,1)]]
assert out=={tuple(sorted(S))for S in itertools.product(*expect)}
print('16 signed minimal four-factor patterns')
for S in expect:print(' or '.join(('+'if n==1 else '-')+E[i][0]for i,n in S))
print('All annihilating hyperplane support obstructions')
forbidden={}
for t in itertools.product(range(5),repeat=6):
 if dot(w,t)!=1:continue
 r=''.join(labels[i]for i,j in enumerate(B)if dot(E[j][1],t))
 forbidden[r]=t
with open('Forbidden.csv','w')as f:
 W=csv.writer(f,lineterminator='\n');W.writerow(['required_hit','test'])
 for r,t in sorted(forbidden.items()):
  if not any(set(x)<set(r)for x in forbidden):W.writerow([r,show(t)])
