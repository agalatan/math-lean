"""Independent width-20 cross-check. Run in Second/Audit."""
from pathlib import Path
from collections import Counter,defaultdict
from itertools import product
p=Path('..')
cls={w:tuple(map(int,t)) for w,t in map(str.split,(p/'cols').read_text().splitlines())}
img={w:tuple(map(int,t)) for w,t in map(str.split,(p/'level2').read_text().splitlines())}
assert all(len(z)==33 for z in cls.values())
assert all(len(z)==57 for z in img.values())
names=(p/'split.names').read_text().split()
def scale(t,n):return tuple(n*x%5 for x in t)
Z=defaultdict(list)
for s,c in cls.items():
 for i in range(1,1+9//len(s)):
  Z[scale(c,i)].append((s,i))
  Z[scale(c,-i)].append((s,-i))
def atom(i,c):
 s=names[i]
 if s[0]=='-':c=-c;s=s[1:]
 for (w,n) in ((w,n)for r in Z.values()for w,n in r if n>0):
  if w*n==s:return scale(cls[w],n*c)
 raise ValueError(s)
def expand(s,l):
 z=[]
 for i,c in enumerate(s):
  if c:z.extend([atom(i,1 if c>0 else -1)]*abs(c))
 for n in l:
  z.append(atom(42+n//2,1-2*(n%2)))
 assert ''.join(str(sum(v)%5)for v in zip(*z))=='243204443430114400424103312314433'
 return tuple(sorted(z))
out=set()
for line in Path('allhits').read_text().splitlines():
 if not line.startswith('x'):continue
 *v,=map(int,line.split()[1:])
 out.add(expand(v[:42],v[42:]))
ref=set()
for line in (p/'hit20').read_text().splitlines():
 if not line.startswith('wit'):continue
 *v,=line.split()
 d=v[3];s=v[5]
 z=[(3*(int(y)+sign*int(x))+2)%5-2 for x,y in zip(d,s)for sign in [1,-1]]
 ref.add(expand(z,list(map(int,v[7:]))))
assert ref==out
print('Matching multisets:',Counter(map(len,out)))
zero=(0,)*33
for z in list(out):
 if len(z)==19:
  out.add((zero,)+z)
  for t,c in Counter(z).items():
   if c!=2:continue
   w=list(z);w.remove(t);w.remove(t);w.extend([scale(t,4)]*3)
   out.add(tuple(sorted(w)))
print('All variants:',Counter(map(len,out)))
def dim(a):
 a=list(a)
 row=0
 for i in range(24):
  q=next((k for k in range(row,len(a)) if a[k][i]),None)
  if q is None:continue
  a[q],a[row]=a[row],a[q]
  h=a[row]
  for k in range(row+1,len(a)):
   a[k]=tuple((h[i]*s-a[k][i]*b)%5 for s,b in zip(a[k],h))
  row+=1
 return row
t={}
for s in (p/'run0/group2.txt').read_text().splitlines()[1:]:
 i,j,n,*ls=map(int,s.split())
 if j>=35:t[i,j]=Counter(ls)
def lift(x):
 v=img[x]
 return [v[0]+5*v[33],v[1]+5*v[35],*v[2:33],0,v[34],0,*v[36:]]
def disp(w,i,m):return tuple(sum(m*c*t.get((i,j),Counter())[k]for j,c in enumerate(img[w][:33],35))%5 for k in range(68,92))
checked=Counter()
tests=0
for z in out:
 for rr in product(*(Z[q]for q in z)):
  tests+=1
  if [sum(m*s.count(i)for s,m in rr)for i in 'ab']!=[0,1]:continue
  y=[a-b for a,b in zip(lift('U'),lift('V'))]
  rows=[]
  for s,m in rr:
   y=[a-m*b for a,b in zip(y,lift(s))]
   rows.extend([disp(s,i,m)for i in [1,2]])
  assert all(t%(25 if i<2 else 5)==0 for i,t in enumerate(y[:33]))
  residual=tuple(t%5 for t in y[33:])
  d=dim(rows)
  assert dim(rows+[residual])==d+1
  checked[d]+=1
print('Total lifts, ranks passing integral constraints and failing extension:',tests,checked)
