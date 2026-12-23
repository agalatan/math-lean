"""Conjugation-orbit test for certifying directed Fox norm obstructions."""
from collections import Counter
import itertools
j1='aabAABaBBabAbbABababABABaBabAbABabbabABBAB'
j2='aabABABaBBabAbABababABBABaBabAABabbabAbbAB'
def inv(w): return w[::-1].swapcase()
def table(w,d):
 m=2**(d+1); z=[0,1]+[0]*(m-2)
 for c in w:
  g=int(c in 'bB')
  for i in (range(m//2-1,0,-1) if c.islower() else range(1,m//2)):
   z[2*i+g]=(z[2*i+g]+(1 if c.islower() else -1)*z[i])%5
 return tuple(z)
def support(w,d):
 e=Counter(); names={}
 for i,c in enumerate(w):
  h=w[:i+int(c.isupper())]
  key=table(h,d)
  names[key]=h
  e[key,c.lower()]+=1 if c.islower() else -1
 assert table(w,d)==table('',d)
 return {k:v for k,v in e.items() if v},names
def product(x,y):
 z=list(x)
 for i,a in enumerate(x):
  if not a:continue
  for k in range(1,5):
   if i<<k >= len(x): break
   for j in range(1<<k):
    idx=(i<<k)+j
    z[idx]=(z[idx]+a*y[(1<<k)+j])%5
 return tuple(z)
def inspect(w,d):
 s,names=support(w,d)
 print(len(w),d,len(s),sum(abs(v) for v in s.values()),max(map(abs,s.values())))
 counts=Counter()
 orbs={}
 for c,sgn in itertools.product('ab',(1,-1)):
  keys=[key for (key,col),v in s.items() if col==c and v*sgn>0]
  for x,y in itertools.combinations(keys,2):
   g=table(names[y]+inv(names[x]),d)
   q=x
   orb=[]
   for _ in range(5):
    orb.append(q)
    q=product(g,q)
   assert q==x and orb[1]==y
   k=sum(1 for q in orb if q in keys)
   counts[k]+=1
   if k>=3:orbs[frozenset(orb),c,sgn]=[names[q] for q in orb if q in keys]
 print('pairs by occupation',dict(counts),'dense orbits',len(orbs))
if __name__=='__main__':
 for w in (j1,j2,'aba'+j2+'ABA'+inv('AABAAbaaBaabb')*5,inv('aaB')+j2+'aaB'+'AABAAbbaaBaab'*5):
  inspect(w,4)
def best_move(w,d,words):
 s,names=support(w,d)
 target=sum(abs(v) for v in s.values())
 assert target and max(map(abs,s.values()))==1
 best={k:(10**6,None,None) for k in range(1,6)}
 for root in words:
  r,n=support(root*5,d)
  first=root[0]
  n0=table(first if first.isupper() else '',d)
  assert len(r)==len(root)*5
  for (x,c),v in s.items():
   if c!=first.lower() or (v==1)!=first.islower():continue
   g=table(names[x]+(inv(first) if first.isupper() else ''),d)
   assert product(g,n0)==x
   overlap=sum(s.get((product(g,k),l))==value for (k,l),value in r.items())
   assert overlap
   value=target+len(r)-2*overlap
   if value<best[len(root)][0]:
    h=names[x]+(inv(first) if first.isupper() else '')
    best[len(root)]=(value,root,h)
 for value,root,h in best.values():
  residual,_=support(w+h+inv(root)*5+inv(h),d)
  assert value==sum(abs(v) for v in residual.values())
 return [row[0] for row in best.values()]
def words():
 for p in range(1,6):
  for letters in itertools.product('abAB',repeat=p):
   x=''.join(letters)
   if any(x[i]==inv(x[i-1]) for i in range(len(x))): continue
   if any(x[:i]*(p//i)==x for i in range(1,p)):continue
   yield x
if __name__=='__main__':
 light=list(words())
 assert len(light)==348
 for name,w in [('J1',j1),('J2',j2),('R+','aba'+j2+'ABA'+inv('AABAAbaaBaabb')*5),('R-',inv('aaB')+j2+'aaB'+'AABAAbbaaBaab'*5)]:
  print(name,best_move(w,4,light),flush=True)
