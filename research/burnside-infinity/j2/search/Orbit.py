from collections import Counter,deque
from itertools import product
from expand import red,inv,cyc
J1='aabAABaBBabAbbABababABABaBabAbABabbabABBAB'
J2='aabABABaBBabAbABababABBABaBabAABabbabAbbAB'
def shift(w,i):return w[i:]+w[:i]
def rot(w):return min(shift(w,i) for i in range(len(w))) if w else ''
def sub(w,x,y):
 d={'a':x,'b':y,'A':inv(x),'B':inv(y)}
 return ''.join(d[c] for c in w)
def norm(w):
 u=[]
 for c in w:
  if u and u[-1]==c.swapcase():u.pop()
  elif len(u)>=2 and u[-1]==u[-2]==c:u[-2:]=[c.swapcase()]*2
  else:u.append(c)
 s=''.join(u)
 while len(s)>2 and s[0].lower()==s[-1].lower():
  if s[0]!=s[-1]:s=s[1:-1]
  elif s[1]==s[0]:s=s[0].swapcase()*2+s[2:-1]
  elif s[-2]==s[-1]:s=s[0].swapcase()*2+s[1:-2]
  else:break
 return s
def trans(w):
 for x in 'abAB':
  for y in 'abAB':
   if x.lower()!=y.lower():
    for s in w,inv(w):
     yield sub(s,x,y)
def canon(w):return min(rot(z) for z in trans(w))
def lookup(w):
 for i in range(-2,3):
  v=norm(sub(w,'a'+('b' if i>0 else 'B')*abs(i),'b'))
  for j in range(len(v)):
   if v==shift(w,j):yield i,j
def more(s):
 n=len(s);z=s*2
 for p in range(1,(n+1)//2):
  for i in range(n):
   if z[i-1]==z[i+p-1] or z[i:i+p+1]!=z[i+p:i+2*p+1]:continue
   j=2*p+1
   while j<min(n,5*p) and z[i+j]==z[i+j-p]:j+=1
   yield p,j,cyc(inv((z[i:i+p]*5)[j:])+z[i+j:i+n])[0]
def explore(w,L,steps):
 todo=deque([(canon(w),[])])
 seen={canon(w):[]}
 while todo:
  w,path=todo.popleft()
  if len(path)==steps:continue
  for x,y in [('ab','b'),('aB','b'),('abb','b'),('aBB','b'),('aa','b'),('a','ba'),('a','bA'),('a','baa'),('a','bAA'),('a','bb')]:
   v=norm(sub(w,x,y))
   if len(v)>L:continue
   v=canon(v)
   if v not in seen:
    seen[v]=path+[(x,y)]
    todo.append((v,seen[v]))
 return seen
if __name__=='__main__':
 for name,w in [('J1',J1),('J2',J2)]:
  print(name,list(lookup(w)),list(more(w)))
  S=explore(w,90,8)
  print(len(S),sorted(Counter(map(len,S)).items()))
  with open(name+'orbit.txt','w') as f:
   for s in sorted(S,key=lambda s:(len(s),s)):
    print(s,file=f)
