"""Integral expansion of bracket words and their four-fold symmetrizations."""
from collections import Counter
from itertools import product, permutations, combinations_with_replacement
from functools import lru_cache as memo
@memo(None)
def lie(s):
 if len(s)==1:return {s:1}
 t=Counter()
 for u,c in lie(s[0]).items():
  for v,d in lie(s[1]).items():
   t[u+v]+=c*d;t[v+u]-=c*d
 return {k:v for k,v in t.items() if v}
@memo(None)
def lynd(s):
 if len(s)==1:return s
 for i in range(1,len(s)):
  t=s[i:]
  if all(t<t[j:] for j in range(1,len(t))):return (lynd(s[:i]),lynd(s[i:]))
@memo(None)
def sy(s):
 t=Counter()
 for p in set(permutations(s)):
  for seq in product(*[lie(lynd(v)).items() for v in p]):
   k='';c=1
   for a,b in seq:k+=a;c*=b
   t[k]+=c
 return {k:v for k,v in t.items() if v}
def add(z,p,c,mod=True):
 for k,v in p.items():
  t=z.get(k,0)+c*v
  if mod:t%=5
  if t:z[k]=t
  elif k in z:del z[k]
def target(prefix):
 v=prefix[0]
 for x in prefix[1:]+'AAA':v=(v,x)
 # D=3[Z,[v,A]] + [[Z,A],v].
 z={}
 add(z,lie((v,'A')),3,False);add(z,{'A'+k:t for k,t in lie(v).items()},1,False)
 return z
def row(p):
 l,t,r=p
 return {l+k+r:v for k,v in sy(t).items()}
