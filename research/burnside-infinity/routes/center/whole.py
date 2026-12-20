"""Codimensions by total length and number of Bs. Zero means full rank."""
from repair import *
from math import comb
from time import time
def gen(N,bs,md):
 for t in combinations_with_replacement(['A','B','AB','AAB','ABB'][:md],4):
  v=''.join(t)
  r=N-len(v)
  if r<0:continue
  b=bs-v.count('B')
  if b<0 or b>r:continue
  h=sy(t)
  for w in product('AB',repeat=r):
   if w.count('B')!=b:continue
   w=''.join(w)
   for i in range(r+1):
    l=w[:i];q=w[i:]
    yield (l,t,q),{l+k+q:v%5 for k,v in h.items() if v%5}
def rank(N,b,md=3):
 piv={}
 for pp,z in gen(N,b,md):
  while z:
   k=min(z)
   if k not in piv:
    c=pow(z[k],-1,5)
    piv[k]={u:(j*c)%5 for u,j in z.items()};break
   add(z,piv[k],-z[k])
  if len(piv)==comb(N,b):return 0
 return comb(N,b)-len(piv)
if __name__=='__main__':
 for n in (12,13):
  dims=[rank(n,b) for b in range(n//2+1)]
  print(n,dims,flush=True)
  if n==13:assert dims==[0]*7
