"""Regenerate the modular linear combination in rows.txt using python3 fast.py 0 8."""
from repair import *
from math import comb
from itertools import combinations as choose
from collections import Counter
import sys
def mk(n,b):
 for ix in choose(range(n),b):
  u=['A']*n
  for i in ix:u[i]='B'
  yield ''.join(u)
def nextt(n,a,b,types,i=0,t=()):
 if n==0:
  if a==0 and b==0:yield t
  return
 for j in range(i,len(types)):
  p=types[j]
  if n*len(p)>a+b:break
  k=p.count('A');z=len(p)-k
  if k<=a and z<=b:yield from nextt(n-1,a-k,b-z,types,j,t+(p,))
def rows(n,bb,types,pmax=0):
 for q in range(4,n+1):
  for b in range(max(0,bb-n+q),min(bb,q)+1):
   for t in nextt(4,q-b,b,types):
    g=sy(t)
    for i in range(0,min(pmax,n-q)+1):
     for u in mk(n-q,bb-b):
      yield (u[:len(u)-i],t,u[len(u)-i:])
def solve(target,maxdeg=4,maxr=0):
 s=next(iter(target))
 n=len(s);bb=s.count('B')
 piv={};log=[]
 def step(z):
  path={}
  while z:
   k=min(z)
   if k not in piv:
    return k,path
   p,ix=piv[k];c=-z[k]%5;path[ix]=c
   add(z,p,c)
  return None,path
 def chk():
  z={};add(z,target,1)
  g,path=step(z)
  if g:return
  out={}
  for i in reversed(range(len(log))):
   if i not in path:continue
   p,c,f=log[i]
   a=path[i]*c%5
   add(out,{p:1},-a)
   add(path,f,a)
  return out
 types=[]
 for d in range(1,maxdeg+1):
  for u in product('AB',repeat=d):
   s=''.join(u)
   if all(s<s[j:] for j in range(1,d)):types.append(s)
  P=0
  for p in rows(n,bb,types,maxr):
   if len(p[1][-1])!=d:continue
   P+=1
   z={};add(z,row(p),1)
   g,f=step(z)
   if g:
    c=pow(z[g],-1,5)
    piv[g]=({v:y*c%5 for v,y in z.items()},len(log));log.append((p,c,f))
    if len(log)%20==0:
     out=chk()
     if out:return out
  out=chk()
  print('d',d,'rows',P,'rank',len(piv),'of',comb(n,bb),flush=True)
  if out:return out
def read_solution(s):
 from ast import literal_eval
 from pathlib import Path
 return s==literal_eval(Path('rows.txt').read_text())
if __name__=='__main__':
 t=target('BABBABABB')
 r=int(sys.argv[1]);s=solve(t,int(sys.argv[2]),r)
 assert s
 if s:
  for p,c in s.items():add(t,row(p),-c)
  assert not any(v%5 for v in t.values())
  print('Found linear combination with',len(s),'terms')
  assert read_solution(s)
