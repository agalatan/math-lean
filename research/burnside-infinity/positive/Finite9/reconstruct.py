"""Reconstruct the norm of every minor and take their gcd modulo powers of 5."""
from math import gcd
from collections import Counter
import subprocess
from primes import prime_table

primes=list(prime_table())
assert len(set(p for p,r in primes)) == len(primes)
assert all(2**29 < p < 10**9 and r != 1 and pow(r,5,p)==1 for p,r in primes)
def reconstruct(bits,residues):
   D=0
   B=1
   assert len(residues)==bits//29+1
   for r,(p,w) in zip(residues,primes):
      D+=B*((r-D)*pow(B,-1,p)%p)
      B*=p
   assert B>(1<<bits)
   assert 0<D<=(1<<bits)
   return D

def check():
   cases={w: s for s,w in (line.split() for line in open('reps.txt'))}
   assert len(cases)==211
   G={w:0 for w in cases}
   for limit in (4,8,16,32):
      remaining=[w for w in cases if G[w]!=1]
      if not remaining: break
      lines=''.join(cases[w]+' '+w+'\n' for w in remaining)
      cmd=subprocess.run(['./minors',str(limit)],input=lines,capture_output=True,check=True,text=True)
      for line in cmd.stdout.splitlines():
         w,*data=line.split()
         i,b,n,*v=map(int,data)
         if not b: continue
         assert 1<=n<=9
         D=reconstruct(b,v)
         while D%5==0:D//=5
         G[w]=gcd(D,G[w])
      print('class ≤ 5, degree 125, passes',limit,'remaining gcd histogram',sorted(Counter(G.values()).items()))
   assert all(v==1 for v in G.values())
if __name__=='__main__':check()
