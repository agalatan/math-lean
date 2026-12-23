"""Generate and check dual Fox perimeter bounds for arbitrary conjugator length."""
from collections import defaultdict
import subprocess,sys,time,math,json
import numpy as np
from scipy import sparse,optimize
j2="aabABABaBBabAbABababABBABaBabAABabbabAbbAB"
inv=lambda w:w[::-1].swapcase()
targets={"j1":"aabAABaBBabAbbABababABABaBabAbABabbabABBAB","j2":j2,"plus":inv("ABA")+j2+"ABA"+inv("AABAAbaaBaabb")*5,
         "minus":inv("aaB")+j2+"aaB"+"AABAAbbaaBaab"*5,
         "eplus":"aabAABaabABAbaBabABAbaaBAAbaaBAbABabaBAbAB",
         "eminus":"aabaBAbABabaBAbAABAAbAABAbaBabABAbaBaabaaB"}
def problem(name,deg,r,cap):
  raw=subprocess.Popen(["./matrix",str(deg),str(r),str(cap),targets[name]],stdout=subprocess.PIPE)
  first=raw.stdout.readline()
  if not first:raise RuntimeError(f"matrix exited with status {raw.wait()}")
  n=int(first)
  ids,t=zip(*(map(int,raw.stdout.readline().split()) for _ in range(n)))
  vecs={}
  for line in raw.stdout:
    c,*row=map(int,line.split()); d=defaultdict(int)
    for k in row:d[abs(k)-1]+=(1 if k>0 else -1)
    row=tuple(sorted((k,v) for k,v in d.items() if v))
    if row:vecs[row]=min(c,vecs.get(row,c))
  assert raw.wait()==0
  i,j,v=zip(*((i,j,v)for i,row in enumerate(vecs)for j,v in row))
  return ids,np.array(t),sparse.csr_matrix((v,(i,j)),shape=(len(vecs),len(t)),dtype=np.int64),np.array(list(vecs.values()))
