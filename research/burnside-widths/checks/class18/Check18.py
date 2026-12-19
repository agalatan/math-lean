# Check18.py
"""Run python Check18.py 18 after building ./tiled and ./Upper18."""
import json,re,sys,subprocess
from concurrent.futures import ProcessPoolExecutor
from rapid import halves,aggregate
from functools import lru_cache
import numpy as np
base="X Y Xy XY XXy XXY Xyy XYY XXyy XXYY XYxy XYxY XYXy XXyxy XXyxY XXyXy XXyXY XXYxy XXYXY XYxyy XYxYY XYXyy XYYxy XXyxyy XXyxYY XXyXyy XXyXYY XXyyxY XXyyXY XXYxxy XXYxYY".split()
counts=[1,3,2,-2,2,3,1,1,2,-1,-2,1,-2,-2,1,-2,0,0,-2,0,0,0,0,0,0,0,0,0,0,-2,0]
target="YxyXYXyxYxyxYXyXYxyxYXyxYxyXYXyyxYYxyxYXyXYxyXYXyxYxyXYXyXYxyxYXyXXyxxYxyxxYxxyxYxyxYXXyxYxxyxYXXyxY"
def inv(s):return s[::-1].swapcase()
def unit(d):return [np.array([1],dtype=object)]+[np.zeros(1<<j,dtype=object) for j in range(1,d+1)]
def multiply(a,b):
 d=len(a)-1
 c=unit(d)
 for i in range(1,d+1):
  c[i]=a[i]+b[i]
  for j in range(1,i):
   if np.any(a[j]) and np.any(b[i-j]):c[i]+=np.outer(a[j],b[i-j]).ravel()
 return c
def inverse(a):
 d=len(a)-1
 v=unit(d)
 for i in range(1,d+1):
  v[i]=-a[i]
  for j in range(1,i):
   if np.any(a[j]) and np.any(v[i-j]):v[i]-=np.outer(a[j],v[i-j]).ravel()
 return v
def power(a,k,n):
 d=len(a)-1
 v=unit(d)
 p=a
 coeff=1
 for m in range(1,d//k+1):
  coeff=coeff*(n-m+1)//m
  if not coeff:break
  if m>1:
   q=unit(d)
   for i in range(m*k,d+1):
    for j in range(k,i-(m-1)*k+1):q[i]+=np.outer(a[j],p[i-j]).ravel()
   p=q
  for i in range(k*m,d+1):v[i]+=coeff*p[i]
 return v
def direct(s,d):
 z=unit(d)
 for char in s:
  j=int(char.lower()=='y')
  if char.islower():
   for i in range(d,0,-1):z[i][j::2]+=z[i-1]
  else:
   for i in range(1,d+1):z[i][j::2]-=z[i-1]
 return z
@lru_cache(120)
def bracket(key,d):
 if len(key)==1:return direct(key,d)
 p=bracket(key[:-1],d)
 # Compute s^-1 p s - p by multiplying by the last letter and
 # its inverse. Then solve p v = s^-1 p s - p by homogeneous degree.
 k=len(key)
 j=int(key[-1]=='y')
 v=unit(d)
 for i in range(k-1,d+1):
  v[i]=p[i].copy()
  if i>=k:
   v[i][j::2]+=p[i-1]
   v[i][j<<(i-1):(j+1)<<(i-1)]-=v[i-1]
 for i in range(k-1,d+1):v[i]-=p[i]
 for i in range(2*k-1,d+1):
  for h in range(k-1,i-k+1):v[i]-=np.outer(p[h],v[i-h]).ravel()
 return v
def head(w,l,D):
 d=D-1
 i=0
 while i<len(l) and len(l[i][0])*2>d:i+=1
 p=aggregate(l[:i],D)
 print('checked',i,'high conjugator terms',flush=True)
 for key,n in l[i:]:p=multiply(p,power(bracket(key,d),len(key),int(n)))
 p.append(np.zeros(1<<D,dtype=object))
 return multiply(multiply(p,direct(w*5,D)),inverse(p))
def check(D,prepared=None):
 assert 13<=D<=18 and len(target)==100
 name='thin%d.json'%D
 factors=json.load(open(name))
 vector=[0]*len(base)
 suffix=[]
 for i,(w,l) in enumerate(factors):
  if w in base:vector[base.index(w)]+=1
  else:vector[base.index(inv(w))]-=1
  for key,n in l:
   assert re.fullmatch('[xy]+',key) and re.fullmatch('-?[0-9]+',n)
  if i>=2:
   assert all(len(key)==1 and n in ['1','-1']for key,n in l)
   h=''.join(key if n=='1' else inv(key)for key,n in l)
   suffix.append(h+w*5+inv(h))
 assert vector==counts
 full=''.join(suffix)
 if prepared is None:parts=halves(full,D)
 else:
  word,parts=prepared
  assert full==word
 tail=multiply(*parts)
 with ProcessPoolExecutor(2) as pool:
  jobs=[pool.submit(head,w,l,D)for w,l in factors[:2]]
  a,b=[j.result()for j in jobs]
 z=multiply(multiply(a,b),tail)
 t=direct(target,D)
 for i in range(D+1):
  assert np.array_equal(z[i],t[i]),i
  print('degree',i,'matches',1<<i,'coefficients')
 print('Verified',name,'with',len(factors),'fifth powers and',(2<<D)-1,'integral Magnus coefficients.')
 bracket.cache_clear()
if __name__=='__main__':
 if not __debug__:raise RuntimeError('Assertions must be enabled')
 for D in map(int,sys.argv[1:]):check(D)
