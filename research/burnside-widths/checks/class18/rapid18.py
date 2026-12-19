# rapid.py
import subprocess
from concurrent.futures import ThreadPoolExecutor
import numpy as np
def half(t):
 w,d=t
 v=[0]+list(map(int,subprocess.check_output(['./tiled',str(d)],input=w.encode()).splitlines()))
 assert len(v)==2<<d and v[1]==1
 return [np.array(v[1<<i:2<<i],dtype=object) for i in range(d+1)]
def combine(x,y):
 d=len(x)-1
 v=[np.ones(1,dtype=object)]
 for i in range(1,d+1):
  z=x[i]+y[i]
  for j in range(1,i):
   if np.any(x[j]) and np.any(y[i-j]):z+=np.outer(x[j],y[i-j]).ravel()
  v.append(z)
 return v
def halves(s,D):
 # Six equal consecutive subwords. Return the expansions of the two halves.
 p=[i*len(s)//6 for i in range(7)]
 with ThreadPoolExecutor(3) as pool:
  q=list(pool.map(half,[(s[p[j]:p[j+1]],D)for j in range(6)]))
 return [combine(combine(*q[i:i+2]),q[i+2])for i in [0,3]]
def aggregate(g,d):
 data=''.join('%s %s\n'%(key,n) for key,n in sorted(g))
 a=[0]+list(map(int,subprocess.check_output(['./Upper18',str(d)],input=data.encode()).split()))
 assert len(a)==1<<d and not a[1]
 a[1]=1
 return [np.array(a[1<<i:2<<i],dtype=object) for i in range(d)]
def splits(delta,d):
 s=' '.join(map(str,delta))
 data=subprocess.check_output(['./lyndon',str(d)],input=s.encode()).decode()
 return [(h,int(i),int(v))for h,i,v in map(str.split,data.splitlines())]
