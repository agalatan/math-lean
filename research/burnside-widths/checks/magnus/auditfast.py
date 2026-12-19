# auditfast.py
import ctypes,sys,math,itertools
import numpy as np
rng=np.random.default_rng(600185)
g=lambda *ds:rng.integers(0,5,ds,dtype=np.int32)
ptr=lambda A:ctypes.c_void_p(A.ctypes.data)
lib=ctypes.CDLL('./oracle.so')
def sp(M,y):
 A=np.ascontiguousarray(np.vstack((M,y))%5,np.int32)
 return lib.linear(*A.shape,ptr(A))
def run(path,maxrows):
 joint=ctypes.CDLL('./'+path+'/libjoint.so')
 prune=ctypes.CDLL('./'+path+'/prune2.so')
 match=ctypes.CDLL('./'+path+'/match.so')
 gaussian=ctypes.CDLL('./'+path+'/gauss.so')
 def cy(v):return np.array(v%5,dtype=np.uint8,order='C')
 a=b=c=d=e=0
 for i in range(125):
  m=int(rng.integers(1,maxrows+1)); n=maxrows//2
  dim=int(rng.integers(34,150)); M=cy(g(25,15,dim))
  target=rng.choice(25,size=n,replace=False)
  budget=int(rng.integers(2*n,maxrows+1))
  Q=np.zeros(dim,int)
  for t in target:
   X,Y=g(4),g(4)
   Q+=X@M[t,1:5]+np.array([X[j]*Y[k]+X[k]*Y[j]for j in range(4) for k in range(j,4)])@M[t,5:]
  Y=cy(-Q);R=np.array([[n,*target]]+[[n,*rng.choice(25,n,replace=False)]for _ in range(3)]+[[n,*target]],np.uint8)
  out=np.zeros(len(R),np.uint8)
  joint.joint(budget,dim,ptr(M),ptr(Y),len(R),ptr(R),ptr(out))
  assert out[0] and out[-1],(i,dim,target,out)
  a+=2
  k=12 if maxrows==12 else 11
  m=int(rng.integers(1,k+1))
  d0=int(rng.integers(4,23))
  A=cy(g(25,d0,dim));h=cy(g(dim))
  Z=np.zeros((20,2*k+1),np.uint8);Z[:,0]=m
  out=np.zeros(len(Z),np.uint8)
  for j,z in enumerate(Z):
   p=rng.choice(25,m,replace=False)
   z[1:1+m]=p;z[k+1:k+1+m]=g(m)
  Z[1:3]=Z[0]
  prune.prune(dim,d0,ptr(A),ptr(h),len(Z),ptr(Z),ptr(out))
  for z,o in zip(Z,out):
   p=z[1:m+1]
   ok=sp(A[p,1:].reshape(-1,dim),h.astype(int)+z[k+1:k+1+m].astype(int)@A[p,0])
   assert ok==o,(i,m,o)
   b+=1;c+=int(ok)
  # Generate several sites per slot, plus all affordable zero sites, and compare complete output sets.
  dim=int(rng.integers(4,70))
  m=int(rng.integers(1,5))
  p=rng.choice(25,m,replace=False)
  A=cy(g(125,12,dim));h=cy(g(dim));I=np.array(p,np.uint8)
  free=int(rng.integers(0,3))
  budget=2*m+free
  inputs=[];ab=[]
  for j in range(3):
   X=np.zeros((m,5),np.uint8);S=[]
   if free==2 and j==2:free=0
   for slot in range(m):
    if (slot+j)%4!=0:
     r=rng.choice(5,2,replace=False)
     X[slot,r[0]]=1;X[slot,r[1]]=4
     S.extend([5*p[slot]+min(r),5*p[slot]+max(r)])
   inputs.append(X)
   W=np.zeros(125,dtype=int);W[np.array([5*q+t for q in p for t in range(5)])]=X.flatten()
   D=np.array([(5*q+np.arange(5)).tolist() for s,q in enumerate(p) if not X[s].any()])
   for sites in itertools.product(*D):
    T=sorted(S+list(sites));B=T.copy()
    for z in [None]+([q*5+t for q in p for t in range(5) if q*5+t not in B] if budget-(2*m)>=2 else []):
     L=T if z is None else sorted(T+[z])
     ok=sp(A[L,1:].reshape(-1,dim),h.astype(int)+W@A[:,0])
     if ok:ab.append(tuple((l,W[l])for l in L))
     e+=1
  X=np.array(inputs,np.uint8)
  out=np.zeros((10000,1+2*maxrows),np.uint8)
  t=ctypes.c_longlong(0)
  count=match.batch(budget,dim,ptr(A),ptr(h),m,ptr(I),len(X),ptr(X),ptr(out),ctypes.byref(t))
  ac=[tuple(sorted(zip(z[1:1+z[0]],z[1+maxrows:1+maxrows+z[0]])))for z in out[:count]]
  assert sorted(ab)==sorted(ac),(i,m,len(ab),count)
  d+=len(ac)
 print(path,a,b,c,d,e,flush=True)
run('strong73',10)
run('miss73',12)
