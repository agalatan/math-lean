"""codex-2f29. Replay with python3 NormSplit.py. All rows use coefficients modulo five.
A word denotes v times a monomial in X = r-1 and Y = s-1 on the right.
A stored pivot is a genuine vanishing row. An oversized equation is
discarded in full, and operations never assume a truncation by degree.
"""
import sys,itertools
N=6
def add(d,key,t):
 q=(d.get(key,0)+t)%5
 if q:d[key]=q
 elif key in d:del d[key]
import functools
@functools.lru_cache(maxsize=None)
def key(w):return (1+sum(a!=b for a,b in zip(w,w[1:])),len(w),w) if w else (0,0,'')
piv={}
def reduce(d):
 e={}
 while d:
  k=max(d,key=key)
  if k not in piv:
   e[k]=d.pop(k);continue
  t=d[k]
  for a,h in piv[k].items():add(d,a,-t*h)
 return e
def times(e,t,do=True):
 d={}
 for k,p in e.items():
  if not k.endswith(t*3):add(d,k+t,p)
 assert all(key(k)[0]<=N for k in d)
 return reduce(d) if do else d
def mul(e,s):
 d=e.copy()
 for t in s:
  f=times(d,t,False)
  for a,v in f.items():add(d,a,v)
 return d
def words(n):
 yield ''
 for i in range(1,n+1):
  for t in itertools.product(range(1,4),repeat=i):
   for j in ('xy','yx'):
    yield ''.join(j[l%2]*a for l,a in enumerate(t))
def put(d):
 q=[d]
 while q:
  v=reduce(q.pop())
  if not v:continue
  k=max(v,key=key)
  if not k:
   print('success',len(piv), 'norm source',a, i, j);sys.exit()
  if key(k)[0]>N:continue
  t=pow(v[k],-1,5)
  piv[k]={i:j*t%5 for i,j in v.items()}
  for letter in 'xy':
   if all(key(k+letter)[0]<=N for k in v):
    q.append(times(v,letter))
put({'x':1,'y':1,'':1})
for a in words(N-4):
  if a in piv:continue
  for i,j in itertools.product(range(1,5),repeat=2):
   g='x'*i+'y'*j; h='y'*(5-j)+'x'*(5-i)
   d={a:1}
   for w in [g,g+g,h,h+h]:
    for t,b in mul({a:1},w).items():add(d,t,b)
   put(d)
raise RuntimeError("The contradiction was not reached")
