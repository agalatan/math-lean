# codex-2f29, with auditlift and deeptm
from functools import lru_cache

def parse(x):return bytes(2*(int(y)-1)+(z=='b') for z,y in zip(x[::2],x[1::2]))
def show(x):return ''.join('ab'[v%2]+str(v//2+1) for v in x)
def norm(w):
 s=[]
 for c in w:
  if s and (s[-1]^c)&1==0:
   d=(s.pop()//2+c//2+2)%5
   if d==0:continue
   c=2*(d-1)+(c&1)
  s.append(c)
 return bytes(s)
def inv(w):
 return bytes(c^6 for c in w[::-1])
@lru_cache(maxsize=30000)
def changes(w):
 out=[]
 for p in (2,4,6,8,10,12,14,16,18,20,22):
  n=5*p//2-1
  if n>len(w):break
  for i in range(len(w)-n+1):
   if w[i:i+n-p]==w[i+p:i+n]:
    q=norm(w[:i]+inv((w[i:i+p]*5)[n:])+w[i+n:])
    if len(q)<=len(w):out.append(q)
 return out
def key(w):return len(w),w
def shrink(w):
 while True:
  z=min([w]+changes(w),key=key)
  if z==w:return w
  w=z
import sys
from collections import Counter
pts=[[parse(w) for w in line.split()[:2]] for line in sys.stdin]
C=Counter(min(shrink(u),shrink(v),key=key) for u,v in pts)
label = sys.argv[1]
assert label in ("X","Y")
assert (len(pts),len(C)) == ((1096,11) if label=="X" else (177,8))
print(label,len(pts),"visits",len(C),"spellings")
X=parse('a1b1a1');Y=parse('b3a2b3')
exceptions=set()
outside=0
for w,n in C.most_common():
 orig=w
 words=[]
 while w:
  z=X if not w[0]%2 else Y
  found=False
  for h in range(1,13):
   for j in [1,-1]:
    p=norm((z if j>0 else inv(z))*h)
    if w.startswith(p):
     w=w[len(p):];words.append((z,j*h));found=True;break
   if found:break
  if not found:break
 if not w:
  assert orig==norm(b''.join((z if i>0 else inv(z))*abs(i) for z,i in words))
  print(n,' '.join(('X' if z==X else 'Y')+str(i) for z,i in words))
 else:
  print(n,'exception',show(orig))
  exceptions.add(orig)
  outside+=n
assert outside==(2 if label=="X" else 0)
assert len(exceptions)==(1 if label=="X" else 0)
