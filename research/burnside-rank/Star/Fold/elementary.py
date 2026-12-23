"""Reproduce the two thresholds by identities of reduced syllable words in C5*C5."""
import itertools
from collections import defaultdict
def syll(code,start=0):return tuple((i%2^start,int(x)) for i,x in enumerate(code))
def mul(*args):
 r=[]
 for w in args:
  for i,t in w:
   if r and r[-1][0]==i:t=(t+r.pop()[1])%5
   if t:r.append((i,t))
 return tuple(r)
def inv(w):
 return tuple((i,5-t)for i,t in reversed(w))
def power(w,k):
 return mul(*([w if k>=0 else inv(w)]*abs(k)))
def conj(g,w):
 return mul(g,w,inv(g))
def dig(w):
 assert w and not w[0][0]
 return ''.join(str(t) for i,t in w)
def cuts(w):
 return sorted({v[j:]+v[:j]for v in [w,inv(w)]for j in range(len(v)) if not v[j][0]})
def read(s):
 return mul(*[((int(ch.lower()=='y'),1 if ch.islower() else 4),)for ch in s])
def image(w,a,b,f):
 return tuple((i^f,t*(a,b)[i]%5)for i,t in w)
def laws(src):
 rows={read(s.split()[-1])for s in src if s.startswith('basis ') and int(s.split()[1])>564}
 assert len(rows)==31 and all(len(w)%2==0 and not w[0][0]for w in rows)
 return {t for s in rows for t in cuts(s)}
def certificates(law):
 r=syll('1112');h=syll('11');s=syll('2111')
 assert r==mul(power(h,5),conj(inv(h),inv(s)))
 for a,b,f in itertools.product(range(1,5),range(1,5),range(2)):
   R,H,S=[image(w,a,b,f)for w in (r,h,s)]
   assert all(w in law for w in cuts(H))
   if not all(w in law for w in cuts(S)):continue
   for j in range(4):
     c=inv(R[:j])
     t,u=conj(c,R),conj(c,H)
     if (t[0][0] and inv(t) in law)or (not t[0][0] and t in law):continue
     k=conj(c,conj(inv(H),inv(S)))
     m=int(j>=2)
     v=conj(power(t,m),k)
     terms=[conj(power(t,i),u) for i in range(m,m+5)]
     assert power(v,5)==mul(*[power(w,-5)for w in terms],power(t,5))
     balanced=[conj(power(t,(i+2)%5-2),u)for i in range(m,m+5)]
     cutoff=max(len(t),len(v),sorted(map(len,balanced))[-2])
     key=t if not t[0][0]else inv(t)
     yield dig(key),cutoff,dig(cuts(S)[0]),j
if __name__=='__main__':
 import sys
 C=list(certificates(laws(sys.stdin)))
 assert len(C)==32 and 16==len({w for w,n,s,j in C})
 for n in (11,13):
   L=sorted({w for w,k,s,j in C if k==n})
   assert len(L)==8
   print('by',n,*L)
