"""Check the winding numbers, integral Magnus coefficients and the two words."""
from pathlib import Path
from itertools import product
from collections import Counter
w='aabABABaBBabAbABababABBABaBabAABabbabAbbAB'
def inverse(s): return s[::-1].swapcase()
def conj(g,h):return g+h+inverse(g)
def lift(i,k):return conj('B'*i+'a'+'b'*k,'abAB')
def M(s,n):
 d={'':1}
 for c in s:
  q='X' if c.lower()=='a' else 'Y'
  for m,a in list(d.items()):
   if len(m)==n:continue
   for i in range(1,1+(n-len(m) if c.isupper() else 1)):
    t=m+q*i
    d[t]=d.get(t,0)+a*((-1)**i if c.isupper() else 1)
 return d
def grid(s):
 x=y=0;z=Counter()
 for c in s:
  dx=(c=='a')-(c=='A');dy=(c=='b')-(c=='B')
  if dy:
   for i in range(x):z[i,min(y,y+dy)]+=dy
  x+=dx;y+=dy
 assert x==y==0
 return z
def norm(row):return {k:v%5 for k,v in row.items() if v%5}

def reduce(s, mod=False):
 out=[]
 for c in s:
  if out and out[-1]==c.swapcase(): out.pop()
  elif mod and out[-2:]==[c,c]: out[-2:]=[c.swapcase()]*2
  else: out.append(c)
 return ''.join(out)

def path(p,q):return reduce(''.join(lift((p*i)%5,(q*i)%5) for i in range(5)),True)
def rotate(s,n):return s[n:]+s[:n]
if __name__=='__main__':
 assert grid(w)==Counter((i,j) for i in range(2) for j in range(-4,1))
 d=M(w,6)
 vals=[d.get(k,0) for k in "X Y XY XYX XYY XYXY XYXX XYYY".split()]
 assert vals==[0,0,10,-20,10,20,30,10]
 assert norm(d)=={'':1,'XYYYYY':2,'YYYYYX':3}
 assert path(1,3)==w
 assert rotate(path(2,2),21)=='abAABBababABBABBaBBabAbABBaabABABBabbabAbbABBaB'
 target=Path(__file__).with_name('cert1.txt').read_text().split()[0]
 assert rotate(path(3,1),44)==reduce(target.translate(str.maketrans({'a':'A','A':'a','b':'bb','B':'BB'})),True)
 print('Winding +1 on 10 cells. Integral coefficients',vals)
 print('Magnus mod 5',norm(d))
 for p in (1,2,3):print((p,4-p),path(p,4-p))

def rank(rows):
 basis={}
 for row in rows:
  d=norm(row)
  while d:
   k=min(d)
   if k not in basis:
    basis[k]={u:v*pow(d[k],-1,5)%5 for u,v in d.items()}
    break
   a=d[k]
   for u,v in basis[k].items():
    d[u]=(d.get(u,0)-a*v)%5
    if not d[u]:del d[u]
 return len(basis)

def bracket(u,v):return u+v+inverse(u)+inverse(v)
def homogeneous(w,n):return norm({u:a for u,a in M(w,n).items() if len(u)==n})
if __name__=='__main__':
 a,b='a','b'
 c=bracket(a,b)
 u,v=bracket(c,a),bracket(c,b)
 r,s,t=bracket(u,a),bracket(u,b),bracket(v,b)
 fifth=[bracket(r,a),bracket(r,b),bracket(s,b),bracket(t,b),bracket(u,c),bracket(v,c)]
 layers=[[a,b],[c],[u,v],[r,s,t],fifth]
 for n,terms in enumerate(layers,1):
  assert rank([homogeneous(g,n) for g in terms])==len(terms)
 powers=[homogeneous(g*5,5) for g in ['a','b','ab','abb','abbb','abbbb']]
 lie=[homogeneous(g,5) for g in fifth]
 assert rank(powers)==6
 assert rank(powers+lie)==8
 assert rank(powers+lie[-2:])==8
 print('Free Lie ranks 2,1,2,3,6. Fifth powers span 6 in degree 5. Joint rank 8.')
