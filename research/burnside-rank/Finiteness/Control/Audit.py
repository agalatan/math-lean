"""Reproducible Fox control audit against repository's literal proofs."""
import itertools,re,sys,pathlib,collections
repo=pathlib.Path(sys.argv[1])
j1='aabAABaBBabAbbABababABABaBabAbABabbabABBAB'
j2='aabABABaBBabAbABababABBABaBabAABabbabAbbAB'
def inv(w): return w[::-1].swapcase()
def red(w):
 s=''
 for c in w:s=s[:-1] if s and s[-1]==inv(c) else s+c
 return s
def cyc(w):
 w=red(w)
 while w and w[0]==inv(w[-1]):w=w[1:-1]
 return w
def rot(w):return min((w[i:]+w[:i] for i in range(len(w))),default='')
def mirror(w):return w.translate(str.maketrans('bB','Bb'))
def fox(w,d):
 m=2**(d+1); z=[0,1]+[0]*(m-2)
 e=collections.Counter()
 for c in w:
  g=int(c in 'bB')
  if c.islower():e[tuple(z),g]+=1
  for i in (range(m//2-1,0,-1) if c.islower() else range(1,m//2)):
   z[2*i+g]=(z[2*i+g]+(1 if c.islower() else -1)*z[i])%5
  if c.isupper():e[tuple(z),g]-=1
 assert sum(z)==1
 return sum(map(abs,e.values()))
print('mirror(j2) cyclic inverse?',rot(mirror(j2))==rot(inv(j2)))
print('mirror(j1) cyclic inverse?',rot(mirror(j1))==rot(inv(j1)))
for w in (j1,j2,'aba'+j2+'ABA'+inv('AABAAbaaBaabb')*5,inv('aaB')+j2+'aaB'+'AABAAbbaaBaab'*5):
 print('len',len(cyc(w)),'norms', [fox(w,k) for k in range(1,5)])
for p in range(1,6):
 r=[''.join(u) for u in itertools.product('abAB',repeat=p)]
 r=[x for x in r if x==cyc(x) and not any(x[:i]*(p//i)==x for i in range(1,p))]
 print(p,len(r),len(set(min(rot(v),rot(inv(v))) for v in r)))
for src in ('J1','J1Ten'):
 s=(repo/'research/burnside-5/Burnside5/Tools'/f'{src}.lean').read_text()
 r=re.findall(r'\[([aAbB,]+)\]',s.split('def roots : List Word := [')[1].split('theorem')[0])
 roots=[a.replace(',','') for a in r]
 print(src,len(roots)); assert red(''.join(v*5 for v in roots))==j1
 for d in (3,4):
  w=j1; path=[(len(cyc(w)),fox(w,d))]
  for v in roots:
   w=red(inv(v)*5+w)
   path.append((len(cyc(w)),fox(w,d)))
  assert not w
  print(d,path)
proof=(repo/'research/burnside-5/code/shear/pentagon-peak.cpp').read_text().split('void linear_proof() {')[1].split('string power')[0]
w=j1; path=[(len(w),fox(w,4))]
for start,v in re.findall(r'\{(\d+),"([aAbB]+)"\}',proof):
 i=int(start);k=(len(v)*5-1)//2
 assert w[i:i+k]==(v*5)[:k]
 w=red(w[:i]+inv(v)*5+w[i:])
 path.append((len(w),fox(w,4)))
assert not w and len(path)==26
print('optimal peak J1',path)
lines=pathlib.Path('trial4096.txt').read_text().splitlines()
i=next(i for i,row in enumerate(lines) if row.startswith('MIRROR J1'))
j=next(i for i,row in enumerate(lines) if row.startswith('J2 length'))
k=lines.index('Second path')
def replay(lines):
 w=rot(j1)
 path=[len(w)]
 for row in lines:
  ix,v,y,n=row.split()
  t=int(ix);assert 0<=t<len(w)
  w=rot(cyc(inv(v)*5+w[t:]+w[:t]))
  assert w==y and fox(w,4)==int(n)
  path.append(len(w))
 print("mirror path",len(lines),max(path),w)
 return w
assert rot(mirror(replay(lines[i+1:k])))==replay(lines[k+1:j])
