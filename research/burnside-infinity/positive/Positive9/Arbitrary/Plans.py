from Lower import *
def candidates(nmax):
 cells=defaultdict(set)
 for n in range(1,nmax+1):
  for roots in combinations_with_replacement(product(range(5),range(1,5)),n):
   m=tuple(sum(l*c**j for c,l in roots)%5 for j in range(4))
   if m[0]not in(0,1):continue
   cells[m].add((n,tuple(sum(l for c,l in roots if c==a)%5 if any(c==a for c,l in roots)else -1 for a in range(5))))
 return cells
cells=candidates(4)
with open('plans','w')as f:
 for omit in range(5):
  lines=tuple(i for i in range(6)if i!=omit)
  vv=projections(lines); cnt=Counter()
  print(omit,[sum(next(iter(vv[t])))%5 for t in 'CDE'])
  for c,cc,ccc in product(vv['C'],vv['CC'],vv['CCC']):
   options=[cells[tuple(m)] for m in zip((0,0,0,0,1),c,cc,ccc)]
   if sum(min((i for i,p in opt),default=100)for opt in options)>11:continue
   for config in product(*map(sorted,options)):
    n=sum(i for i,p in config)
    if n<=11:
     cnt[n]+=1
     print(n,omit,*[v for i,p in config for v in p],file=f)
  print(cnt)
lines=tuple(range(6))
vv=projections(lines)
print({k:len(v)for k,v in vv.items()})
assert len(vv['C'])==5
with open('plans6','w')as f:
 cnt6=0
 for c,cc,ccc in product((y for y in vv['C']if sum(y)%5==2),vv['CC'],vv['CCC']):
  options=[cells[tuple(m)] for m in zip((0,0,0,0,0,1),c,cc,ccc)]
  if sum(min((i for i,p in opt),default=100)for opt in options)>11:continue
  options=[[p for i,p in opt if i==(1 if j==5 else 2)]for j,opt in enumerate(options)]
  for config in product(*map(sorted,options)):
   cnt6+=1
   print(11,6,*[v for p in config for v in p],file=f)
 print('six line plans',cnt6)
