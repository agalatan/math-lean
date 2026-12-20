from Lower import *
def pair(i,p,D,CD):
 (a,l),(b,m)=p
 return ((CD-b*D)*pow(l*(a-b),-1,5)%5,(CD-a*D)*pow(m*(b-a),-1,5)%5)
keys=set()
cases=[]
hits=[int(s.split()[0]) for s in open('screen.log')if 'pass' in s]
assert len(hits)==5
for j in hits:
 _,omit,*digits=map(int,open('plans').readlines()[j-1].split())
 lines=tuple(i for i in range(6)if i!=omit)
 vv=projections(lines)
 assert len([x for x in digits if x>=0])==11 and all(x!=0 for x in digits)
 for D,E,CD,CE in product(vv['D'],vv['E'],vv['CD'],vv['CE']):
  plan=[]
  for t,i in enumerate(lines):
   p=[(a,l)for a,l in enumerate(digits[5*t:5*t+5])if l>=0]
   x,y=(1,i)if i!=5 else (0,1)
   if len(p)==2:
    ds=pair(i,p,D[t],CD[t])
    es=pair(i,p,E[t],CE[t])
   else:
    assert len(p)==3
    ds=es=[None]*3
   for (c,l),d,e in zip(p,ds,es):
    alpha=(c-3*x*y)%5
    beta=(3*x*y+3*alpha*(x-1)-d)%5 if d is not None else -1
    gamma=(-3*x*y*y+3*alpha*(y-1)-e)%5 if e is not None else -1
    k=(i,alpha,beta,gamma)
    keys.add(k);plan.append((k,l))
  cases.append(plan)
keys=sorted(keys)
print('Pair prefixes',len(keys),'refined cases',len(cases))
assert len(cases)==125 and len(keys)==435
with open('keys','w')as f:
 for k in keys:print(*k,file=f)
with open('cases','w')as f:
 for plan in cases:print(*(j for k,l in plan for j in (keys.index(k),l)),file=f)
