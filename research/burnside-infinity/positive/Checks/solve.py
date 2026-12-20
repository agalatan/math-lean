from rules import *
import heapq,sys,json
def bfs(s, lim=200):
 q=[(len(s),s,[])]
 seen={s}
 for it in range(lim):
  if not q:break
  _,u,p=heapq.heappop(q)
  for v,m in neighbors(u,len(s)+4):
   if not v:return p+[m]
   if len(v)>len(s)+4:continue
   v=canon(v)
   if v not in seen:
    seen.add(v);heapq.heappush(q,(len(v),v,p+[m]))
 return None
def syll(t):
 a=t.translate(str.maketrans('abAB','xyXY'))
 assert len(a)>1 and a[0].lower()!=a[-1].lower()
 return canon(powerlist(a))
if __name__=='__main__':
 seen={}
 for l in open('hard.txt'):
  w,v,s,t=l.split()
  u=syll(t)
  if u in seen:continue
  p=bfs(u,120)
  print(len(w),u,len(p) if p else 'UNRESOLVED',tests.get(u),flush=True)
  seen[u]=p
 json.dump(seen,open('traces.json','w'))
