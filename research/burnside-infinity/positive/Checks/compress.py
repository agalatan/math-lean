from collections import Counter
import sys
def inv(s):return s[::-1].swapcase()
def simplify(s):
 t=[]
 for c in s:
  if t and t[-1]==c.swapcase():t.pop()
  elif t[-2:]==[c,c]:t[-2:]=[c.swapcase()]*2
  else:t.append(c)
 while len(t)>1 and t[0].lower()==t[-1].lower():
  if t[0]!=t[-1]:t=t[1:-1]
  else:
   n=1
   while n<len(t) and t[n]==t[0]:n+=1
   if n==len(t):break
   t=t[n:]+t[:n]
   return simplify(''.join(t))
 return ''.join(t)
def moves(s):
 for i in range(len(s)):
  t=s[i:]+s[:i]
  for k in range(2,len(s)*2//5+2):
   p=t[:k]*5
   l=(5*k+1)//2
   if l>len(t) or t[:l]!=p[:l]: continue
   while l<min(len(p),len(t)) and t[l]==p[l]:l+=1
   u=simplify(inv(p[l:])+t[l:])
   if len(u)<len(s):yield u
def greedy(s):
 while s:
  t=min(moves(s),key=len,default=None)
  if t==None:break
  s=t
 return s
if __name__=='__main__':
 ctr=Counter();left=[]
 for l in open('cut.txt'):
  w,v=l.split()
  if v=='epsilon':v=''
  s=simplify(w+inv(v))
  t=greedy(s)
  ctr[len(w),len(t)]+=1
  if t:left.append((w,v,s,t))
 print(ctr)
 print('remaining',len(left),left[:3])
 with open('hard.txt','w') as f:
  for w,v,s,t in left:print(w,v,s,t,file=f)
