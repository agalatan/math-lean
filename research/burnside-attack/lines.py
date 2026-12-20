"""Exact commutation among short pentagon words whose classes lie on the five exceptional lines.

Pentagon words: products of syllables u_i^e (u_i = a^-i s a^i).  For every word of at most MAXSYL syllables whose
class xi in F_5^5 lies on an exceptional plane (chi != 0) and whose fifth power is 1 in Gamma_R, record the element.
Then list the pairs with different normalized classes that commute in Gamma_R.
"""
import os, tempfile
WORK = os.environ.get('BURNSIDE_ATTACK_BUILD', tempfile.gettempdir())   # where the pickles of this folder's scripts go
import sys, itertools, pickle
from collections import defaultdict
from twisted import *
MAXSYL=int(sys.argv[1]) if len(sys.argv)>1 else 4
ts=[gw('A'*i+'s'+'a'*i) for i in range(5)]
tp=[[gpow(ts[i],e) for e in range(5)] for i in range(5)]
ROWS=["40214 41303 42442 43031 44120","04412 14303 24244 34130 44021","03413 14402 20441 31430 42424","03143 12044 21440 30341 44242","02144 13034 24424 30314 41204"]
line_of={}
for r,row in enumerate(ROWS):
    for p in row.split():
        v=tuple(int(c) for c in p)
        for k in range(1,5): line_of[tuple((k*x)%5 for x in v)]=(r,p)
found=defaultdict(dict)   # line -> element -> (word, normalized point)
def walk(word,elem,xi,last):
    if word and xi in line_of:
        if gpow(elem,5)==GONE:
            r,p=line_of[xi]
            if elem not in found[r] : found[r][elem]=(tuple(word),p)
    if len(word)==MAXSYL: return
    for i in range(5):
        if i==last: continue
        for e in range(1,5):
            x2=list(xi); x2[i]=(x2[i]+e)%5
            walk(word+[(i,e)],gmul(elem,tp[i][e]),tuple(x2),i)
walk([],GONE,(0,0,0,0,0),-1)
def show(w): return ' '.join('u%d^%d'%(i,e) if e!=1 else 'u%d'%i for i,e in w)
for r in sorted(found):
    els=list(found[r].items())
    print('line',r,'elements',len(els),'by point',{p:sum(1 for _,(w,q) in els if q==p) for p in ROWS[r].split()})
    if r!=0: continue
    rich=[(x,v) for x,v in els if min(depth(p) for p in centralizer(x))==1]
    print('  elements whose centralizer in R has an element outside gamma_2:',len(rich),'by point',{p:sum(1 for _,(w,q) in rich if q==p) for p in ROWS[r].split()})
    els=rich
    n=0
    for i,(x,(wx,px)) in enumerate(els):
        for y,(wy,py) in els[:i]:
            if px!=py and gmul(x,y)==gmul(y,x):
                n+=1
                if n<=40: print('  commute:',px,show(wx),' | ',py,show(wy))
    print('  commuting pairs with different points on line 0:',n)
pickle.dump(dict(found[0]),open(WORK+'/line0_%d.pkl'%MAXSYL,'wb'))
