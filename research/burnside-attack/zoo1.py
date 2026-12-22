"""For every short pentagon word on the exceptional line 0 with fifth power 1 in R: try to reduce the fifth power
(a word in a, b) to the empty word by strict fifth-power moves."""
import os, tempfile
WORK = os.environ.get('BURNSIDE_ATTACK_BUILD', tempfile.gettempdir())   # where the pickles of this folder's scripts go
import pickle, sys, time
from words5 import *
import pgroup
found=pickle.load(open(WORK+'/line0_%s.pkl'%sys.argv[1],'rb'))
cap=int(sys.argv[2])
seen=set(); n=0; t0=time.time(); hits=[]
lens={}
for el,(w,p) in found.items():
    x=pent(list(w)); f=spow(x,5); assert f[1]==0
    fw=cyc(f[0]); c=canon(fw)
    if c in seen: continue
    seen.add(c); n+=1
    assert pgroup.ev(fw)==pgroup.ONE
    lens[len(fw)]=lens.get(len(fw),0)+1
    r=solve(fw,ties=False,cap=cap)
    if r is not None:
        hits.append((p,w,fw,r)); print('SOLVED',p,w,len(fw),fw,r,flush=True)
print('distinct cyclic fifth powers',n,'lengths',sorted(lens.items()),'solved',len(hits),round(time.time()-t0),'s')
