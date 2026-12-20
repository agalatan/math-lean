"""Write the distinct cyclic fifth powers (words in a, b) of the pentagon words above line 0 found by lines.py.
usage: zoo_words.py <pickle> <maxlen> ; prints  length word point syllables"""
import pickle, sys
from words5 import *
import pgroup
found=pickle.load(open(sys.argv[1],'rb')); maxlen=int(sys.argv[2])
seen={}
for el,(w,p) in found.items():
    f=spow(pent(list(w)),5); assert f[1]==0
    fw=cyc(f[0]); c=canon(fw)
    if len(fw)<=maxlen and c not in seen:
        assert pgroup.ev(fw)==pgroup.ONE
        seen[c]=(p,w)
for c,(p,w) in sorted(seen.items(),key=lambda t:(len(t[0]),t[0])):
    print(len(c),c,p,'.'.join('%d^%d'%s for s in w))
