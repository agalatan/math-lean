"""The third open four-vertex question (t,m) = (2,1): w = u4 u2^2 u0 u1^-1, a 47-letter fifth power.
Its class commutes modulo gamma_3 with the node n_3 only.  Look for a chain  w -- c' -- f'  in Gamma_R with
f' a conjugate (by a short pentagon word Q) of a node element whose class commutes with n_3:
u_3, f_1^+-, f_0^+-  (f_i^+ = u_{i-1} u_i^-1 u_{i+1}, f_i^- = u_{i+1} u_i^-1 u_{i-1}).
"""
import sys, itertools
from twisted import *
ts=[gw('A'*i+'s'+'a'*i) for i in range(5)]
def pw(word):
    r=GONE
    for i,e in word: r=gmul(r,gpow(ts[i%5],e%5))
    return r
w=pw([(4,1),(2,2),(0,1),(1,4)])
assert gpow(w,5)==GONE
C=centralizer(w); print('|C_R(w)| = 5^%d'%len(C),[depth(p) for p in C])
fplus=lambda i:[(i-1,1),(i,4),(i+1,1)]
fminus=lambda i:[(i+1,1),(i,4),(i-1,1)]
nodes={'u3':[(3,1)],'f1+':fplus(1),'f1-':fminus(1),'f0+':fplus(0),'f0-':fminus(0),'f3+':fplus(3),'f3-':fminus(3)}
MAX=int(sys.argv[1])
def words(n):
    out=[[]]; frontier=[[]]
    for _ in range(n):
        nxt=[]
        for q in frontier:
            for i in range(5):
                if q and q[-1][0]==i: continue
                for e in range(1,5): nxt.append(q+[(i,e)])
        out+=nxt; frontier=nxt
    return out
Q=words(MAX)
import collections
for name,f in nodes.items():
    fe=pw(f); best=collections.Counter(); hits=[]
    for q in Q:
        qe=pw(q); f2=gmul(gmul(qe,fe),ginv(qe))
        P=fix_in(inn_sigma(*f2),C)
        d=min([depth(p) for p in P] or [13])
        best[(len(P),d)]+=1
        if d==1: hits.append(q)
    print(name,sorted(best.items()),'hits',hits[:5],flush=True)
