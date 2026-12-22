from twisted import *
import itertools
def t(i):
    i%=5
    return gw('A'*i+'s'+'a'*i)
ts=[t(i) for i in range(5)]
for i in range(5):
    assert gpow(ts[i],5)==GONE
    assert gmul(ts[i],ts[(i+1)%5])==gmul(ts[(i+1)%5],ts[i])
    c,k=ts[i]; print('t%d'%i,k,[c[j-1] for j in (2,3,4,6)],' deeper',[ (j+1,c[j]) for j in range(N) if c[j] and j+1 not in (2,3,4,6)])
def gcomm(x,y): return gmul(gmul(ginv(x),ginv(y)),gmul(x,y))
for i in range(5):
    for j in range(i+1,5):
        c,k=gcomm(ts[i],ts[j]); assert k==0
        print('[t%d,t%d]'%(i,j),[ (q+1,c[q]) for q in range(N) if c[q]][:8])
