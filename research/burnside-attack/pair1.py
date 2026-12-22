import sys
from words5 import *
import pgroup
def comm(x,y): return smul(smul(x,y),smul(sinv(x),sinv(y)))
x=pent([(0,1),(2,4),(3,4),(4,1),(2,4)]); y=pent([(0,1),(2,4),(3,4),(1,1),(3,4)])
print('x',x,'y',y)
c=comm(x,y); assert c[1]==0
w=cyc(c[0]); print('commutator',len(w),w)
assert pgroup.ev(w)==pgroup.ONE
for name,z in [('x',x),('y',y)]:
    f=spow(z,5); assert f[1]==0; fw=cyc(f[0]); print(name+'^5',len(fw),fw, pgroup.ev(fw)==pgroup.ONE)
for ties in (False,True):
    r=solve(w,ties=ties,cap=300000,maxlen=len(w)+(0 if not ties else 0))
    print('ties',ties,'->',r)
