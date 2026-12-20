import os, tempfile
WORK = os.environ.get('BURNSIDE_ATTACK_BUILD', tempfile.gettempdir())   # where the pickles of this folder's scripts go
import pickle, sys, random
import twisted
from twisted import *
from collections import Counter
ts=[gw('A'*i+'s'+'a'*i) for i in range(5)]
def pw(word):
    r=GONE
    for i,e in word: r=gmul(r,gpow(ts[i%5],e%5))
    return r
ex,w=pickle.load(open(WORK+'/w21_examples.pkl','rb'))
fplus=lambda i:[(i-1,1),(i,4),(i+1,1)]
fminus=lambda i:[(i+1,1),(i,4),(i-1,1)]
for key,c in ex.items():
    out=[]
    for name,f in [('u3',[(3,1)]),('f3+',fplus(3)),('f3-',fminus(3))]:
        fe=gpow(pw(f),c[1]); worst=0
        for j in range(5):
            xj=(SIGMA[j](fe[0]),fe[1])
            u=conjugator(xj,c)
            worst=max(worst,13 if u is not None else twisted.LAST_FAIL)
        out.append((name,worst))
    print(key[:2],'conjugacy to node elements fails first at layer:',out)
