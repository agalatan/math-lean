"""Is a cyclic word a shear norm  w sigma^k(w) sigma^2k(w) sigma^3k(w) sigma^4k(w)  (letters compared after
reducing runs of b modulo five)?  Tried on every rotation, on the inverse, and with a and b exchanged."""
from words5 import *
W={'J1':'aabAABaBBabAbbABababABABaBabAbABabbabABBAB','J2':'aabABABaBBabAbABababABBABaBabAABabbabAbbAB',
   'E+':'aabAABaabABAbaBabABAbaaBAAbaaBAbABabaBAbAB','E-':'aabaBAbABabaBAbAABAAbAABAbaBabABAbaBaabaaB',
   'L47':'abAABBababABBABBaBBabAbABBaabABABBabbabAbbABBaB'}
swap=str.maketrans('abAB','baBA')
def shapes(t):
    out=set()
    for v in (t,inv(t),t.translate(swap),inv(t).translate(swap)):
        for i in range(len(v)): out.add(v[i:]+v[:i])
    return out
for name,t in W.items():
    hits=set()
    target=canon(cyc(modb(t)))
    for v in shapes(t):
        for L in range(1,len(v)):
            w=v[:L]
            for k in range(1,5):
                n=cyc(modb(''.join(sigma(w,k*j) for j in range(5))))
                if canon(n)==canon(cyc(modb(v))): hits.add((w,k))
    print(name,len(hits),sorted(hits,key=lambda h:len(h[0]))[:6])
