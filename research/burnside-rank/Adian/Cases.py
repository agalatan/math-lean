from pathlib import Path
import json,csv,sys
p=Path(sys.argv[1])/'research'/'burnside-infinity'
rows=list(csv.DictReader((p/'shlepkin'/'Shlepkin-89.csv').open()))
assert len(rows)==89
C={'J1':'aabAABaBBabAbbABababABABaBabAbABabbabABBAB','J2':(p/'j2'/'search'/'J2.txt').read_text().strip()}
for key in ('signed_relator','changed_generators_relator'):
    for r in rows:C[key+'_'+r['catalogue_id']]=r[key]
def inv(w):return w[::-1].swapcase()
p=['ab','aba','abba']
q=p
for _ in range(2):
    p,q=([p[i]+q[(i+1)%3]+p[(i+2)%3]for i in range(3)],
         [q[(i+2)%3]+p[(i+1)%3]+q[i]for i in range(3)])
marks=[p[1]+inv(p[0]),p[2]+inv(p[0])]+[p[0]+y for y in q]
for i,target in enumerate(["eccdBDBEEDbDAecBDcbDeDEEAEcddaEBDaCeADBED","abEDBeAcEdadEBCaBabCDBBCBDaccbddBAeBebcdeAc","dBcdAAbEBdEcecbEDABcBeaBdEBEaEaDBCCaCbcecEaC","dEcecdBcdAAbEbbeeBADbeBBDCbdEEBdecAAeebCEcbdAc"]):
    C['UVWZ'[i]]=''.join(marks['abcde'.index(c.lower())] if c.islower() else inv(marks['abcde'.index(c.lower())])for c in target)
def bracket(a,b):return inv(a)+inv(b)+a+b
g='b'
for c in 'abbababb aaa'.replace(' ',''):g=bracket(g,c)
C['g34x']=bracket(g,'a')
def primitive(w):
    n=len(w)
    if n==1:return w in 'AB'
    if any(w[i]==w[i-1].swapcase() or w[i]==w[i-1]==w[i-2] for i in range(n)):return False
    return (w+w).find(w,1)==n and w==min(t[i:]+t[:i]for t in(w,inv(w))for i in range(n))
from itertools import product
for n in range(1,6):
    for w in map(''.join,product('abAB',repeat=n)):
        if primitive(w):C['power_'+w]=w*5
assert sum(k.startswith('power_') for k in C)==29
print(json.dumps(C))
