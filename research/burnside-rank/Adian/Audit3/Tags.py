from itertools import combinations as pairs,product
alpha='abcde'
vec=[(1,0,0,0),(-2,-2,-2,-1),(0,1,0,0),(0,0,1,0),(0,0,0,1)]
def tag(word):
    v=[0]*4
    z=[0]*6
    residue=0
    for ch in word:
        i=alpha.index(ch.lower())
        sign=1 if ch.islower() else -1
        if i==1:residue+=sign
        e=[x*sign for x in vec[i]]
        z=[(x+3*(v[k]*e[l]-v[l]*e[k]))%5 for x,(k,l) in zip(z,pairs(range(4),2))]
        v=[(a+b)%5 for a,b in zip(v,e)]
    assert not any(v)
    return [residue%5]+z
def rk(rows):
    piv={}
    for v in rows:
        for i in range(len(v)):
            k=v[i]
            if k%5:
                if i not in piv:
                    piv[i]=[x*pow(k,-1,5)%5 for x in v];break
                v=[(x-k*y)%5 for x,y in zip(v,piv[i])]
    return len(piv)
words='''eccdBDBEEDbDAecBDcbDeDEEAEcddaEBDaCeADBED
abEDBeAcEdadEBCaBabCDBBCBDaccbddBAeBebcdeAc
dBcdAAbEBdEcecbEDABcBeaBdEBEaEaDBCCaCbcecEaC
dEcecdBcdAAbEbbeeBADbeBBDCbdEEBdecAAeebCEcbdAc'''.split()
A=list(map(tag,words))
for w,t in zip(words,A):print(len(w),t)
print('rank',rk(A))
for t in A: print([(x-t[0]*y)%5 for x,y in zip(t,A[1])])
print(tag("aabccdde"))
