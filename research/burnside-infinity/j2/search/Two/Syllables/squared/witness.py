from itertools import groupby
j='aabABABaBBabAbABababABBABaBabAABabbabAbbAB'
u=j+j[17:]+j[:17]
def reduced(w):
 d=[]
 for c in w:
    x=c.lower()
    e=(1 if x==c else -1)
    if d and d[-1][0]==x:e+=d.pop()[1]
    if e%5:d.append((x,e%5))
 while d and d[0][0]==d[-1][0]:
    x,e=d[0]
    f=d.pop()[1]
    d[0]=(x,(e+f)%5)
    if not d[0][1]:d.pop(0)
 return ''.join(str(v) for x,v in d)
def spelled(s):
 return ''.join(('ab'[i%2] if int(d)<=2 else 'AB'[i%2])*min(int(d),5-int(d)) for i,d in enumerate(s))
def canon(s):
 def orient(s,i):
    v=s[i:]+s[:i]
    p,q=[pow(int(x),-1,5) for x in v[:2]]
    return ''.join(str(int(x)*[p,q][j%2]%5) for j,x in enumerate(v)),p,q
 c,f,i=min((orient(t,i),f,i) for f,t in enumerate((s,s[::-1])) for i in range(len(t)))
 print('before',s,'reversed',bool(f),'left rotation',i,'scales',c[1:], 'after',c[0])
 return c[0]
s=canon(reduced(u)); assert s.startswith('11111')
s=canon(reduced('BABAB'+spelled(s[5:]).translate(str.maketrans('abAB','baBA'))))
s=canon(reduced(''.join({'b':'ba','B':'AB'}.get(c,c) for c in spelled(s))))
print('Final spelling',len(spelled(s)),spelled(s))
