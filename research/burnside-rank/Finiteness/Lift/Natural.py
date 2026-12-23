"""Generate the actual lifted words and the finite-search inputs."""
from pathlib import Path
def inv(x):return x[::-1].swapcase()
def red(x):
    y=''
    for c in x:y=y[:-1] if y and inv(c)==y[-1] else y+c
    return y
def cm(x,y):return red(inv(x)+inv(y)+x+y)
def cyc(x):
    x=red(x)
    while len(x)>1 and x[0]==inv(x[-1]):x=x[1:-1]
    return x
def r(p,d):
    return red(''.join(dict(a=p,A=inv(p),b=d,B=inv(d))[c] for c in 'aBABAbAbabaB'))
def near(a,b):
    p=cm(b,a)
    return r(p,cm(p,a))
U=near("a","b")
assert len(U)==46 and near("a","ab")==U
V=cm(U,"bb")
Z=cm(V,"b")
D=cm(Z,"b")
T="b"
for s in "abbaaaa": T=cm(T,s)
assert len(T)==310
words=dict(U=U,V=V,Z=Z,D=D,adjacent=cm(cm(U,"b"),U),longtest=cm(T,"a"))
for name,w in words.items():print(name,len(w),len(cyc(w)),w)
