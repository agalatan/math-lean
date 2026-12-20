# codex-2f29. Integer Magnus series in two noncommuting letters for C12.
from functools import lru_cache
from math import comb
from collections import Counter
import json
N=13
def zero():
    return [[0]*(1<<d) for d in range(N+1)]
def identity():
    a=zero()
    a[0][0]=1
    return a
def tensoradd(row,a,b,sign=1):
    m=len(b)
    for i,ai in enumerate(a):
        if ai:
            off=i*m
            t=ai*sign
            for j,bj in enumerate(b):
                row[off+j]+=t*bj
def times(a,b):
    c=zero()
    for i,r in enumerate(a):
        if any(r):
            for j,s in enumerate(b[:N+1-i]):
                if any(s): tensoradd(c[i+j],r,s)
    return c
def power(a,n):
    assert a[0]==[1]
    if n==1: return a
    t=[ [0] ] + a[1:]
    step=next((d for d in range(1,N+1) if any(t[d])),N+1)
    c=identity()
    term=identity()
    m=1
    for i in range(1,N//step+1):
        m=m*(n-i+1)//i
        if not m: break
        term=times(term,t)
        for k in range(i*step,N+1):
            if any(term[k]): c[k]=[r+m*s for r,s in zip(c[k],term[k])]
    return c
def cm(a,b):
    return times(power(times(b,a),-1),times(a,b))
def swap(a):
    return [r[::-1] for r in a]
def coefficients(x,y):
    c=[identity(),times(x,y)]
    for m in range(2,13):
        f=times(power(x,m),power(y,m))
        head=identity()
        for i in range(1,m):
            head=times(head,power(c[i],comb(m,i)))
        c.append(times(power(head,-1),f))
        assert times(head,c[m])==f
        assert all(not any(c[m][i]) for i in range(1,m))
    return c
def word(i,n):return format(i,'0%db'%n).translate(str.maketrans('01','xy'))
def code(s):return int(s.translate(str.maketrans('xy','01')),2)
def lead(array,n):return {word(i,n):t for i,t in enumerate(array[n]) if t}
def magnus():
    x,y=identity(),identity()
    x[1][0]=y[1][1]=1
    c=coefficients(x,y)
    assert coefficients(y,x)==[swap(a) for a in c]
    z=y
    for g in 'xyyxyxyyxxx':z=cm(z,x if g=='x' else y)
    return c,z
if __name__=="__main__":
    c,z=magnus()
    json.dump([c[-1],z],open("series.json","w"))
    for j in range(2,13):
        l=c[j][j]
        print(j,sum(bool(x) for x in l),max(map(abs,l)),sum(x%5!=0 for x in l),
            'swap+/-',sum((a+b)%5!=0 for a,b in zip(l,l[::-1])),sum((a-b)%5!=0 for a,b in zip(l,l[::-1])))
    print("z mod5",sum(x%5!=0 for x in z[12]),max(map(abs,z[12])))
