from Lower import *
F,H,J=K['F'],K['H'],K['J']
basis=[bracket(x,t) for x in (A,B) for t in (F,H,J)]+[{'aaaaa':1},{'bbbbb':1}]
def delta(w):
    d=Counter()
    for i in range(1,31):
        a,b='',''
        for j,c in enumerate(w):
            if (i>>j)&1:a+=c
            else:b+=c
        d[a,b]+=1
    return reduced(d)
m={};n={}
for w in product('ab',repeat=5):insert(delta(w),m)
for v in basis:
    d=Counter()
    for w,x in v.items():d.update({t:x*y for t,y in delta(w).items()})
    assert not reduced(d)
    insert(reduced(v),n)
assert len(m)==24 and len(n)==8
print('Reduced coproduct rank 24, primitive basis rank 8.')
