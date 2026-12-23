"""Numerical checks. Run with assertions enabled."""
assert __debug__
cap=lambda n:(4**(n+1)-7)//(9*5**33)
assert [cap(n) for n in range(40,48)]==[4,18,73,295,1181,4726,18904,75618]
assert 4**42 < 20*9*5**33
assert 60**5>75620 and 2**20>75620 and 11**5>75620
for n in range(40,48):
    k=1+(n-40)//2
    assert cap(n)<20*16**(k-1)
    assert n+2*k-int(n%2==0)==2*n-39
    print(n,cap(n),2*n-39,5*(n//2))
