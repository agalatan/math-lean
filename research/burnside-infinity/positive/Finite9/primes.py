from math import isqrt
def prime_table():
    p=999999991
    for _ in range(110):
        while any(p%k==0 for k in range(3,isqrt(p)+1,2)):p-=10
        x=2
        while pow(x,(p-1)//5,p)==1:x+=1
        z=pow(x,(p-1)//5,p)
        yield p,z
        p-=10
if __name__=='__main__':
    for p,z in prime_table():print(p,z)
