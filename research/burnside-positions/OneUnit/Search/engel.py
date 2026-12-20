from collections import Counter
def inv(w):
    return w[::-1].swapcase()
def red(s,cy=False):
    v=[]
    for c in s:
        if v and c==v[-1].swapcase():v.pop()
        else:v.append(c)
    if cy:
        while v and v[0]==v[-1].swapcase():v=v[1:-1]
    return ''.join(v)
def sh(s,n=1):
    return ''.join(chr(ord(c)+(n%5)-5*((ord(c.lower())-97+n%5)//5)) for c in s)
def D(s):
    return red(inv(s)+sh(s))
def comm(a,b):return red(inv(a)+inv(b)+a+b)
if __name__=='__main__':
    a='a'
    for i in range(7):
        print(i,len(a),a,'comm',len(red(comm(a,sh(a)),True)))
        a=D(a)
