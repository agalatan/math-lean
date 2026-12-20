def inv(s):return s[::-1].swapcase()
def red(s):
    t=[]
    for c in s:
        if t and c==t[-1].swapcase(): t.pop()
        else:t.append(c)
    return ''.join(t)
def cm(x,y):return red(inv(x)+inv(y)+x+y)
def conj(x,i):return red('A'*i+x+'a'*i)
def cyc(s):
    s=red(s); i=0
    while i*2<len(s) and s[i]==s[~i].swapcase():i+=1
    return s[i:len(s)-i],i
def chain(s):
    w=s[0]
    for v in s[1:]:w=cm(w,v)
    return w
s='babbababb'+'aaa'
u=chain(s[:-3]);z=chain(s);w=cm('a',z)
