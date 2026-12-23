def inv(s): return s[::-1].swapcase()
def comm(a,b): return inv(a)+inv(b)+a+b
blocks=['ab','aba','abba']*2
for i in range(2):
    blocks=[''.join(blocks['abcABC'.index(c)] for c in w)for w in ['aBc','bCa','cAb','CbA','AcB','BaC']]
basis=[blocks[i]+inv(blocks[0]) for i in [1,2]]+[blocks[0]+blocks[i] for i in [3,4,5]]
row=[(1,0),(0,1),(0,-1),(-1,0),(0,0)]
def wr(w):
    out=[]
    for j in range(5):
        h=j
        x=y=z=0
        for c in w:
            if c=='a': h=(h+1)%5
            elif c=='A': h=(h-1)%5
            else:
                r,s=row[h]
                if c=='B': r,s=-r,-s
                z=(z+y*r)%5
                x,y=(x+r)%5,(y+s)%5
        assert h==j
        out.append((x,y,z))
    return list(zip(*out))
w=''.join(s*r for s,r in zip(basis,[2,1,2,2,1]))
v=wr(w)
print('W',v)
for i in range(5):
    for j in range(i):
        print(i,j,wr(comm(basis[i],basis[j]))[-1])
assert wr(w)==wr(comm(basis[1],basis[0])+comm(basis[2],basis[1])*2)
