# codex-2f29, reps of zero-norm sets for independently powered generators
def index(i,j):
    if i>2:i,j=5-i,5-j
    return 4*(i-1)+j-1
def act(m,a,b,sw):
    from itertools import product
    ans=0
    for i,j in product((1,2),range(1,5)):
        if m>>index(i,j)&1:
            u,v=i*a%5,j*b%5
            ans |= 1<< (index(v,u) if sw else index(u,v))
    return ans
def reps():
    return [m for m in range(256) if m==min(act(m,a,b,s) for a in range(1,5) for b in range(1,5) for s in [0,1])]
if __name__=='__main__':print(*sorted(reps(),key=lambda m:(bin(m).count('1'),m)))
