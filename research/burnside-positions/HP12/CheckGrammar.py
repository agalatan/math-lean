# codex-2f29. Independent check of the freely reduced grammar over Z to degree 13.
from pathlib import Path
from collections import Counter
from magnus import magnus,identity,power,times,swap

def grammar():
    lines=[tuple(map(int,l.split())) for l in Path('Reduced12.tsv').read_text().splitlines()
           if l and not l.startswith('#')]
    uses=Counter(abs(i) for _,a,b,n in lines for i in (a,b))
    x=identity()
    x[1][0]=1
    v={1:x,2:swap(x),-1:power(x,-1),-2:power(swap(x),-1)}
    lens={1:1,2:1}
    ends={1:1,-1:-1,2:2,-2:-2}
    for i,a,b,n in lines:
        assert i>max(abs(a),abs(b)) and i not in lens
        assert n==lens[abs(a)]+lens[abs(b)]
        assert ends[-a]!=ends[b]
        ends[i]=ends[a]
        ends[-i]=ends[-b]
        lens[i]=n
        v[i]=times(v[a],v[b])
        v[-i]=times(v[-b],v[-a])
        for j in (abs(a),abs(b)):
            uses[j]-=1
            if uses[j]==0:
                del v[j],v[-j]
    assert i==647 and n==11507828712
    return v[i],v[-i]
if __name__=='__main__':
    c,z=magnus()
    a,b=grammar()
    assert a==c[12] and b==power(c[12],-1)
    print("Both signed grammar roots match the integer Magnus series through degree 13.")
