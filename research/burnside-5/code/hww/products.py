# codex-8e3d, #173. Index the printed products, including higher commutators.
# Usage: python3 -B products.py D stream[.gz|.xz] [j i]
# The optional pair prints the corresponding product with auxiliary letters.
import gzip
import lzma
from collections import Counter
import sys
from table import chain, deep, expand, pairs, rel, rows

def check_leading(j,i):
    a,b=expand(chain[j]),expand(chain[i])
    if min(a)+min(b)!=min(b)+min(a):
        return
    c=Counter()
    for x,s in a.items():
        for y,t in b.items():
            c[x+y]+=s*t
            c[y+x]-=s*t
    assert any(c.values())

def main():
    d,path = int(sys.argv[1]), sys.argv[2]
    selected = tuple(map(int,sys.argv[3:]))
    assert 13<=d<=15 and (not selected or selected in pairs)
    sizes,product={},{}
    opener = gzip.open if path.endswith('.gz') else lzma.open if path.endswith('.xz') else open
    with opener(path,'rt') as f:
        for line in f:
            fields = line.split()
            label = fields.pop(0)
            assert label not in sizes
            size=0
            if label.startswith("P"):
                seed=fields.pop(0)
                size=1 if seed.startswith('F') else 2*sizes['P'+seed[1:-1]]
            for term in fields:
                name,power=term.split(':')
                size+=abs(int(power))*(sizes[name] if name.startswith('P') else 1)
            sizes[label]=size
            if label.startswith('T'):
                product[tuple(map(int,label[1:].split(',')))]=line.strip()
    high = dict(deep(d))
    assert {k[1:] for k in sizes if k.startswith('L')}=={w[:d] for e in high.values() for w in e}
    assert set(product)=={p for p in pairs if len(rows.get(p,()))!=1}
    if not selected:
        print("j\ti\ttype\tfree_length\tthrough_degree\tfifth_count")
    for j,i in pairs:
        p=j,i
        name=f'T{j},{i}'
        size=sizes.get(name,0)
        through=str(d)
        tail=rows.get(p,())
        kind='omitted' if not tail else 'printed'
        if len(tail)==1:
            kind,through='definition','exact'
            assert not rel(j,i)
        elif p in high:
            assert not size
            check_leading(j,i)
            n=len(chain[j]+chain[i])
            through=str(n)
            size=sum(abs(c)*sizes["L"+w[:d]]*(2**(n-d)) for w,c in high[p].items())
            product[p]=f'H{j},{i} '+' '.join(f'L{w}:{c}' for w,c in high[p].items())
        if kind!='definition':
            assert size>0
        if not selected:
            print(j,i,kind,len(rel(j,i)),through,size,sep='\t')
        elif selected==p:
            print(product.get(p,"empty product by definition"))
            print(f"through={through} fifths={size}",file=sys.stderr)

if __name__=='__main__':
    main()
