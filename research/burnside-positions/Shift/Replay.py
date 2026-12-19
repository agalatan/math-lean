"""codex-2f29, replay successful forced enumerations and the compatible-set bound.
Run without -O. Needs the research/burnside-5/code/shift sources (twelve.py and integral.py).
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from fractions import Fraction as Q
import argparse, hashlib, subprocess, sys, tempfile

here = Path(__file__).resolve().parent
def replay(cert, jobs):
    # All certificate rows must finish within their declared limits, pass the
    # final permutation and relator checks, and give the declared index.
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp)/"forced"
        subprocess.run(["c++","-std=c++17","-Wall","-Wextra","-Werror","-O3",
                        str(here/"Forced.cpp"),"-o",str(exe)],check=True)
        def run(rows):
            batch = ''.join(line+'\n' for line in rows)
            p = subprocess.run([str(exe)],input=batch,capture_output=True,text=True)
            if p.returncode:
                raise RuntimeError(f"batch starting at {rows[0]} failed: {p.stderr}")
            assert p.stdout.split() == [line.split()[0] for line in rows]
            return len(rows)
        rows = sorted(cert, key=lambda x:-int(x.split()[-2]))
        with ThreadPoolExecutor(jobs) as pool:
            assert sum(pool.map(run,[rows[i::jobs] for i in range(jobs)])) == len(cert)
    print("Replayed",len(cert),"forced tables.", flush=True)

def main():
    if not __debug__: raise RuntimeError("Enable assertions")
    parser=argparse.ArgumentParser()
    parser.add_argument("shift",type=Path,help="path to research/burnside-5/code/shift")
    parser.add_argument("--jobs",type=int,default=1)
    parser.add_argument("--arithmetic-only",action="store_true",help="trust all recorded table completions")
    args=parser.parse_args()
    assert 1 <= args.jobs <= 128
    sys.path.insert(0,str(args.shift.resolve()))
    import twelve as tw
    import integral as it
    tw.check_swap()
    raw = b''.join((here / f'cert-{i}.tsv').read_bytes() for i in (1, 2, 3))
    assert hashlib.sha256(raw).hexdigest() == 'f2b6db3ef5712fedca8d800726501c6965b2cdf79efe4ba42d85f62f22b78a1f'
    cert = raw.decode('ascii').splitlines()
    assert len(cert) == 15903
    exclusions=set()
    for row in cert:
        w,mark,mode,extra,cap,index=row.split()
        assert len(w) in (12,24,36,48,60) and set(w)<=set('1234') and w not in exclusions
        assert set(mark)<=set("NDSIAB") and 0<=int(mode)<=8 and int(extra) in (0,1)
        assert 1<=int(index)<=int(cap)<=13000000
        exclusions.add(w)
    base=tw.first_rows()
    singles=sorted(set(base)-exclusions)
    assert len(singles)==85
    pairs=set(tw.comparisons(singles))
    assert {w for w in exclusions if len(w)==12}<=set(base)
    remaining=sorted(pairs-exclusions)
    print("Single classes",len(singles),"pairs unresolved",len(remaining),"of",len(pairs), flush=True)
    words,adj=tw.graph(singles,remaining)
    print("Vertices",len(words),"edges",sum(e.bit_count() for e in adj)//2)
    # Enumerate ALL cliques, since some exclusions involve 3-5 vertices.
    # A true clique remains true on the same pair when one changes the
    # common marking and rescales every word consistently.
    weights=[len(set(tw.orbit(w))) for w in words]
    assert set(weights)<={12,24}
    def canonical(indices):
        return min(''.join(sorted(tw.canonical(tw.scale(words[i],j)) for i in indices))
                   for j in range(1,5))
    def cliques(indices,mask):
        yield indices
        while mask:
            low=mask & -mask
            i=low.bit_length()-1
            mask^=low
            yield from cliques(indices+[i],mask&adj[i])
    best=0
    count=0
    for indices in cliques([],2**len(words)-1):
        count+=1
        size=sum(weights[i] for i in indices)
        if size<=best:continue
        from itertools import combinations
        if any(canonical(group) in exclusions for n in range(2,len(indices)+1)
               for group in combinations(indices,n)):continue
        best=size
        largest=[words[i] for i in indices]
    J=best
    print("Cliques",count,"largest survivor",largest,"ordered bound",J)
    # Recompute the walk recurrence and exact spectral inequality.
    poly = [[1],[0,1]]
    for j in range(2,13):
        poly.append(it.add([0]+poly[-1],poly[-2],-5 if j==2 else -4))
    m=[1]
    for j,count in enumerate([0,0,0,0,80,240+5*J],1):
        p=it.even(poly[2*j])
        assert p[-1]==1
        m.append(count-it.expect(p[:-1],m))
    assert m==[1,5,45,485,5725,71525,929805+5*J]
    shift,f=BOUND
    q=it.product(it.h(shift),f,f)
    assert len(q)==7 and q[-1]>0
    value=it.expect(q,m)
    print("Shift",shift,"polynomial",f,"upper expectation",value,flush=True)
    assert value<0
    if args.arithmetic_only:
        print("Audit of table completions skipped.")
    else:
        replay(cert,args.jobs)

BOUND=(Q(1016173,200000),[199,-332,56])
if __name__=="__main__":main()
