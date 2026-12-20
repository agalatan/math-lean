"""Magnus leading degrees and witnesses, ordinary coefficients, in Z and F_5.

Run: python3 First.py Shlepkin-89.csv Catalogue.csv > First.csv
Python standard library, no external dependencies. Assertions must be enabled.

For positive words P,Q and a->1+X, b->1+Y, the coefficient of a
degree-n monomial is the number of copies of its sequence as a subsequence.
The first nonzero homogeneous part of P-Q is that of PQ^{-1}-1, since
Q^{-1} has constant 1. This works over both coefficient rings.
"""
import csv
import sys
from pathlib import Path
assert __debug__

def counts(w, cap):
    # Row d counts ordered subsequences of length d. Index = X,Y encoded as 0,1.
    v = [[0] * (1<<d) for d in range(cap+1)]
    v[0][0] = 1
    for i,c in enumerate(w):
        s = int(c=='b')
        for d in range(min(i,cap-1),-1,-1):
            t = v[d+1]
            for j,n in enumerate(v[d]):
                t[2*j+s] += n
    return v

def first(L,R):
    z = p = None
    for cap in (8,12,16):
        for d, (u,v) in enumerate(zip(counts(L,cap),counts(R,cap))):
            for j, (m,n) in enumerate(zip(u,v)):
                if m==n: continue
                a = m-n
                if z is None or a%5:
                    w = format(j,f"0{d}b").translate(str.maketrans("01","XY"))
                if z is None: z=(d,w,a)
                if a%5:
                    p=(d,w,a%5)
                    return z+p
    raise AssertionError('No witness through degree 16')

def records(file):
    with Path(file).open(newline='',encoding='utf-8-sig') as f:
        rows=list(csv.DictReader(f))
    assert len(rows)==len(set(r['catalogue_id'] for r in rows))==89
    return {r['catalogue_id']:r for r in rows}

def main(table,reference):
    a=records(table)
    b=records(reference)
    assert a.keys()==b.keys()
    writer=csv.writer(sys.stdout,lineterminator='\n')
    writer.writerow('catalogue_id lean_finiteness_criterion integer_degree integer_monomial integer_coefficient mod5_degree mod5_monomial mod5_coefficient'.split())
    for k,r in a.items():
        L,R=r['left_ab'],r['right_ab']
        assert set(L+R)=={'a','b'} and L!=R
        assert len(L)==len(R)==int(r['letters_per_side'])
        assert L+R[::-1].upper()==r['signed_relator']
        assert (L,R)==(b[k]['left_ab'],b[k]['right_ab'])
        writer.writerow((k,b[k]['lean_finiteness_criterion'])+first(L,R))

if __name__=='__main__':
    main(*sys.argv[1:])
