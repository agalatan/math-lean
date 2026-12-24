# research/burnside-star/rank/PlacementExteriorLattice.py
"""Compare the baseline exterior area to the joint integral lattice."""

import json
import math
import sys

from sympy import Matrix, ilcm
from sympy.matrices.normalforms import hermite_normal_form


def pivots(columns, indices, prime):
    basis = {}
    selected = []
    for i in indices:
        col = [x % prime for x in columns[i]]
        for j in sorted(basis):
            c = col[j]
            if c:
                row = basis[j]
                col[j:] = [(x-c*y) % prime for x,y in zip(col[j:], row[j:])]
        first = next((j for j,x in enumerate(col) if x), None)
        if first is None:
            continue
        inv = pow(col[first],-1,prime)
        basis[first] = [(x*inv)%prime for x in col]
        selected.append(i)
        if len(selected) == 190:
            return selected
    raise ArithmeticError("Expected full modular rank")


def main(path, full=False):
    with open(path) as f:
        data = json.load(f)
    target = data["baseline"]
    cols = list(dict.fromkeys(map(tuple,data["laws"] + data["placementColumns"])))
    forward = pivots(cols, range(len(cols)), 3)
    first = Matrix([cols[i] for i in forward]).T
    d1 = abs(int(first.det(method="domain-ge")))
    print("first determinant bits:",d1.bit_length(),flush=True)
    reverse = pivots(cols, reversed(range(len(cols))), 7)
    second = Matrix([cols[i] for i in reverse]).T
    d2 = abs(int(second.det(method="domain-ge")))
    bound = math.gcd(d1,d2)
    print("gcd determinant bits:",bound.bit_length(),flush=True)
    h = hermite_normal_form(first.row_join(second),D=bound)

    def inverse_lattice(hnf):
        inv = hnf.inv(method="DM")
        n = int(ilcm(*(x.q for x in inv)))
        rows = [[(i,int(x)) for i,x in enumerate(row) if x]
                for row in (n*inv).tolist()]
        return n, rows

    def contains_function(hnf):
        n, rows = inverse_lattice(hnf)
        return lambda col: all(sum(c*col[i] for i,c in row)%n==0 for row in rows)

    contains = contains_function(h)
    for start in range(0,len(cols),1000):
        if not full and contains(target):
            print("Target lies in the lattice before block",start,flush=True)
            return
        additions = [c for c in cols[start:start+1000] if not contains(c)]
        if additions:
            bound = math.prod(int(h[i,i]) for i in range(190))
            h = hermite_normal_form(h.row_join(Matrix(additions).T),D=bound)
            contains = contains_function(h)
            print("added",len(additions),"columns from block",start,flush=True)
    assert all(map(contains,cols))
    print("Exact target membership:",contains(target),flush=True)
    if full:
        n, rows = inverse_lattice(h)
        def coords(col):
            res = [sum(c*col[i] for i,c in row) for row in rows]
            assert all(t%n==0 for t in res)
            return [t//n for t in res]
        laws = [coords(col) for col in data["laws"]]
        law_rank = {}
        def rem(col):
            col = [x%5 for x in col]
            for j in sorted(law_rank):
                c = col[j]
                if c:
                    col[j:] = [(x-c*y)%5 for x,y in zip(col[j:],law_rank[j][j:])]
            return col
        for col in laws:
            red = rem(col)
            index = next((i for i,x in enumerate(red) if x),None)
            if index is not None:
                law_rank[index] = [x*pow(red[index],-1,5)%5 for x in red]
        print("Short-law rank in the joint lattice mod five:",len(law_rank),flush=True)
        print("Reduced baseline mod five:",rem(coords(target)),flush=True)
        with open(sys.argv[3],"w") as f:
            json.dump({"denominator":n,"inverse":rows,"lawsMod5":law_rank,
                       "target":rem(coords([-x for x in target]))},f)


if __name__=="__main__":
    main(sys.argv[1],len(sys.argv)>3 and sys.argv[2]=="--full")
