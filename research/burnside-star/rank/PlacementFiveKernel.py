# research/burnside-star/rank/PlacementFiveKernel.py
"""Compute the reduction of the integral exterior-preserving placement lattice."""

import json
import sys

import numpy as np
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_decomp


data = json.load(sys.stdin)
t = hermite_normal_form(Matrix(data["gamma"]).T, D=5**9)
t_inv = t.inv()
if sys.argv[1:] == ["--header"]:
    for column in data["gamma"]:
        coords = t_inv * Matrix(column)
        assert all(x.q == 1 for x in coords)
        print(*(int(x) % 5 for x in coords))
    sys.exit(0)
d = t_inv * Matrix(data["cells"]).T
assert all(x.q == 1 for x in d)
d = Matrix([[int(x) for x in row] for row in d.tolist()])
cell_basis = hermite_normal_form(d, D=5**15)
diag, left, right = smith_normal_decomp(cell_basis, domain=ZZ)
assert diag == left * cell_basis * right
assert abs(left.det()) == abs(right.det()) == 1
scales = [abs(int(diag[i,i])) for i in range(20)]
assert set(scales) <= {1,5,25}
print("D within T Smith:", scales, file=sys.stderr)
cell_coords = np.array((left*d).tolist(), dtype=np.int64)
matrix = np.zeros((190,76*20),dtype=np.int64)
row=0
for a in range(20):
    for b in range(a+1,20):
        scale=min(scales[a],scales[b])
        assert not np.any(cell_coords[a,:]%scale) and not np.any(cell_coords[b,:]%scale)
        matrix[row,a::20]=cell_coords[b,:]//scale
        matrix[row,b::20]=-cell_coords[a,:]//scale
        row+=1

if len(sys.argv)>1:
    with open(sys.argv[1]) as f:
        joint=json.load(f)
    with open(sys.argv[2]) as f:
        laws=json.load(f)["laws"]
    t_basis=(t*left.inv()).tolist()
    ambient_cells=data["cells"]
    den=joint["denominator"]
    pairs=[(i,j) for i in range(20) for j in range(i+1,20)]
    columns=[]
    for cell in ambient_cells:
        for i in range(20):
            change=[t_basis[j][i] for j in range(20)]
            columns.append([2*(change[a]*cell[b]-change[b]*cell[a]) for a,b in pairs])
    columns.extend(laws)
    rows=[]
    for row in joint["inverse"]:
        values=[sum(c*col[i] for i,c in row) for col in columns]
        assert all(x%den==0 for x in values)
        rows.append([int(x//den)%5 for x in values])
    matrix=np.array(rows,dtype=np.int64)

matrix %= 5
raw=matrix.copy()
pivots=[]
for col in range(matrix.shape[1]):
    idx=len(pivots)
    if idx==matrix.shape[0]:
        break
    available=np.flatnonzero(matrix[idx:,col])
    if not len(available):
        continue
    p=idx+available[0]
    matrix[[idx,p]]=matrix[[p,idx]]
    matrix[idx]=(matrix[idx]*pow(int(matrix[idx,col]),-1,5))%5
    scales_col=matrix[:,col].copy()
    scales_col[idx]=0
    matrix=(matrix-scales_col[:,None]*matrix[idx])%5
    pivots.append(col)
assert len(pivots)==190
free_cols=sorted(set(range(matrix.shape[1]))-set(pivots))
kernel=np.zeros((matrix.shape[1],len(free_cols)),dtype=np.int64)
kernel[free_cols,range(len(free_cols))]=1
kernel[pivots,:]=-matrix[:,free_cols]%5
assert not (raw @ kernel % 5).any()
for normal, ambient in zip(zip(*left.inv().tolist()),zip(*(t*left.inv()).tolist())):
    print(*(int(x)%5 for x in [*normal,*ambient]))
print(kernel.shape[1])
for col in kernel.T:
    entries = [(int(i),int(col[i])) for i in np.flatnonzero(col)]
    print(len(entries),*(x for entry in entries for x in entry))
