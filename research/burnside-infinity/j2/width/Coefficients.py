"""Small independent readout of the intermediate data used in the explanation."""
from Lower import J2, part, integral, solve, projections
from itertools import combinations

assert __debug__
assert len(J2) == 42
print(J2)
print("Degree, number of nonzero coefficients modulo 5")
for n in range(1,10):
    print(n, len(part(n)))
assert part(6) == {'abbbbb':2, 'bbbbba':3}
print("Degree 6", part(6))
assert solve(range(6),5) == ({}, [])
assert all(solve(s,7) is None for s in combinations(range(6),4))
print("Degree 5 gives six zero sums. Degree 7 excludes all 15 four-line supports.")
integral()
print("Required totals without zero-vector roots, C=2 D=2 E=2")
print("Omitted direction, possible totals modulo 5")
for s in combinations(range(6),5):
    omitted = next(k for k in range(6) if k not in s)
    v = projections(s,False)
    totals = {t:sorted({sum(r)%5 for r in v[t]}) for t in 'CDE'}
    print('Y' if omitted == 5 else 'X+'+str(omitted)+'Y', totals)
    assert totals['C'] == [0] if omitted == 5 else totals['D'] == [3]
