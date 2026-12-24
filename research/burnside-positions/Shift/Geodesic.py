"""Exact Shift walk bounds, codex-1e9f, #65. Run with Python 3.10+."""
from fractions import Fraction as Q
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Run with assertions enabled")
root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root / "burnside-5/code/shift"))
import integral as it


def path(weights, numerator, bound):
    c = Q(numerator, 10**6)
    w = [0, *weights, 0]
    assert all(0 < y and x+z <= 2*c*y for x, y, z in zip(w, w[1:], w[2:]))
    v = [1000, 309, -809, -809, 309]
    assert sum(v) == 0
    a, b = [sum(x*v[(i+j) % 5] for i, x in enumerate(v)) for j in (1, 2)]
    assert (a, b) == (772519, -2022481)
    assert 25 - 10*(1-Q(a,b))*(1-c) <= bound


d6, d7 = Q("23.95"), Q("24.1666")
path([38268343, 70710678, 92387953, 100000000, 92387953, 70710678, 38268343], 923880, d6)
path([34202014, 64278761, 86602540, 98480775, 98480775, 86602540, 64278761, 34202014], 939693, d7)


def expect(poly, j):
    return it.expect(poly, [1, 5, 45, 485, 5725, 71525, 929805+5*j])


p = [[1], [0, 1]]
for i in range(2, 17):
    p.append(it.add([0]+p[-1], p[-2], -5 if i == 2 else -4))
cyclic = it.even(p[16])
for i in range(2, 16, 2):
    cyclic = it.add(cyclic, it.even(p[i]), -3)

r = Q("5.116284")
f = [Q("4.8356"), (d7-(6*r-274)/9-64)/2, 1]
poly = it.add(cyclic, it.product([d7,-1], [0,1], it.h(r), f, f), Q(1,9))
assert len(poly) == 7 and poly[-1] > 0
assert expect(poly, 24) < -2996 and expect(poly, 36) < 4557 < 5*912
print("L", r, "values", expect(poly, 24), expect(poly, 36))

s = Q("69.278")
g = [Q("13.0052"), Q("-18.1162"), 1]
H = [785+s, -217, 12]
P = it.product(H, g)
F = it.product(P, g)
M = 785+s+(12*d7-217)*d6
size = 1+sum(5*4**(i-1) for i in [2,4,6])
lower = 12*it.expect(P, [25**j for j in range(5)])-36*size
assert size == 5461 and 12*d7 > 217 and M > 0 and F[-1] > 0
assert M*expect(F, 36) < lower-655
print("W", s, "gap", lower-M*expect(F, 36))
