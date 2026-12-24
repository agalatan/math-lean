"""Exact conditional scalar tests for the SOS campaign. codex-8e3d, #906.

See docs/SOSCuts.md. Requires the graph, geodesic and walk-count inputs
of burnside-positions/Shift/Geodesic.md. No ordinary SOS is asserted.
"""
from fractions import Fraction as Q
from functools import lru_cache

L_COST = Q("5.116284")
W_COST = Q("69.55")
D6, D7 = Q("23.95"), Q("24.1666")


def product(*polys):
    out = [Q(1)]
    for p in polys:
        result = [Q(0)] * (len(out) + len(p) - 1)
        for i, a in enumerate(out):
            for j, b in enumerate(p):
                result[i+j] += a*b
        out = result
    return out


def tau(poly, j):
    moments = [1, 5, 45, 485, 5725, 71525, 929805 + 5*j]
    if len(poly) > len(moments):
        raise ValueError("unavailable moment")
    return sum(a*b for a, b in zip(poly, moments))


def path_bound(weights, c, bound):
    row = [0, *weights, 0]
    v = [1000, 309, -809, -809, 309]
    a, b = [sum(x*v[(i+j) % 5] for i, x in enumerate(v)) for j in (1, 2)]
    if not (weights and all(y > 0 and x+z <= 2*c*y for x, y, z in zip(row, row[1:], row[2:]))
            and sum(v) == 0 and b < 0 and 25-10*(1-Q(a, b))*(1-c) <= bound):
        raise ArithmeticError("path or five-neighbor estimate failed")


def walks():
    # A nonbacktracking walk p_i has variable A. Even p_i use X=A^2.
    p = [[1], [0, 1]]
    for i in range(2, 17):
        q = [0] + p[-1]
        for j, x in enumerate(p[-2]):
            q[j] -= (5 if i == 2 else 4)*x
        p.append(q)
    return [q[::2] for q in p[::2]]


def l_margins(r=L_COST):
    even = walks()
    cyclic = even[-1][:]
    for poly in even[1:-1]:
        for i, a in enumerate(poly):
            cyclic[i] -= 3*a
    f = [Q("4.8356"), (D7-(6*r-274)/9-64)/2, 1]
    h = [(35+r)**2, 6*r-274, 9]
    rhs = product([D7, -1], [0, 1], h, f, f)
    coeff = [a + b/9 for a, b in zip(cyclic, rhs)]
    if len(coeff) != 9 or any(coeff[7:]) or coeff[6] <= 0:
        raise ArithmeticError("degree cancellation failed")
    return -tau(coeff[:7], 24), 5*912-tau(coeff[:7], 36)


def w_margins(s=W_COST):
    h = [785+s, -217, 12]
    g7, g6 = [Q("12.86"), Q("-17.92"), 1], [Q("12.85"), Q("-17.90"), 1]
    even = walks()
    p = even[4][:]
    for i, a in enumerate(even[3]):
        p[i] -= 8*a
    t = 2*p[3]+D7+Q(217, 12)-2*g7[1]
    y = product(p, p)
    for i, a in enumerate(product([D7, -1], [0, 1], h, g7, g7)):
        y[i] += a/12
    for i, a in enumerate(product([D6, -1], h, g6, g6)):
        y[i] += t*a/12
    if not (t > 0 and not any(y[7:]) and y[6] > 0):
        raise ArithmeticError("invalid geodesic multiplier or cancellation")
    base = sum(a*25**i for i, a in enumerate(p))
    if base != 40960:
        raise ArithmeticError("wrong walk count")
    return base-tau(y[:7], 24), shell_lower(30)-tau(y[:7], 36)


def shell_lower(n):
    """J=36. At most n of the 180 twelve-cycle walks have equal outer turns."""
    return 40960 + 20*12 + 80*72 - 16*n + 240*2 + 4*(180-n)


@lru_cache(maxsize=1)
def check():
    path_bound([38268343, 70710678, 92387953, 100000000, 92387953, 70710678, 38268343],
               Q("0.923880"), D6)
    path_bound([34202014, 64278761, 86602540, 98480775, 98480775, 86602540, 64278761, 34202014],
               Q("0.939693"), D7)
    a, b = l_margins(), w_margins()
    if min(*a, *b) <= 0:
        raise ArithmeticError("conditional moment contradiction failed")
    return {"L": str(L_COST), "W": str(W_COST),
            "L_margins": list(map(str, a)), "W_margins": list(map(str, b))}


if __name__ == "__main__":
    print(check())
