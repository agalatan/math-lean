"""codex-2f29. A bound for the scalar relaxation in Closed.md.

Python 3.10+ and no dependencies. The lower certificate uses the Shift
inputs and the count 992 from Closed.py. The upper witness is a probability
measure for the relaxation only. No group realization is asserted.
"""
from fractions import Fraction as Q

if not __debug__:
    raise SystemExit("Run python3 -B Boundary.py with assertions enabled")


def mul(*polys):
    result = [1]
    for p in polys:
        y = [0] * (len(result)+len(p)-1)
        for i, a in enumerate(result):
            for j, b in enumerate(p):
                y[i+j] += a*b
        result = y
    return result


def add(*polys):
    return [sum(p[i] for p in polys if i < len(p))
            for i in range(max(map(len, polys)))]


def H(r):
    return [(35+r)**2, 6*r-274, 9]


def expect(p, m):
    assert len(p) <= len(m)
    return sum(a*b for a, b in zip(p, m))


def ev(p, x):
    return expect(p, [x**i for i in range(len(p))])


# D_n = 2*4^n*T_n((X-8)/8) where T_n is the Chebyshev polynomial.
D = [[2], [-8, 1]]
for n in range(2, 9):
    D.append(add(mul([-8, 1], D[-1]), mul([-16], D[-2])))
C = [add(d, [3]) for d in D]
m = [1, 5, 45, 485, 5725, 71525, 929805+5*48]
assert [expect(C[n], m) for n in range(1, 7)] == [0, 0, 0, 0, 80, 240]

r = Q("5.110172")
t = Q("0.23487")
f = [Q("3.7765"), -Q(54887431, 9000000), 1]
Y = add(C[8], mul([Q(1, 9)], [25, -1], [t, 1], H(r), f, f))
assert Y[7:] == [0, 0] and Y[6] > 0
high = expect(Y[:7], m)
low = high - 60*Y[6]
assert high < Q("4959.7563") < 4960 and low < 0
print("r", r, "upper expectations at J=48 and 36", high, low)

# A feasible scalar measure at 5.110174.
R = Q("5.110174")
for n, j in [(7, 5824), (8, 992)]:
    assert C[n][-1] == 1
    m.append(5*j-expect(C[n][:-1], m))
xs = list(map(Q, ["0", "0.6962", "0.701", "1.0275", "5.3969", "5.4017",
                  "11.5187464", "15.5189154", "24.9999999"]))
ws = []
for x in xs:
    assert 0 <= x < 25 and ev(H(R), x) >= 0
    p = mul(*[[-y, 1] for y in xs if y != x])
    w = expect(p, m)/ev(p, x)
    assert w > 0
    ws.append(w)
for i, v in enumerate(m):
    assert sum(w*x**i for w, x in zip(ws, xs)) == v

# All n >= 9. On [0,16], D_n/4^n >= -2, above 16 it is
# a^n + a^(-n) with a > 1 and a + 1/a = (X-8)/4.
a = Q("3.99")
assert a + 1/a < (xs[-1]-8)/4
assert ws[-1]*a**9 > 2
print("R", R, "positive weights", list(map(float, ws)))
for n in [9, 10]:
    D.append(add(mul([-8, 1], D[-1]), mul([-16], D[-2])))
    count = sum(w*(ev(D[n], x)+3) for w, x in zip(ws, xs))/5
    assert count.denominator > 1
    print("relaxed J", 2*n, float(count))
