# research/burnside-factors/Lines.py
"""codex-2127. Exact counts and free replays for Lines.md."""
from fractions import Fraction
from itertools import product

from RusFixed import free, inv, value

if not __debug__:
    raise RuntimeError("Enable assertions")


def support():
    # Up to change of basis and scaling, the first two independent
    # vectors in a rank-two triple are the unit vectors.
    field = range(5)
    counts = [sum(bool(x and y and (a*x + b*y) % 5)
                  for x, y in product(field, repeat=2))
              for a, b in product(field, repeat=2) if a or b]
    bound = min(Fraction(4, 5), Fraction(min(counts), 25), Fraction(4, 5)**3)
    assert bound == Fraction(12, 25)
    assert 5**3 * (1-bound)**8 < 1
    assert 25*5*5*3 == 1875 and 240000 == 16*15000
    assert 2*625*1874**15000 < 1875**15000
    print("minimum support", bound, "both union bounds pass")


def power(x, n):
    return x*n if n >= 0 else inv(x)*(-n)


def rep(n):
    return (n+2) % 5 - 2


def conj(x, t):
    return inv(t) + x + t


def comm(x, y):
    return inv(x) + conj(x, y)


def replay(x, expected):
    # All checks here require only the orders of the two marks.
    stack, factors = "", []
    for c in x + inv(expected):
        stack = free(stack + c)
        if stack.endswith(c*3):
            stack = stack[:-3]
            factors.append((stack, c, 5))
            stack += inv(c)*2
    assert not stack and value(factors) == free(x + inv(expected))


def events():
    p, q = "p", "q"
    y = conj(p, q)
    pairs = [("", ""), (p, q), (conj(p, p), conj(q, p))]
    count = 0
    for kind in [0, "*", 1, 2, 3, 4]:
        w = p if kind == 0 else p+inv(y) if kind == "*" else comm(p, power(y, rep(kind)))
        v = y if kind == 0 else conj(w, p)
        for label, expected in enumerate(["", w, v]):
            P, Q = pairs[min(label, 1) if kind == 0 else label]
            for t, j in product(range(5), repeat=2):
                if (j+t) % 5 != (int(label == 2) if kind == 0 else 0):
                    continue
                u = t if kind == 0 else (t+1) % 5

                def entry(e, s):
                    return conj(conj(power(P, rep(e)), power(Q, rep(j))),
                                power(Q, rep(s)))

                for a in range(5) if kind == 0 else [1]:
                    b = a-1 if kind == 0 else 1 if kind == "*" else kind
                    left, right = entry(a, t), entry(b, u)
                    word = left+inv(right) if kind in [0, "*"] else comm(left, right)
                    replay(word, expected)
                    count += 1
    print(count, "local outputs replayed")


if __name__ == "__main__":
    support()
    events()
