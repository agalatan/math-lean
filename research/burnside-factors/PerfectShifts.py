# research/burnside-factors/PerfectShifts.py
"""codex-2127. Replay three crossing identities in F(u,v)."""
from RusFixed import inv, peel, value, free

if not __debug__:
    raise RuntimeError("Enable assertions")


def power(s, i):
    return s*i if i >= 0 else inv(s)*(-i)


def conj(s, h):
    return inv(h) + s + h


def crossing(i):
    a, b = power("u", i), power("v", -i)
    p, q = a+b, b+a
    return p + q + inv(p) + inv(q)


def check(name, lhs, rhs):
    word = lhs + inv(rhs)
    factors, h, core = peel(word)
    if core:
        root = core[:len(core)//5]
        assert core == root*5
        factors = factors + [(h, root, 5)]
    assert all(n == 5 for _, _, n in factors)
    assert value(factors) == free(word)
    print(name, len(factors), "fifths")


x, y, z = crossing(1), crossing(2), inv(crossing(-1))
check("negative mark", z, conj(x, "uVVu"))
check("first product", inv(conj(y, "VV")), conj(x, "uu") + conj(z, "U"))
check("second product", z, conj(y, "VV") + conj(y, "vu"))
