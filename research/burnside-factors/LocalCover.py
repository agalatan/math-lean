# research/burnside-factors/LocalCover.py
"""codex-2127. Check the mark changes in LocalCover §§1 and 4."""
from RusFixed import free, inv, value


def conjugate(x, t):
    return inv(t) + x + t


def comm(x, y):
    return x + y + inv(x) + inv(y)


def check(name, lhs, rhs, factors=()):
    if free(lhs + inv(rhs)) != value(factors):
        raise ValueError(name)
    print(name, len(factors), "fifths")


check("S1", "uVVu", conjugate("uuVV", "u"))
check("S2", "uuVVVVuu", conjugate(inv("uV"), "UU"),
      [("uu", "V", 5), ("uuv", "u", 5)])
check("P1", "c" + inv(conjugate("c", "D")), comm("c", "d"))
check("adjacent", "Ba", conjugate("aB", "a"))
