"""Short word checks in NielsenCost §1. codex-8e3d, #395."""
from pathlib import Path
import re


def inv(w):
    return w[::-1].swapcase()


def red(w, order5=False):
    """Free reduction, optionally imposing a^5 = b^5 = 1."""
    out = ""
    for c in w:
        assert c in "abAB"
        if out.endswith(inv(c)):
            out = out[:-1]
        elif order5 and out.endswith(c * 2):
            out = out[:-2] + inv(c) * 2
        else:
            out += c
    return out


def sub(w, x, y):
    images = dict(a=x, A=inv(x), b=y, B=inv(y))
    return red("".join(images[c] for c in w))


def shear(w, j):
    """Coefficient of s^j w s^(-j), with a^s = ab."""
    return sub(w, "a" + "B" * (j % 5), "b")


def pentagon():
    cpp = Path(__file__).with_name("PrimitivePrefix.cpp").read_text()
    u = re.search(r'const string J1 = "([abAB]+)"', cpp)[1]
    U = "aba"
    D = inv(U) * 2 + inv("ba")
    T = red(inv(U) + inv(D) + U + D)
    eta = ("aaab", "BAABAAA")
    assert [sub(w, *eta) for w in (U, D)] == ["a", "b"]
    assert [sub(w, U, D) for w in eta] == ["a", "b"]
    assert sub("abAB", *eta) == "aBAb"
    assert sub(D + T, *eta) == "bABab"

    # Coefficients of r,c,n before the common final s.
    r, c, n = "abAB", "AABaaB", "ABaB"
    assert shear(r, 1) == r
    assert red(inv(U) + r + shear(U, 1)) == c
    assert red(r + inv(c), True) == red(U * 3 + inv("ba"), True)
    assert red(n + inv(c)) == T
    assert red(c + shear(n, 1), True) == red(n + shear(c, 1), True)
    power = "".join(shear(r + shear(n, 1), 2*j) for j in range(5))
    assert red(power, True) == red("A" + u + "a", True)

    # cr (rc)^-1, rotated and reduced by two primitive fifth powers.
    w = red(c + shear(r, 1) + inv(r + shear(c, 1)))
    v = "bAbAbAbaBaaBAAABaaBa"
    assert len(v) == len(w) and v in w * 2
    v = red(inv("aBa") * 5 + inv("bA") * 5 + v)
    while len(v) >= 2 and v[0] == inv(v[-1]):
        v = v[1:-1]
    assert v == "AAAAA"
    print("Primitive pentagon identities and both basis changes checked")


if __name__ == "__main__":
    pentagon()
