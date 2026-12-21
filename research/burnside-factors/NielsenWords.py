"""Short word checks in NielsenCost §1, BlockNorm and ReflectionStep. codex-8e3d, #395."""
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

    # A second b^-1 between r and n leads to the other pentagon.
    x = re.search(r'const string J2 = "([abAB]+)"', cpp)[1]
    power = "".join(shear(r + "B" + shear(n, 1), 2*j) for j in range(5))
    assert red(power, True) == red("A" + x + "a", True)

    # In the (U,D) alphabet, written a,b here, c acts on the left
    # by a -> B a. The substitution eta converts the original marks.
    X, Y, Z = "b", "Aba", "AAbaa"
    assert red(sub("B", *eta), True) == Z + X
    assert sub(T, *eta) == inv(Y) + X
    def move(w):
        return sub(w, "Ba", "b")
    assert move(X) == X and move(Y) == Y
    assert move(Z) == red(Y + Z + inv(Y))
    # Compare q^-1 using the step-two norm of the primitive word bAA.
    row = ["A"*i + "b" + "a"*i for i in range(5)]
    norm = "".join(row[i] for i in (0,2,4,1,3))
    assert red(norm, True) == red("bAA"*5, True)
    q_inv = sub(inv("abAb"), *eta)
    assert red(q_inv, True) == red(Z + X + Z + row[4], True)
    cut = red(Z + inv(row[3]) + inv(Y), True)
    assert red(q_inv + inv(cut), True) == red(Z + norm + inv(Z), True)
    assert red(inv(Y+"A") + cut + Y+"A", True) == red(inv(X)+Y+inv(Z), True)
    assert red(sub("aaba", *eta), True) == red(eta[0] + X + inv(Y+"A"), True)
    # Literal and repeated inputs in D, using only the two mark powers.
    def product(p, q, z):
        return red("".join(q*j + z + inv(q)*(j+1) + inv(p)
                           for j in (0, 3, 1, 4, 2)), True)

    def conj(w, g):
        return red(inv(g) + w + g, True)

    def comm(w, g):
        return red(inv(w) + conj(w, g), True)

    assert product("b", "abA", "aabAA") == x
    c = comm("a", "B")
    assert conj(product("a", "b", "a"), "aBB") == comm(c, conj(c, "b"))
    # Compare against the targetText of the 50-letter bridge.
    targets = Path(__file__).parent.parent / "burnside-pentagon/targets.mjs"
    target = re.search(r'"targetText": "([xyXY]+)"', targets.read_text())[1]
    target = target.translate(str.maketrans("xyXY", "baBA"))
    special = product("b", conj("b", "Aba"), "b")
    while len(special) >= 2 and special[0] == inv(special[-1]):
        special = special[1:-1]
    assert len(special) == 50 and special == target[8:] + target[:8]
    print("Literal J2, repeated input and 50-letter bridge checked")
    print("Second pentagon and the conjugator of the four-letter root checked")

    # ReflectionStep. Epsilon inverts a shifted copy of J2.
    T = conj("b", "a")
    X, Y = "b", conj("b", T)
    def eps(w):
        return conj(sub(w, "a", "B"), T)

    h = "baBBabb"
    assert red(sub(inv(h) + x + h, "a", "B"), True) == conj(inv(x), h)
    z = conj(x, h + T * 3)
    p, q = comm(X, inv(Y)), red(Y + X, True)
    P, Q = conj(p, q), conj(inv(p), inv(q))
    d, v = comm(P, Q), red(inv(P) + Q, True)
    assert (eps(X), eps(Y), eps(z)) == (inv(Y), inv(X), inv(z))
    assert (eps(P), eps(Q), eps(d), eps(v)) == (Q, P, inv(d), inv(v))
    # Keep integer indices here. Only in exponent five is v^5 = 1 automatic.
    def position(i):
        power = v * i if i >= 0 else inv(v) * (-i)
        return conj(d, inv(P + power))

    for i in range(5):
        assert eps(position(i)) == inv(position(1-i))
    w = red(conj(z, P) + d, True)
    while len(w) >= 2 and w[0].lower() == w[-1].lower():
        w = red(w[1:] + w[0], True)
    assert len(w) == 134
    print("Reflection and five positions checked, comparison length", len(w))

    # Short reflection. Check the Lean spelling against the shared literal.
    source = Path(__file__).with_name("ReflectionStep.lean").read_text()
    literal = source.split("def literal (", 1)[1].split("let B := b⁻¹", 1)[1].split("theorem", 1)[0]
    assert re.sub(r"[\s*]", "", literal) == x
    v, w = "Aba", "AAbaa"

    def block(t):
        return t + inv(w) + inv(t) + "b" + v * 2

    S = conj(x, "baa")
    assert red("".join(block(t) for t in ("", v*2, inv(v), v, inv(v)*2)), True) == S
    r = red(v + inv(conj(v, w)), True)
    q = conj(r, v)
    m = red(conj(r, inv(v)) + inv(r), True)
    U = comm(comm(r, q), r)
    X = comm(comm(r, m), r)

    def reflection(y):
        return conj(sub(y, "BBa", "B"), v*2 + w)

    assert [reflection(y) for y in (r, q, S)] == [q, r, inv(S)]
    assert reflection(U) == conj(X, r+v)
    test = red(inv(U) + S, True)
    while len(test) >= 2 and test[0].lower() == test[-1].lower():
        test = red(test[1:] + test[0], True)
    assert len(test) == 94
    print("Short reflection, literal Lean word and comparison length", len(test))

if __name__ == "__main__":
    pentagon()
