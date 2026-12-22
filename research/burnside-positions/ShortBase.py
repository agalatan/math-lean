"""codex-8e3d, #487. Signed interpolation in C5 * C5 for ShortBase.md."""

from itertools import product
from UniformBase import inv, power, red

ROWS = """x xYYXX
x xxyyx
xy xyxYY
xyxx xyXYX
- XYYxyyXyyx
- Yx
xy xyxY
xyxy xyxyXy
x xYYxxyyx
- XyXYx
x XyXX
xyxx XXYxxyxx
xyxxYX xyyxYX
xyXYYxYX xyXYYxyX
xyxY xyxxY"""


def variants(w):
    # This acts on certificates, never on a group with marked generators.
    for a, b in [('x','y'), ('y','x')]:
        for i,j in product((-2,-1,1,2), repeat=2):
            u,v = power(a,i),power(b,j)
            t = red(w.translate(str.maketrans({'x':u, 'X':inv(u), 'y':v, 'Y':inv(v)})))
            yield t
            yield t[::-1]


def check_seed(S):
    assert len(S) == 18 and all(len(w) <= 3 for w in S)
    goal = {red("".join(w)) for w in product(["","x","y","X","Y"], repeat=3)}
    known = S.copy()
    while not goal <= known:
        count = len(known)
        for a,b in product(sorted(known),repeat=2):
            c = red(a+inv(b)+a)
            if a == b or c not in known:
                continue
            for w in (red(b+inv(a)+b), red(a+inv(b)+a+inv(b)+a)):
                if len(w)<=5:
                    known.add(w)
        assert len(known)>count
    return S


def small():
    S = check_seed({""} | set("X Y x Xy YX xY yX yx XXY XyX Xyx Yxx xYX xYx yXY yxY yxx".split()))
    T = check_seed({""} | set("x X y Y xy xY Xy XY yx yX Yx YX XYx xyX Yxy yXY XYX".split()))
    products = {red(a+inv(b)) for a,b in product(S,T)}
    print(len(S), len(T), "seeds,", len(products), "differences.")
    assert len(products) == 185
    rows = set()
    for a, b in product(sorted(products), repeat=2):
        if a == b:
            continue
        step = red(b+inv(a))
        if red(step+b) not in products:
            continue
        row = frozenset(red(power(step, i)+a) for i in range(-2, 3))
        if len(row) == 5 and row <= products:
            rows.add(row)
    assert len(rows) == 29
    # Delete one entry occurring in just one remaining row. Reverse the
    # deletions to recover all entries by the ordered fifth-power norm.
    while rows:
        pivot = next(w for w in sorted(products) if sum(w in row for row in rows) == 1)
        products.remove(pivot)
        rows = {r for r in rows if pivot not in r}
    assert len(products) == 156 and all(len(w) <= 6 for w in products)
    return sorted(products)


def verify():
    known = {red("".join(w)) for w in product(("", "x","xx","X","XX"), ("","y","yy","Y","YY"), ("","x","xx","X","XX"))}
    known |= {w.translate(str.maketrans("xXyY","yYxX")) for w in known}
    for line in ROWS.splitlines():
        a,b = line.split()
        a = "" if a == "-" else a
        step = red(b+inv(a))
        assert {a,b,red(inv(step)+a)} <= known
        for j in (2,-2):
            known.update(variants(red(power(step,j)+a)))
    assert "xyXY" in known
    print(len(ROWS.splitlines()), "three-position interpolations verified.")


def quadratic():
    # Right actions. Rows and columns use the following order starting at zero.
    basis = [""] + "x y xx xy yx yy xyx yxx yxy yyx xyxx xyxy yxyx yyxx yyxy yxyxx yyxyx".split()

    def shift(letter):
        return {(i, basis.index(w+letter)): 1 for i, w in enumerate(basis) if w+letter in basis}

    X, Y = shift('x'), shift('y')
    Y.update({(3, 7): 4, (3, 8): 4, (3, 12): 2, (3, 14): 3,
              (4, 9): 4, (4, 10): 4, (4, 12): 2, (4, 14): 3,
              (8, 13): 4, (8, 14): 4, (9, 15): 4,
              (11, 16): 1, (12, 17): 4, (14, 17): 4})

    def mult(A, B):
        C = {}
        for (i, j), c in A.items():
            for (k, l), d in B.items():
                if k == j:
                    C[i, l] = (C.get((i, l), 0)+c*d) % 5
        return {p: c for p, c in C.items() if c}

    assert len(basis) == 18 and max(map(len, basis)) == 5
    for E in (X, Y):
        assert all(len(basis[i]) < len(basis[j]) for i, j in E)
    for i, w in enumerate(basis):
        row = {(0, 0): 1}
        for c in w:
            row = mult(row, X if c == 'x' else Y)
        assert row == {(0, i): 1}
    for n in range(6):
        for factors in product((X, Y), repeat=n):
            D = {}
            for E in factors:
                Z = mult(D, E)
                for A in (D, E):
                    for p, c in A.items():
                        Z[p] = (Z.get(p, 0)+c) % 5
                D = Z
            assert not mult(mult(D, D), D)
    print("Cyclic dimension 18 and 63 cubic identities verified.")
    return X, Y, mult  # Reused in burnside-factors/Rectangles.py.


if __name__ == "__main__":
    verify()
    quadratic()
    import json, sys
    words = small()
    print("Both seeds fill radius three. 185 differences reduce to 156.")
    if "--words" in sys.argv:
        print(json.dumps(words))
