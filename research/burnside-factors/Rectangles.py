"""codex-8e3d, #490. Interpolation and rectangle certificates in C5 * C5."""

from itertools import product
from pathlib import Path
import sys

from FourRuns import expand, inv, power, red, row, sub

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "burnside-positions"))
from ShortBase import quadratic

GOAL = {red("".join(w)) for w in product(["", "x", "y", "X", "Y"], repeat=3)}


def verify_square():
    corner = ["", "x", "y", "xy", "yx"]
    good = {red(a+inv(b)) for a, b in product(corner, repeat=2)}
    while not GOAL <= good:
        before = len(good)
        for a in sorted(good):
            good.add(inv(a))
            for c in ["xyXY", "yxYX"]:
                good.update(w for w in [red(c+a), red(a+c)] if len(w) <= 4)
        for a, b in product(sorted(good), repeat=2):
            c = red(a+inv(b)+a)
            if a != b and c in good:
                good.update(w for w in row(a,b,c) if len(w) <= 4)
        assert len(good) > before
    print("Commuting square verified through radius three.")


def generates(s,t):
    # One step is a power of one mark. The other has exactly one run
    # of the other mark, which can therefore also be recovered.
    for a,b in [(s,t),(t,s)]:
        for i,j in [("x","y"),("y","x")]:
            if 1 <= len(a) <= 2 and a.lower() == i*len(a):
                w = b.lower().strip(i)
                if 1 <= len(w) <= 2 and w == j*len(w):
                    return True
    return False


def check(words, proof, symmetry="none"):
    good = {""}

    def add(ws):
        known = set(ws)
        if symmetry == "invert":
            known.update([sub(w, 'X', 'y') for w in known])
        if symmetry == "shear":
            known = expand(known)
        good.update(known)
        good.update(inv(w) for w in known)

    add(words.split())
    for line in proof.splitlines():
        op, *w = line.replace("-","0").split()
        w = [a if a!="0" else "" for a in w]
        assert set(w) <= good, (line, set(w)-good)
        if op == "R":
            add(row(*w))
        else:
            assert op == "S"
            s,t = w
            assert generates(s,t), (s,t)
            assert {red(s+t),red(s+inv(t)),red(inv(s)+t)} <= good, line
            add(red(power(s,i)+power(t,j)) for i,j in product(range(5),repeat=2))
    if symmetry == "shear":
        assert set("x y xy xY Xy xyx".split()) <= good
    else:
        assert GOAL <= good, GOAL-good
    print("Verified", words)


def run():
    verify_square()
    check("x y xy xY Xy xyx", """R - X x
S x y
R - Y y
R Y YX Yx
R X YX yX
S YX x
S yX X
R X XYX y
S XY y
S yx X
S xy Y""")
    check("x y xy xyx", """R - X x
R Y YX Yx
S YX x
S Xyx XX
R - Y y
S xyxx xx
R X XyX Y
S XY y
S xy Y""", "invert")

    check("x y xY", "S x y", "shear")
    limits()


def limits():
    X, Y, mult = quadratic()

    def project(row):
        return [row.get((0,i),0) for i in range(11)] + [
            (row.get((0,12),0)+row.get((0,13),0)) % 5
        ]

    # Three quadratic coefficients for each of the two squared differences.
    pairs = [[(X,X)], [(X,Y),(Y,X)], [(Y,Y)]]
    for first, second in product(pairs, repeat=2):
        terms = [project(mult(mult(a,b),mult(c,d)))
                 for (a,b),(c,d) in product(first,second)]
        assert all(sum(col) % 5 == 0 for col in zip(*terms))
    def point(w):
        row = {(0,0):1}
        for c in w:
            M = X if c.lower()=="x" else Y
            for _ in range(1 if c.islower() else 4):
                z = mult(row,M)
                for k,v in z.items():
                    row[k] = (row.get(k,0)+v)%5
        return project(row)

    def rank(rows):
        p = {}
        for r in rows:
            for j in range(len(r)):
                if not r[j]:
                    continue
                if j not in p:
                    p[j]=[z*pow(r[j],-1,5)%5 for z in r]
                    break
                r=[(a-r[j]*b)%5 for a,b in zip(r,p[j])]
        return len(p)

    def iota(w):
        return sub(w, "X", "y")

    def tau(w):
        return sub(w, "Yxy", "Y")

    def sigma(w):
        return sub(w, "x", "xy")

    s, t, r = "xYxy", "Yxyx", "xYXYXyXyxyxY"
    P = sub(inv(r)[:6],s,t)
    h = sub(r,s,t)
    assert h == red("xYxyXYXXyXXYXXyXYxyxYXyXYxyxxYxxyxxYxyXYXy")

    def mu(w):
        return red(P+iota(w)+inv(P))

    assert mu(h) == inv(h) and sigma(h) == h and tau(h) == inv(h)

    v, w = "Yxy", "YYxyy"
    C = red("XX"+v+v+inv(w)+"xxx")
    literal = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB"
    z = literal.translate(str.maketrans("aAbB","yYxX"))
    a = red("xyy"+inv(v)*2+"xx")
    h = red(inv(a)+z+a)

    def eta(w):
        return red(C+sub(w,"x","XXy")+inv(C))

    assert iota(h) == inv(h) and eta(h) == h
    assert rank([point(w) for w in GOAL]) == 12
    for ops, dim in [([inv],7), ([inv,iota],5), ([inv,tau,sigma],4),
                     ([inv,tau,sigma,mu],3), ([inv,iota,eta],3)]:
        rows = [[(a-b)%5 for a,b in zip(point(w),point(f(w)))]
                for f in ops for w in sorted(GOAL)]
        assert rank(rows) == 12-dim
        if dim == 3:
            assert rank(rows+[point(w) for w in ["","x","y"]]) == 12
        print("Quotient dimension", dim, "for", [f.__name__ for f in ops])


if __name__ == "__main__":
    run()
