"""codex-8e3d, #497. Centrality and class-two certificates for the six tests."""

from itertools import product

from Rectangles import GOAL, generates
from FourRuns import inv, power, red, row, sub


def close(words, limit, center=False):
    """Three positions. In the center test xyXY stabilizes the left operand."""
    while True:
        before = len(words)
        if center:
            for a in sorted(words):
                for c in ["xyXY", "yxYX"]:
                    w = red(a+c)
                    if len(w) <= limit:
                        words.add(w)
        for a,b in product(sorted(words), repeat=2):
            c = red(a+inv(b)+a)
            if a != b and c in words:
                words.update(w for w in row(a,b,c) if len(w) <= limit)
            if GOAL <= words:
                return words
        if before == len(words):
            return words


def start(extra):
    words = {"", "x", "y", "xy", "xY", "Xy", extra}
    return close(words | {inv(w) for w in words}, 4)


def central(extra):
    # Normalize s = X and t = y. The words in the centrality check
    # are not assumed closed under inversion.
    good = {sub(w, "X", "y") for w in start(extra)}
    corners = [("x","y",""), ("XX","y","x"), ("x","YY","y"),
               ("XX","YY","xy"), ("XX","YY","yx")]
    axial = [power(i,j) for i in "xy" for j in range(5)]
    known = set()
    for a,b,c in corners:
        known.update(red(w+inv(c)) for w in axial)
        left = {red(w+a) for w in good}
        right = {red(w+b) for w in good}
        known.update(red(w+inv(c)) for w in left & right)
    assert GOAL <= close(known, 5, True), extra
    print("Centrality proved for extra word", extra)


def check(extra, lines):
    known = start(extra)
    modulo_center = known.copy()
    for a,b,w in lines:
        assert generates(a,b)
        assert w in ("xyx", "xYx", "xyX")
        assert {a,b,red(a+b),red(a+inv(b)),red(inv(a)+b),sub(w,a,b)} <= known
        for i,j in product(range(5), repeat=2):
            t = red(power(a,i)+power(b,j))
            if len(t) <= 5:
                modulo_center.update((t,inv(t)))
    assert GOAL <= close(modulo_center, 5), extra
    print("Abelian modulo the center for extra word", extra)


if __name__ == "__main__":
    for w in ("xyx", "xYx", "xyX"):
        central(w)
    check("xyx", [("X","xy","xyx"), ("Y","X","xyx"), ("y","YX","xyx")])
    check("xYx", [("Y","X","xYx"), ("Y","yX","xyX"), ("x","Xy","xyX")])
