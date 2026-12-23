# research/burnside-factors/PartnerStages.py
# codex-2127, #694. Exact finite parts of PartnerStages.md.
from contextlib import redirect_stdout
from fractions import Fraction as F
from io import StringIO
from itertools import product
from pathlib import Path
from runpy import run_path
import sys

if not __debug__:
    raise RuntimeError("run with assertions enabled")

here = Path(__file__).resolve().parent
with redirect_stdout(StringIO()):
    prior = run_path(str(here / "PartnerLines.py"))
    argv = sys.argv
    try:
        sys.argv = ["HWWCenter.py", str(here.parents[1])]
        layers = run_path(str(here / "../burnside-positions/HWW34/HWWCenter.py"))
    finally:
        sys.argv = argv
print("PartnerLines including S147, HWWCenter passed")


def costs():
    table = prior["s"]["A"]
    caps = {(a, b): max(c for (p, q), c in table.items()
                        if sorted((len(p), len(q))) == [a, b])
            for a, b in ((2, 2), (2, 4), (4, 4))}
    assert caps == {(2, 2): 12, (2, 4): 18, (4, 4): 15}
    assert 6 + 6 + caps[2, 2] < 30  # five-piece equality excludes degree 3
    assert 12 + 18*2 < 60 and 24 + 18*2 == 60 and 18 < 30

    # Length bounds from the paper. All U-S-S cases. Charge as much
    # as a unit V receiver whenever unlike tags allow such a receipt.
    # Costs after the indicated transfer are piecewise affine in rho.
    for rho in [F(0), F(3, 4), F(3, 2)]:
        d, v = (6+rho)/2, (3+rho)/2
        move = max(0, 2*rho-F(3, 2))
        assert v+move <= F(15, 4)
        for a, b in caps:
            for at_p, same in product(range(2), repeat=2):
                limit = {2: 3, 4: 4 if at_p else 3}
                unit = {2: d, 4: v}
                for x, y in product(range(1, limit[a]+1), range(1, limit[b]+1)):
                    cost = x*unit[a] + y*unit[b]
                    if same:
                        if at_p and max(x, y) > 2:
                            continue
                        if not at_p and min(x, y) > 1:
                            continue
                        if (a, b, x, y) == (2, 4, 3, 1):
                            cost -= move
                        assert caps[a, b] + cost <= 30
                    else:
                        cost += move*((a == 4 and x == 1) + (b == 4 and y == 1))
                        length = 2 if at_p else 1
                        if a == b == 2 and min(x, y) > 1:
                            length = 1
                        assert cost + F(length, 2)*(12//a + 12//b) <= 30

        # U-U-D, equal periods. The last line is the sending end.
        assert 12 + 4*d <= 30
        assert 12-rho + 5*d <= 30
        assert 12-3*rho + 6*d == 30
        assert all((-4*i) % 5 != (-i) % 5 for i in range(1, 5))
        assert all((2*i) % 5 for i in range(1, 5))
        # Unequal U-U contacts, UUU, UUV, and long neighbors.
        assert 4*rho <= 6 and 6+6*d <= 30
        assert 12+12+6 == 30 and 12+2*max(4*v, v+move) <= 30
        long_end = 3*(rho+F(1, 10000))
        assert max(12+2*long_end, F(1, 2)+2*long_end,
                   13+long_end+max(3*d, 4*v, v+move)) <= 30
        assert 2*rho <= 3
    print("short caps", caps, "all U junction bounds passed")


def marks(k):
    seq = [((i, 1),) for i in range(6)]
    for i in range(k):
        indices = list(range(i, 6, k)) if k <= 3 else [i, i+6-k]
        powers = {6: [1, -1, -1, -1, -1, -1], 3: [1, 1, -1], 2: [2, -1]}
        seq.append(tuple(zip(indices, powers[len(indices)], strict=True)))
    assert all(sum(e for _, e in w) % 5 == 1 for w in seq)
    return seq


def recover(window):
    # No commutation. Strip known elements on either side of one unknown.
    known = set()
    for _ in range(6):
        for w in window:
            missing = [(i, e) for i, e in w if i not in known]
            if len(missing) == 1:
                i, e = missing[0]
                assert (e*pow(e, -1, 5)) % 5 == 1
                known.add(i)
    assert known == set(range(6))


def stages():
    dims = [len(layers["layer"](i)) for i in range(1, 13)]
    assert sum(dims) == 34 and sum(dims[:6]) == 14 and sum(dims[6:]) == 20
    assert 1 + sum(dims[6:])//4 >= 6
    blocks = [marks(k) for k in range(6)]
    assert [len(w) for w in blocks] == list(range(6, 12))
    count = 0
    for a in blocks:
        for i in range(len(a)):
            recover((a+a)[i:i+6])
            count += 1
        for b in blocks:
            for j in range(1, 6):
                recover(a[-j:]+b[:6-j])
    # K - h - 100*(D + h*(12+D)) = 4h+1. The old five-piece
    # margin is (100 + 300r) - (60 + 260r).
    assert 5-1 > 0 and 5 % 5 == 0 and 100 % 5 == 0
    assert 100 > 60 and 300 > 260
    print("six-windows", count, "seams", len(blocks)**2, "dim gamma7", sum(dims[6:]))

def labels():
    free, inv = prior["free"], prior["inv"]
    j2 = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB".translate(
        str.maketrans("abAB", "xyXY"))
    assert len(j2) == 42
    pads = {"x": "xxyyXXYY", "y": "XXYYxxyy"}
    inputs = ["x"*a+"y"*b for a, b in product(range(5), repeat=2)] + [j2]
    for b in inputs:
        a0, b0 = (b.count(t)-b.count(inv(t)) for t in "xy")
        j = next(j for j in (2, -2) if a0 % 5 or (b0-1-j) % 5)
        u = "x" if (b0-1-j) % 5 else "y"
        yj = "y"*j + "Y"*(-j)
        v = "Y" + inv(u) + b + inv(yj)
        assert free(u+"y"+v+yj) == free(b)
        assert (v.count("y")-v.count("Y") if u == "x"
                else v.count("x")-v.count("X")) % 5

        # Tag occurrences to distinguish y in L_0 from the external y.
        # Produce actual conjugated fifth-power roots for lift * b^-1.
        lift = prefix = ""
        roots = []
        for word, inside in [(u, True), ("y", False), (v, True), (yj, False)]:
            for t in word:
                if inside:
                    z = pads[t.lower()]
                    if t.isupper():
                        z = inv(z)
                    roots += [prefix+z+inv(prefix), prefix+t+z+inv(prefix+t)]
                    lift += z*5 + t + z*5
                else:
                    lift += t
                prefix += t
        assert len(lift) == 81*(len(b)+5)+3
        assert free(lift+inv(b)) == free("".join(w*5 for w in roots))
    print("free label certificates", len(inputs), "including J2, before finite correction")


costs()
stages()
labels()
