# research/burnside-factors/PartnerLines.py
# codex-2127, #688. Two choices of padding and the ordinary labels.
from itertools import product
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("run with assertions enabled")

s = run_path(str(Path(__file__).parent / "../burnside-5/code/shear/adian-joint-turns.py"))
assert len(s["P"]) == 80 and max(s["A"].values()) == 18


def inv(w):
    return w[::-1].swapcase()


def free(w):
    out = []
    for c in w:
        if out and out[-1] == c.swapcase():
            out.pop()
        else:
            out.append(c)
    return "".join(out)


def identities():
    # The differences are literal fifth powers in the free group.
    for u in "au":
        z = u*2+"A"
        assert free((z+"a")*3 + inv(u)) == u*5
    for v in "bv":
        z = "b"+inv(v)*2
        assert free(("B"+z)*3 + v) == inv(v)*5
    # Compare constant and linear coefficients separately.
    assert 10001 % 5 == 1 and 30000 % 5 == 0
    assert 10001 >= 100*60 and 30000 >= 100*130*2
    assert 400 >= 5*60 and 1300 >= 5*130*2
    assert 2*(16*100+10) <= 100*100


def turns(letters, variable):
    # Compress pads to four copies to test changes at both ends.
    pairs = []
    w = ""
    for i, z in enumerate(letters):
        nxt = letters[(i+1) % len(letters)]
        x = z if variable and z.islower() else "a"
        y = inv(nxt) if variable and nxt.isupper() else "b"
        pairs.append((x, y))
        sep = z if variable else (z*2+"A" if z.islower() else "b"+z*2)
        w += sep + (x+y+inv(x)+inv(y))*4
    if letters[0].isupper():
        m = 1 if variable else 3
        w = w[m:]+w[:m]
    runs = []
    for z in free(w):
        if runs and z == runs[-1][0]:
            runs[-1] += z
        else:
            runs.append(z)
    assert [z.islower() for z in runs] == [True, True, False, False]*(4*len(letters))
    assert all(len(z) in (1, 2) for z in runs)
    assert all(z[0].lower() in ("au" if i%2 == 0 else "bv")
               for i, z in enumerate(runs))
    changes = [i for i, z in enumerate(runs) if len(z) == 2]
    assert len(changes) == len(letters)
    assert all(15 <= j-i <= 17 for i, j in
               zip(changes, changes[1:]+[changes[0]+len(runs)]))
    lines = [z[0].lower() for z in runs]
    switches = sum(x != y for x, y in zip(lines, lines[2:]+lines[:2]))
    if variable:
        assert switches == sum((a != c)+(b != d) for (a, b), (c, d)
                               in zip(pairs, pairs[1:]+pairs[:1]))
    else:
        assert switches <= 2*sum(z in "uV" for z in letters)
    return switches


def geometry():
    n = 0
    for i in range(1, 5):
        for row in product("auBV", repeat=i):
            turns("".join(row), False)
            assert turns("".join(z*3 for z in row), True) <= 2*i
            n += 1
    print("separator patterns per version", n)
    # The current lines all agree or all differ. Use twice the costs.
    peaks = {}
    for same in (True, False):
        for opposite in product(range(3), repeat=3):
            if same and len(set(opposite)) == 1:
                continue
            for rate in product((6, 3), repeat=3):  # 3 also dominates a long side
                charge = 0
                for i in range(3):
                    if opposite[i-1] != opposite[i]:
                        charge += rate[i-1]+rate[i]
                    elif same:
                        charge += 36
                    else:
                        charge += 2*(rate[i-1]+rate[i])
                if not same and rate == (6, 6, 6) and len(set(opposite)) == 1:
                    # Three length-two arms would have inverse neighbors cyclically.
                    assert not any(a+b == b+c == c+a == 5
                                   for a, b, c in product(range(1, 5), repeat=3))
                    charge -= 12
                assert charge <= 60
                peaks[same] = max(charge, peaks.get(same, 0))
    assert peaks == {False: 60, True: 60}
    for d in (3, 4):
        assert 12+18*(d-2) <= 30*(d-2)
        for l in range(2, d+1):
            j = d-l
            for r in (range(1, min(l, j)+1) if j else [0]):
                assert 36*(j-r)+(l-r)+52*r <= 60*(d-2)
    assert 24+18*2 <= 60 and 18*5 <= 30*3
    assert 4*12 < 60 == 5*12
    print("mixed trivalent maxima", peaks[False]//2, peaks[True]//2)


def basis():
    # S123 ordered basis and the twelve extra words of S147.
    w = s["words"]
    assert w[3][27:] == w[6][27:] == w[0][27:]
    B = [free(w[i]+inv(w[0])) for i in (3, 6)] + w[:3] + w[9:]
    assert len(B) == 17 and max(map(len, B)) == 70
    af = B[2]
    assert len(af) == 54 and af.islower()
    # Freely replay each diagonal substitution via conjugated fifth powers.
    t = "XXYYxxyy"
    q = t*5+"y"+t*5
    assert len(q) == 81 and free(q+"Y") == free(t*5+("y"+t+"Y")*5)
    for v in B+list(map(inv, B)):
        roots = []
        prefix = lift = ""
        for z in v:
            if z.lower() == "x":
                delta = [t, "y"+t+"Y"]
                if z == "X":
                    delta = ["Y"+inv(r)+"y" for r in reversed(delta)]
                roots.extend(prefix+r+inv(prefix) for r in delta)
            prefix += "y" if z.islower() else "Y"
            lift += dict(x=q, X=inv(q), y="y", Y="Y")[z]
        assert free(lift+inv(prefix)) == free("".join(r*5 for r in roots))
    assert all(sum((d+4*j-e)%5 == 0 for j in range(5)) == 1
               for e, d in product(range(5), repeat=2))
    print("basis size, max length, diagonal correction length", len(B), 70, len(af))


identities()
geometry()
basis()
