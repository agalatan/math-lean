# research/burnside-factors/LawTuples.py
"""codex-2127. Check the word identities in LawTuples §1."""
import re
from pathlib import Path

from Lines import comm, conj, inv, power, replay
from RusFixed import free, value

if not __debug__:
    raise RuntimeError("Enable assertions")


def cell(i, a="a"):
    g = power("b", -i) + a + power("b", 3*i)
    return g + a + "b" + inv(a) + "B" + inv(g)


def check():
    source = Path(__file__).resolve().parents[1]
    core = source / "burnside-5/Burnside5/Core/FortyTwo.lean"
    tester = re.search(r'def letters := "([xyXY]+)"', core.read_text())[1]
    grid = (source / "burnside-infinity/j2/README.md").read_text()
    target = re.search(r'(?m)^J2 +([abAB]+)$', grid)[1]
    assert len(tester) == len(target) == 42
    for letter in "xy":
        assert free("".join(c for c in tester if c.lower() == letter)) == ""

    cells = [cell(i) for i in range(5)]
    pentagon = "".join(cells)
    replay(pentagon, target)
    for i, p in enumerate(cells):
        pre, post = "".join(cells[:i]), "".join(cells[i+1:])

        def difference(v):
            return free(inv(pentagon) + pre + conj(p, v) + post)

        assert difference("v") == free(conj(comm(p, "v"), post))
        for h in range(5):
            shifted = power("b", h) + cells[(i+h) % 5] + power("b", -h)
            replay(cell(i, "a" + power("b", 3*h)), shifted)

    assert free(conj(comm("p", "v"), "P")) == free(inv(comm("P", "v")))
    replay(conj(cells[1], "a"), conj("abAB", "bbAba"))
    for d in range(1, 5):
        assert (d * pow(d, -1, 5)) % 5 == 1
        for k in range(5):
            cycle = "".join(cells[(k+j+1) % 5] for j in range(5))
            path = "".join(cells[(k+j+1) % 5] for j in range(5*d))
            assert path == cycle*d
            steps = pow(d, -1, 5)*d
            assert path[:len(cycle)*(steps//5) + len(cells[(k+1) % 5])] == (
                cycle*(steps//5) + cells[(k+1) % 5])
    subgroup()
    print("pentagon, 5 suffixes, 25 shears, 20 rotations, subgroup and cyclic tests OK")


def subgroup():
    def h(a, b):
        return b*2 + inv(a) + b + a

    # Derive b² a² in A for a and for the sheared mark a b^(-2).
    def in_a(a, b):
        e = a+b+inv(a)
        assert free(e+inv(a)+inv(e)+a) == free(e+inv(b))
        first = h(a+inv(b)*2, b)
        second = h(e+inv(a), inv(a))
        assert free(first) == free(conj(h(a, b), inv(b)*2))
        assert free(second) == free(conj(h(e, inv(a)), inv(a)))
        # The fifth power of the sheared mark is not a letter power.
        correction = [(inv(b)+inv(a)+b, inv(a), 5), ("", inv(b), 5)]
        expected = b*2 + h(a, b) + a*2
        assert free(second + inv(expected)) == value(correction)
        assert free(inv(first) + expected) == free(b*2 + a*2)
        return b*2 + a*2

    base = in_a("a", "b")
    changed = in_a("aBB", "b")
    q = "Aba"
    replay(inv(changed) + base, "bb" + q*2)
    replay(inv(h("a", "b")) + inv(changed) + base, q)
    replay((h("a", "b") + inv(q))*3, "b")
    replay(("BB" + base)*3, "a")


if __name__ == "__main__":
    check()
