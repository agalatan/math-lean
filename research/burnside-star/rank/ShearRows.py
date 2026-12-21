"""codex-8e3d · #252. Spellings for ShearRows, separate from the paper proof."""
from pathlib import Path
import re

from StarReflect import inv, red, J2
from StarFamily import cycle
from NielsenOrbit import sub

if not __debug__:
    raise RuntimeError("Enable assertions")


def substitute(s, *images):
    pairs = dict(zip("yzu", images, strict=True))
    pairs.update({letter.upper(): inv(value) for letter, value in list(pairs.items())})
    return red("".join(pairs[letter] for letter in s))


def power(s, k):
    return red(s * k if k >= 0 else inv(s) * (-k))


def T(s):
    return substitute(s, "y", "yzY", "yzuZY")


def R(s):
    return red("yyy" + T(s.swapcase()) + "YYY")


def mark(i):
    return red(power("y", i)+power("z", i)+"U"+power("z", 2-i)+power("y", -i-1))


def star():
    # The five marks and their two symmetries in C5 * C5 * C5.
    for i in range(5):
        assert T(mark(i)) == mark(i+1)
        assert R(mark(i)) == inv(mark(3-i))
        assert R(T(R(mark(i)))) == mark(i-1)
    c = red(mark(3)+power(mark(4), -2)+mark(0))
    assert R(c) == inv(c)
    z1 = "yyzYY"
    assert R(z1) == inv(z1)
    l = red(z1+"y")
    s = red(inv(z1)+"Y")
    assert R(l) == s and R(s) == l
    assert red(l+inv(s)) == red(z1+"yy"+z1)
    assert T(l) == red("y"+l+"Y")
    assert T(s) == red("y"+s+"Y")

    def vector(start):
        v = [0]*5
        for i,k in ((3,1), (4,-2), (0,1)):
            v[(start+i) % 5] += k
        return [(x-v[4]) % 5 for x in v[:4]]

    b0, c0 = [1,2,3,4], [1,1,0,3]
    assert vector(0) == [(-a-b) % 5 for a,b in zip(b0,c0)]
    assert vector(1) == [(a-b) % 5 for a,b in zip(vector(0),b0)]
    print("Five marks, reflection, exchanged factors and exterior coordinates pass.")


def target(name):
    path = Path(__file__).resolve().parents[2]/"burnside-5"/"Burnside5"/"Core"/(name+".lean")
    word = re.search(r'def letters := "([xyXY]+)"', path.read_text()).group(1)
    assert len(word) == 42
    return word.translate(str.maketrans("xyXY", "abAB"))


def rot(w, k):
    return w[k:]+w[:k]


def directions():
    plus = rot(target("FortyTwo"), 5)
    minus = rot(inv(target("SecondFortyTwo")), 34)
    assert plus == "aabAABaabABAbaBabABAbaaBAAbaaBAbABabaBAbAB"
    assert minus == "aabaBAbABabaBAbAABAAbAABAbaBabABAbaBaabaaB"
    assert J2 == "aabABABaBBabAbABababABBABaBabAABabbabAbbAB"
    assert sub(plus, "a", "B") == rot(plus, 21)
    assert inv(sub(J2, "a", "B")) == rot(J2, 31)
    assert inv(sub(plus, "A", "B")) == rot(plus, 29)
    assert sub(minus, "A", "B") == rot(minus, 21)
    assert cycle(sub(plus, "a", "ab")) == cycle(plus)
    assert cycle(sub(J2, "ab", "b")) == cycle(J2)
    print("Literal 42-letter targets, two shears and four signed rotations pass.")


if __name__ == "__main__":
    star()
    directions()
