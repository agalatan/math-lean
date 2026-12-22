"""codex-8e3d, #484. Interpolation certificate for UniformBase.md."""

from itertools import product


def inv(word):
    return word[::-1].swapcase()


def red(word):
    result = ""
    for c in word:
        if result.endswith(c.swapcase()):
            result = result[:-1]
        elif result.endswith(c+c):
            result = result[:-2] + (c+c).swapcase()
        else:
            result += c
    return result


def power(word, n):
    return word*n if n >= 0 else inv(word)*(-n)


def prove():
    rows = [
        ("YX", "YXy", "YXY", -1, "YXYY", -2),
        ("xY", "YY", "YXYY", 2, "xyxY", -1),
        ("X", "YxyX", "YXyX", -1, "YXXyX", -2),
        ("YXX", "YXY", "YXXyX", -1, "YXYxY", 2),
        ("xxY", "YxY", "YXYxY", 2, "xyxxY", -1),
        ("x", "xyxY", "xyxxY", 2, "xyXY", -1),
    ]
    I = {red("".join(w)) for length in range(5)
         for w in product("xXyY", repeat=length)
         if length <= 3 or w[-1] in "xX"}
    assert all(len(red(w+power("x", j))) <= 5 for w in I for j in range(-2,3))
    known = I.copy()
    for a,b,c,i,d,j in rows:
        assert {a,b,c} <= known
        assert len({0,1,i%5,j%5}) == 4
        step = red(b+inv(a))
        assert red(power(step,i)+a) == c
        assert red(power(step,j)+a) == d
        known.add(d)
    for x,y in product("xX","yY"):
        known.add("xyXY".translate(str.maketrans("xyXY", x+y+inv(x)+inv(y))))
    for x,y in [("xX","yY"),("yY","xX")]:
        for a,b,c,d in product(x,y,x,y):
            assert a==c or b==d or a+b+c+d in known
    print("Six interpolations and both orientations checked.")


if __name__ == "__main__":
    prove()
