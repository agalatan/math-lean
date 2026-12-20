"""Verify both shear decompositions and the counterexample to the row inference."""
from functools import reduce

J1 = "aabAABaBBabAbbABababABABaBabAbABabbabABBAB"
J2 = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB"


def normal(word):
    # Normal form in Z(a) * C5(b).
    out = []
    for c in word:
        if out and out[-1] == c.swapcase():
            out.pop()
        elif c in "bB" and out[-2:] == [c, c]:
            out[-2:] = [c.swapcase()] * 2
        else:
            out.append(c)
    return "".join(out)


def sigma(word, k):
    images = {"a": "a" + "B"*(k % 5), "A": "b"*(k % 5) + "A", "B": "B", "b": "b"}
    return normal("".join(images[c] for c in word))


def ti(i, power):
    left = "A"*i + "a"*(-i)
    right = left.swapcase()
    return normal(left + sigma(right, power)), power % 5


def mul(u, v):
    x, j = u
    y, k = v
    return normal(x + sigma(y, j)), (j+k) % 5


for m, w, J in [(1, "aabAAB", J1), (2, "aabABAB", J2)]:
    g = reduce(mul, (ti(-2,1), ti(-1,-m), ti(1,1), ti(0,m)))
    assert g == (w, 2)
    pieces = [sigma(w, 2*i) for i in range(5)]
    assert "".join(pieces) == J
    assert reduce(mul, [g]*5) == (J, 0)
    print(" | ".join(pieces))


def matrix(u, v):
    # Upper unitriangular 4 by 4, coordinates 12, 23, 34, 13, 24, 14.
    a,b,c,d,e,f = u
    A,B,C,D,E,F = v
    return tuple(i % 5 for i in (a+A,b+B,c+C,d+D+a*B,e+E+b*C,f+F+a*E+d*C))


x = (1,0,1,0,0,0)
y = (0,1,0,0,0,0)
P = reduce(matrix, [x,y,y,x])
row = [x,y,y,x,reduce(matrix,[P]*4)]
for i in range(5):
    r = row[i:] + row[:i]
    assert reduce(matrix, r) == (0,)*6
    assert reduce(matrix, r[::-1]) == (0,)*6
squared = reduce(matrix, [matrix(z,z) for z in row])
print("Square row", squared)
assert squared == (0,0,0,0,0,4)
