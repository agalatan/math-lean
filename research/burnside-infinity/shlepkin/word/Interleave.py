"""Check both interleavings exactly and show why the unmixed powers are insufficient."""
from Witness import evaluate


def inv(word):
    return word[::-1].swapcase()


def red(word):
    t = []
    for c in word:
        if t and t[-1] == c.swapcase():
            t.pop()
        else:
            t.append(c)
    return "".join(t)


def power(w, k):
    return w*k if k>=0 else inv(w)*(-k)


def conjugate(w, y, i):
    return power(y, i) + w + power(y, -i)


def factors(x, y, z, zs, xs):
    zs = [conjugate(z, y, i) for i in zs]
    xs = [conjugate(inv(x), y, i) for i in xs]
    return (red("".join(zs)), red("".join(xs)),
            red("".join(p+q for p,q in zip(zs,xs))))


J1 = "aabAABaBBabAbbABababABABaBabAbABabbabABBAB"
J2 = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB"
indices1 = ((0,-2,1,-1,2), (0,0,0,0,0))
indices2 = ((0,-3,-1,-4,-2), (-1,-2,-3,-4,0))
for w, indices in ((J1, indices1), (J2, indices2)):
    assert factors("b", "abA", "aabAA", *indices)[2] == w
    print("Exact free reduction", w)

# Independent pair in Witness.py, with x=z=1+b and y=1+a.
zs, xs, interleaved = factors("b", "a", "b", *indices2)
assert evaluate(zs) == evaluate(xs) == 0
assert evaluate(interleaved) == 3
print("Interleaving on independent x=z=b and y=a", interleaved, evaluate(interleaved))
