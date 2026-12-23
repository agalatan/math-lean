"""codex-8e3d, #697. Free reduction for the row 1 transfer. Run without -O."""
import csv
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")
ROWS = Path(__file__).resolve().parents[3] / "burnside-infinity/shlepkin/Shlepkin-89.csv"


def inv(w):
    return w[::-1].swapcase()


def red(w):
    s = []
    for c in w:
        if s and s[-1] == c.swapcase():
            s.pop()
        else:
            s.append(c)
    return "".join(s)


def br(x, y):
    return red(inv(x) + inv(y) + x + y)


def subst(w, a, b):
    d = {"a": a, "b": b, "A": inv(a), "B": inv(b)}
    return red("".join(d[t] for t in w))


def shorten(w):
    # Only rotate, freely reduce, and replace a cube by an inverse square.
    while w:
        for i in range(len(w)):
            v = w[i:] + w[:i]
            r = red(v)
            if len(r) < len(w):
                w = r
                break
            if v[:3] == v[0] * 3:
                w = red(inv(v[0]) * 2 + v[3:])
                break
        else:
            return w
    return w


def cyclic_match(w, expected):
    assert len(w) == len(expected) and expected in w + w


with ROWS.open() as f:
    first = next(csv.DictReader(f))
assert first["catalogue_id"] == "1"
alpha = str.maketrans("vw", "ab")
D = first["left_vw"].translate(alpha) + inv(first["right_vw"].translate(alpha))
assert D == "abbaabaaabaabbaBBBABABBBABABBB"
assert subst(D, "ab", "ba") == red(first["signed_relator"])

p, q, w = "Ba", "aB", "bAA"
T = br(p, q)
Z = br(T, inv(w) + T + w)
assert T == red("Abb" + inv("ba") + inv(w))
assert subst(T, "B", "A") == inv(T)
assert subst(w, "B", "A") == "Abb"
assert red(inv(w) + "ba") == "aaa"

def cj(a, b):
    return red(inv(b) + a + b)


def remove_pure_powers(diff):
    roots = []
    while diff:
        for i in range(len(diff)):
            z = diff[i]
            if diff[i:i+5] == z * 5:
                prefix = diff[:i]
                roots.append(red(prefix + z + inv(prefix)))
                diff = red(prefix + diff[i+5:])
                break
        else:
            raise ValueError(f"Undeleted suffix {diff}")
    return roots


def check_pure(lhs, rhs):
    roots = remove_pure_powers(red(lhs + inv(rhs)))
    assert red("".join(r * 5 for r in roots) + rhs + inv(lhs)) == ""
    return len(roots)


U = "Abbaa"
S = cj(subst(T, "aa", "bb"), "a")
h = "BBabAA"
check_pure(U, cj(w, "a") + cj(w, "A"))
check_pure(T, U + inv(w) * 2)
check_pure(S, inv(w) + inv(U) * 2)
count = check_pure(br(S, cj(S, w)), U * 5 + cj(inv(D), h))
assert red(cj("bba", "a")) == U
assert len(subst("bba", "a", "Bab")) == 5
print("Single mixed power plus", count, "pure conjugated fifths")

L, s = "bAAbaBBabaBBab", "aabbAB"
left = inv(L) + Z + L
right = s + "aaB" * 5 + inv(s) + "a" + D + "A" + "aBBab" * 5
diff = red(left + inv(right))
roots = []
for letter in "bbbAAAAA":
    i = diff.index(letter * 5)
    prefix = diff[:i]
    roots.append(red(prefix + letter + inv(prefix)))
    diff = red(prefix + diff[i + 5:])
assert not diff
assert red("".join(u * 5 for u in roots) + right + inv(left)) == ""

# Return to the ambient free letters, x=a and y=a^b.
assert subst("aaB", "a", "Bab") == "aaBAb"
assert subst("aBBab", "a", "Bab") == "aBAAbaBab"
for word, canonical in [
    (D, "aBaabaaBabAABabaaBaabaBaabABAbABaabABAbABaab"),
    (Z, "BabaBAAbaBabaBAAbaBabaaBaabABAbaaBAbaaBAbABaabaa")
]:
    cyclic_match(shorten(subst(word, "a", "Bab")), canonical)
    print(len(canonical), canonical)
print("8 pure conjugated fifths and 2 mixed fifths verified in F")

# Row 29 is W54. Inverting the b generator relates our cyclic D to row 1.
assert subst("aBaabaaBabAABabaaBaabaBaabABAbABaabABAbABaab", "a", "B") == first["changed_generators_relator"]
with ROWS.open() as stream:
    W54 = next(r["changed_generators_relator"] for r in csv.DictReader(stream)
               if r["catalogue_id"] == "29")
c, d = "a", "baB"
for _ in range(3):
    c, d = red(c + d), red(d + c)
assert red(c + d + inv(c) + inv(d)) == W54
f = red("B" + d + inv(c))
assert cj(W54, c + "b") == red(f + inv(f[::-1]))
assert subst(f, "A", "b") == f[::-1]
assert subst(f, "a", "B") == inv(f)
assert f == "aBaabaBabaaBabABAAbABAbAABA"
idx = "13402320431"
heights = [1, 3, 4, 5, 7, 8, 7, 5, 4, 3, 1]
assert red("".join("a"*i + ("B" if j%2 == 0 else "b") + "A"*i
                   for j, i in enumerate(heights))) == f
assert "".join(str(i % 5) for i in heights) == idx
print(len(f), f, idx)


# Central subwords of the palindrome in the t_i. Check the products
# after substituting x=a and y=b a b^-1, with only pure powers removed.
def mark(i):
    return "a"*i + "b" + "A"*i


def core(n):
    k = (11 - n)//2
    return red("".join(mark(int(idx[i])) if i%2 else inv(mark(int(idx[i])))
                       for i in range(k, 11-k)))


def paired(w):
    return subst(w, "a", "baB")


h3 = red(d + inv(c))
assert subst(h3, "A", "b") == cj(h3, c)
for i in range(5):
    check_pure(mark(i) + f, paired("a"*i + "B"*i) + h3)
check_pure(core(11), f)
check_pure(core(11), inv(mark(1)) + core(9) + inv(mark(1)))
s2, t2 = "abba", "baab"
h2 = red(t2 + inv(s2))
assert subst(h2, "A", "B") == cj(inv(h2), t2)
# Move the last A^4 to the front.
check_pure(cj(red(mark(3) + core(7)), "aaaa"), paired("Ab" + inv(h2)))
check_pure(core(5) + inv(mark(4)), paired("bbaBAABa"))
check_pure(mark(0) + core(3), paired("bbaBAA"))
assert core(1) == mark(3)
print("Six central subwords verified")

# A cyclic rotation after free reduction, with no power laws.
c = br("a", "b")
u, v = br(c, "A"), br(c, "b")
t = br(u, v)
deep = br(t, br(t, u))
while deep[0] == inv(deep[-1]):
    deep = deep[1:-1]
cyclic_match(deep, "BBAbabABabaBAbABabaBAABabAbaBabABBAbaabABAbaBABabbaBAbABabaBAbABaBAbaabABAbaBABabAbaBabA")
assert subst(c, "a", "Ab") == c
assert subst(v, "a", "Ab") == red(v + cj(u, "b"))
print(len(deep), deep)
