# research/burnside-star/rank/SingleFifth.py
# codex-2127, #750. Exact finiteness test.
from collections import Counter
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions for the replay.")

J1 = "aabAABaBBabAbbABababABABaBabAbABabbabABBAB"
J2 = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB"
LETTERS = "abAB"


def canonical(w):
    return min(u[i:] + u[:i] for u in (w, w[::-1].swapcase())
               for i in range(len(u)))


def roots(n):
    for tpl in product(LETTERS, repeat=n):
        w = "".join(tpl)
        if any(w[i] == w[i - 1].swapcase() for i in range(n)):
            continue
        if w == canonical(w) and w not in (w + w)[1:-1]:
            yield w


def markings():
    for x, y in product(LETTERS, repeat=2):
        if x.lower() != y.lower():
            yield str.maketrans(LETTERS, x + y + x.swapcase() + y.swapcase())


SHORT = [w for n in range(1, 5) for w in roots(n)]
FIVE = list(roots(5))
WIN = sorted({canonical("aabaB".translate(t)) for t in markings()})
assert len(SHORT) == 17 and len(FIVE) == 24
assert WIN == ["AABAb", "AAbAB", "ABBaB", "ABaBB"]


def translation(w):
    """Check trivial linear part and return translation in the cyclotomic basis.

    Read the affine product from left to right with column-vector action.
    Row r of the running linear part is zeta^phase times row i of I.
    b has translation e_3 - zeta^2 e_1 and B has the inverse translation.
    """
    result = []
    for r in range(5):
        i, phase = r, 0
        row = Counter()
        for letter in w:
            if letter in "aA":
                i = (i + (1 if letter == "A" else -1)) % 5
                continue
            assert letter in "bB"
            if letter == "B":
                phase -= i**3 + 2*i
                i = (i + 2) % 5
            sign = 1 if letter == "b" else -1
            if i == 3:
                row[phase % 5] += sign
            if i == 1:
                row[(phase + 2) % 5] -= sign
            if letter == "b":
                i = (i - 2) % 5
                phase += i**3 + 2*i
        assert i == r and phase % 5 == 0
        result.append(tuple(row[j] - row[4] for j in range(4)))
    return result


def affine_test():
    zero = translation("")
    # All raw spellings, including cancellations, powers and rotations.
    for n in range(1, 5):
        for t in product(LETTERS, repeat=n):
            assert translation("".join(t)*5) == zero
    assert translation("abABa"*5) == zero
    assert translation(J1) == zero
    assert translation(J2)[0] == (1, -2, 1, 0)
    assert translation("AAbAB"*5)[0] == (1, -1, -1, 1)
    print("340 short powers and (abABa)^5 pass. J1 is trivial.")
    print("J2 translation in rows 0 to 4:", translation(J2))
    print("Failed five-letter types:", [w for w in FIVE if translation(w*5) != zero])


# Rows of the table in SingleFifth.md and two auxiliary pairs.
P = [{"AABAb", "AAbAB"}, {"ABBaB", "ABaBB"}, {"AABab", "AAbaB"},
     {"ABBab", "ABabb"}, {"AAbab", "AABaB"}, {"ABBAb", "ABAbb"}]
U = P[0] | P[1]
BLOCKS = ([U | P[2] | P[3]]
          + [U | P[2] | {w} for w in P[5]]
          + [U | P[3] | {w} for w in P[4]])


def finite_test():
    """Cut §3. Every orbit must be covered by any set meeting all five blocks."""
    import CutRank as c

    def paths(w):
        steps = tuple(((x == 'a')-(x == 'A'), (x == 'b')-(x == 'B')) for x in w*5)
        return [c.read(steps, i, j) for i, j in product(c.K, repeat=2)]

    base = list(c.paths())
    todo = c.candidates(c.norms())
    todo.remove((0,)*17)
    assert len(todo) == 15624
    count, deferred = 0, []
    while todo:
        z = min(todo)
        orbit = {tuple(j*u % 5 for u in t) for t in c.translations(z)
                 for j in range(1, 5)}
        assert z in orbit and orbit <= todo
        todo.difference_update(orbit)
        count += 1
        if not c.independent(z, base):
            deferred.append(z)
    assert count == 186 and len(deferred) == 9
    for z in deferred:
        success = {w for w in FIVE if c.independent(z, base + paths(w))}
        assert any(block <= success for block in BLOCKS)
    print("All 186 orbits covered when all five sets are met.")


def infinite_test():
    from DerivedFive import image
    assert len(set.union(*P)) == 12 and set.union(*P) <= set(FIVE)
    assert U == set(WIN)
    # The class-two action of DerivedFive §1.
    failures = {w for w in FIVE if image(w*5) != image("")}
    assert failures == BLOCKS[0] and image(J2) != image("")
    # All four other failure sets occur among the signed changes of marks.
    seen = []
    for t in markings():
        assert translation(J2.translate(t)) != translation("")
        seen.append({w for w in FIVE if translation(w.translate(t)*5) != translation("")})
    assert all(block in seen for block in BLOCKS[1:])
    print("All five missing-set witnesses give J2 of infinite order.")


if __name__ == "__main__":
    affine_test()
    finite_test()
    infinite_test()
