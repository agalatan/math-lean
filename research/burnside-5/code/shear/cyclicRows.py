"""codex-8e3d · #158. Short row tests for CYCLIC.md, input for PairedCover.cpp."""

from itertools import product

from quarterRows import inv, norms, red, shift


def key(w):
    """Least form up to rotation, reversal, sign and affine index changes."""
    if not w:
        return ""
    best = "z"
    for s in (w, w[::-1]):
        for k in range(len(s)):
            v = s[k:] + s[:k]
            if v[0].islower():
                v = v.swapcase()
            # Make the first index zero and the next distinct index one.
            a = ord(v[0]) - 65
            b = next((ord(x.lower()) - 97 for x in v if ord(x.lower()) - 97 != a), a + 1)
            i = pow(b-a, -1, 5)
            best = min(best, "".join(
                chr((65 if c.isupper() else 97) + (ord(c.lower())-97-a)*i % 5) for c in v))
    return best


def through_three(w):
    """Four row coordinates in the class-three free group."""
    count = first = second = area = 0
    for c in w:
        i = ord(c.lower()) - 97
        t = 1 if c.islower() else -1
        area += t * (i*count - first)
        count += t
        first += t*i
        second += t*i*i
    return all(z % 5 == 0 for z in (count, first, second, area))


def representatives(n):
    ans = set()
    for v in product("aAbBcCdDeE", repeat=n-1):
        w = "a" + "".join(v)
        if next((c.lower() for c in w if c.lower() != 'a'), 'b') != 'b':
            continue
        if red(w) != w or w[-1] == "A":
            continue
        if n >= 3 and (w[-2:] == "aa" or w[-1] + w[1] == "aa"):
            continue
        if n < 7 or through_three(w):
            ans.add(key(w))
    return sorted(ans)


SIX = {"AbAbEc", "AbAdCd", "AbCaBc"}  # Direct argument in CYCLIC.md.
SEVEN = {"AABACBe", "AABAeCB", "AABBACe", "AABDAcD", "AABDCaE", "AABDEaC",
         "ABABEBc", "ABACDaE", "ABACEaD"}
EIGHT = {"AABadAee", "AABaaEbe", "AABBccad"}


def main():
    rows = [representatives(i) for i in range(1, 8)]
    assert list(map(len, rows)) == [1, 3, 5, 34, 157, 1140, 9]
    assert set(rows[6]) == SEVEN
    assert {w for r in rows[:6] for w in r if through_three(w)} == (
        SIX | {"ABCDE", "AABeed", "ABAede", "ABDbad"})
    words = [w for r in rows[1:] for w in r if w != "ABCDE" and w not in SIX]
    words += sorted(EIGHT)
    shared = sorted(norms(), key=lambda w: (len(w), w))
    print(len(shared), *shared)
    print(len(words))
    for w in words:
        print(w, *[shift(w, i) for i in range(5)])


if __name__ == "__main__":
    main()
