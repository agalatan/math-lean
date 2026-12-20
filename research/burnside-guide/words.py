#!/usr/bin/env python3
"""Checks the spellings of research/burnside-guide/CRITERIA.md (it reads the table and compares it to its copies).

    python3 research/burnside-guide/words.py

Words are in the letters a, b, A = a^-1, B = b^-1. Everything here is a statement about words in the free
group F(a, b): lengths, free reduction, exponent sums, and a few identities that hold by free cancellation or
by cancelling the fifth powers a^5, b^5 (the function mod5). Nothing is evaluated in R(2,5) or in B(2,5). Standard library only.
"""
import pathlib
import re
import sys

WORDS = {
    "E+": "aabAABaabABAbaBabABAbaaBAAbaaBAbABabaBAbAB",
    "E-": "aabaBAbABabaBAbAABAAbAABAbaBabABAbaBaabaaB",
    "J1": "aabAABaBBabAbbABababABABaBabAbABabbabABBAB",
    "J2": "aabABABaBBabAbABababABBABaBabAABabbabAbbAB",
    "L47": "abAABBababABBABBaBBabAbABBaabABABBabbabAbbABBaB",
    "J2x76": "bAbABababABBABaBabAABabbabAbbABaabABABBaabABABaBBabAbABababABBABaBabAABabbab",
    "U": "bbbaabbbababbbaabbbababbaaabbababb",
    "V": "ababbaaabbababbbaabbbababbbaa",
    "Z": "bbbaabbbababbbaabbbababbaaabbababbaaabbbabababbbaaabbbabababbbbaabbbbababab",
    "S1L": "abbabaababbaabababbaababbabaab",
    "S1R": "bababaabbaabbababaabbaabbababa",
    "S1x44": "abaaBaabaBAAbaBaabaaBabaaBAbABAbaaBAbABAbaaB",
}
LENGTHS = {"E+": 42, "E-": 42, "J1": 42, "J2": 42, "L47": 47, "J2x76": 76, "U": 34, "V": 29, "Z": 75, "S1L": 30,
           "S1R": 30, "S1x44": 44}


def table_words():
    """The spellings as CRITERIA.md prints them: {name: [spelling, ...]} from the rows of its first table."""
    text = (pathlib.Path(__file__).resolve().parent / "CRITERIA.md").read_text()
    found = {}
    for line in text.splitlines():
        cells = [c.strip() for c in line.split("|")]
        if len(cells) > 4 and cells[1].startswith("$"):
            spellings = re.findall(r"`([abAB]{20,})`", cells[3])
            if spellings:
                found[cells[1]] = spellings
    return found


def inv(w):
    return w[::-1].swapcase()


def reduce(w):
    out = []
    for c in w:
        if out and out[-1] != c and out[-1].lower() == c.lower():
            out.pop()
        else:
            out.append(c)
    return "".join(out)


def mod5(w):
    """The normal form in C_5 * C_5 = <a, b | a^5, b^5>: syllables (letter, exponent in 1..4)."""
    syllables = []
    for c in reduce(w):
        letter, e = c.lower(), (1 if c.islower() else -1)
        if syllables and syllables[-1][0] == letter:
            e = (syllables[-1][1] + e) % 5
            syllables.pop()
            if e:
                syllables.append((letter, e))
        else:
            syllables.append((letter, e % 5))
    return tuple(syllables)


def cyclic(w):
    """The cyclically reduced form, as the least rotation (a canonical name of the conjugacy class)."""
    w = reduce(w)
    while len(w) > 1 and w[0] != w[-1] and w[0].lower() == w[-1].lower():
        w = w[1:-1]
    return min(w[i:] + w[:i] for i in range(len(w))) if w else w


def subst(s, images):
    table = dict(images)
    table.update({k.upper(): inv(v) for k, v in images.items()})
    return reduce("".join(table[c] for c in s))


def main():
    ok = True

    def check(name, cond):
        nonlocal ok
        print(("ok   " if cond else "FAIL ") + name)
        ok = ok and cond

    # The table of CRITERIA.md must print exactly the copies used here.
    printed = table_words()
    expected = {"$E_+$": ["E+"], "$E_-$": ["E-"], "$J_1$": ["J1"], "$J_2$": ["J2"], "$U$": ["U"], "$V$": ["V"],
                "$Z$": ["Z"], "$L_{47}$": ["L47"], "$S_1$": ["S1L", "S1R"]}
    check("CRITERIA.md prints the nine rows of words", set(printed) == set(expected))
    for row, names in expected.items():
        check(f"CRITERIA.md row {row} equals the copy checked here",
              printed.get(row) == [WORDS[n] for n in names])

    for name, w in WORDS.items():
        check(f"{name}: {len(w)} letters, freely reduced", len(w) == LENGTHS[name] and reduce(w) == w)
    for name in ("E+", "E-", "J1", "J2", "J2x76"):
        w = WORDS[name]
        check(f"{name}: exponent sums zero", w.count("a") == w.count("A") and w.count("b") == w.count("B"))
    check("J1 and J2 are different words, not conjugate in F", cyclic(WORDS["J1"]) != cyclic(WORDS["J2"]))

    # J2 as a product of five words in x = b, y = a b a^-1, z = a^2 b a^-2 (22 letters in x, y, z).
    xyz = {"x": "b", "y": "abA", "z": "aabAA"}
    check("J2 = (z y^-1 x^-1 y^-2)(z y x^-1 y)(z y^-2 x^-1 y^-1)(z x^-1 y^2)(z y^2 x^-1) in F",
          subst("zYXYY" + "zyXy" + "zYYXY" + "zXyy" + "zyyX", xyz) == WORDS["J2"])

    # J2 = t C_1 t C_-1 t C_2 t C_0 t C_-2 with C_k = [a b^k a, b], [u, v] = u v u^-1 v^-1, t = a b^-1 a^-1.
    def comm(u, v):
        return u + v + inv(u) + inv(v)

    def power(k):
        return "b" * k if k >= 0 else "B" * (-k)

    t = "aBA"
    prod = "".join(t + comm("a" + power(k) + "a", "b") for k in (1, -1, 2, 0, -2))
    check("J2 = t C_1 t C_-1 t C_2 t C_0 t C_-2 modulo a^5 and b^5 (not in F)",
          mod5(prod) == mod5(WORDS["J2"]) and reduce(prod) != WORDS["J2"])

    # The 76-letter test: rotations of J2 by 7 and by 41 letters, multiplied, then cyclically reduced.
    j2 = WORDS["J2"]
    rot = lambda w, k: w[k:] + w[:k]
    check("J2x76 is the product of two rotations of J2, cyclically reduced (up to rotation)",
          cyclic(rot(j2, 7) + rot(j2, 41)) == cyclic(WORDS["J2x76"])
          or cyclic(rot(j2, 41) + rot(j2, 7)) == cyclic(WORDS["J2x76"]))

    # Shlepkin's first equation, from its binary form with 0 = a and 1 = b; both sides are words in ab and ba.
    binary = ("011010010110010101100101101001", "101010011001101010011001101010")
    left, right = ("".join("ab"[int(c)] for c in side) for side in binary)
    check("S1L, S1R are the two sides of Shlepkin's first equation", (left, right) == (WORDS["S1L"], WORDS["S1R"]))
    check("both sides are words in ab and ba",
          all(side[i:i + 2] in ("ab", "ba") for side in (left, right) for i in range(0, 30, 2)))

    check("Z = U followed by 41 positive letters", WORDS["Z"].startswith(WORDS["U"]) and len(WORDS["Z"]) == 75
          and WORDS["Z"].islower())
    check("U, V positive, with equal exponent sums modulo 5",
          WORDS["U"].islower() and WORDS["V"].islower()
          and (WORDS["U"].count("a") - WORDS["V"].count("a")) % 5 == 0
          and (WORDS["U"].count("b") - WORDS["V"].count("b")) % 5 == 0)
    print("all checks passed" if ok else "SOME CHECK FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
