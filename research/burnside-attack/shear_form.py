#!/usr/bin/env python3
"""Exact check in Z*C5 = <a,b | b^5> of the shear form of J2 (LOG.md section 27, attempt 3).

The shear a -> a b^-1 does not preserve a^5 in C5*C5, so the check is made in Z*C5: a has infinite order
(integer exponents), b has order five.  Identities that hold there hold in every group with b^5 = 1.
Elements are normal forms: lists of syllables (letter, exponent), adjacent letters different.
tau: a -> a b^-1, b -> b (conjugation by the shear s);  sigma = tau^-1: a -> a b, b -> b.
Checks, with D = aabABAB and J2 the 42-letter word:
  J2 = D tau^2(D) tau^4(D) tau(D) tau^3(D),   D^-1 J2 D = tau^2(J2) = sigma^3(J2),   tau^5 = id on a.
Usage: python3 shear_form.py   (prints OK lines, exits 1 on a failure)
"""
import sys

def nf(word):
    out = []
    for ch in word:
        l, e = ch.lower(), (1 if ch.islower() else -1)
        if out and out[-1][0] == l:
            e += out.pop()[1]
        if l == "b":
            e %= 5
        if e:
            out.append((l, e))
    return out

def to_word(n):
    return "".join(l * e if e > 0 else l.upper() * (-e) for l, e in n)

def length(word):
    """letters after reduction in C5*C5 (both a^5 = 1 and b^5 = 1, syllables written with at most two letters)"""
    return sum(min(e % 5, 5 - e % 5) for l, e in nf(word) if e % 5)

def subst(word, img):
    return to_word(nf("".join(img[c] for c in word)))

def inv(word):
    return word[::-1].swapcase()

TAU = {"a": "aB", "A": "bA", "b": "b", "B": "B"}
SIG = {"a": "ab", "A": "BA", "b": "b", "B": "B"}

def power(word, img, n):
    for _ in range(n):
        word = subst(word, img)
    return word

D = "aabABAB"
J2 = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB"
ok = True
def check(name, x, y):
    global ok
    good = nf(x) == nf(y)
    ok &= good
    print(("OK   " if good else "FAIL ") + name)

check("tau^5(a) = a", power("a", TAU, 5), "a")
check("sigma tau = id on a", subst(subst("a", TAU), SIG), "a")
check("J2 = D tau^2(D) tau^4(D) tau(D) tau^3(D)",
      "".join(power(D, TAU, k) for k in (0, 2, 4, 1, 3)), J2)
check("D^-1 J2 D = tau^2(J2)", inv(D) + J2 + D, power(J2, TAU, 2))
check("D^-1 J2 D = sigma^3(J2)", inv(D) + J2 + D, power(J2, SIG, 3))
for u in "ab":
    c = inv(J2) + inv(conj_u := inv(u) + J2 + u) + J2 + conj_u      # [J, J^u] = J^-1 (J^u)^-1 J J^u
    print(f"[J2, J2^{u}]: {len(c)} letters as written, {length(c)} after reduction in C5*C5")
sys.exit(0 if ok else 1)
