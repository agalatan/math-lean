#!/usr/bin/env python3
"""Exact checks of the word identities of LOG.md section 29 (the gap of OppositeStep.md, task 522).

Group: the free product of cyclic groups of order five on the letters used (capitals are inverses), elements in
normal form (free reduction and x^5 = 1 for every letter).  Conventions of research/burnside-factors:
g^s = s^-1 g s.  For a base A and a conjugator q (two free letters of order five), and r = 1, -1:
    W_r(A,q) = u^r v^-r u^-r v^r,  u = A^(q^2), v = A^(q^-2);     D_r(A,p) = A^r p^-r A^-r p^r.
Checks:
  1. W_r(A,q) = D_r(A, A^q)^(q^2)                         (the "common D" depends on q only through A^q)
  2. W_-r(A,q) = W_r(A,q^-1)^-1                           (the opposite sign is the inverse conjugator)
  3. D_r(p,A) = D_-r(A,p)^-1                              (the opposite sign is the swapped pair)
  4. with U = u^r, V = v^r, m = W_r^-1, t = U:  m t = t^V
  5. (m t)^3 t^-3 = m m^(t^-1) m^(t^-2)   and   (m t)^5 t^-5 = m e e^(t^-2),  e = m^(t^-1) m^(t^-2)
     (free identities; here m, t are free letters without the order-five rule for m)
  6. W_2r(A,q^2) = a_-1^2r a_1^-2r a_-1^-2r a_1^2r,  a_i = A^(q^i); and W_3r(A,q^3) is its inverse
Usage: python3 opposite_gap.py   (prints OK lines, exits 1 on a failure)
"""
import sys

ORDER5 = set("aq")          # letters with x^5 = 1; other letters are free

def nf(word):
    out = []                # list of [letter, exponent]
    for ch in word:
        l, e = ch.lower(), (1 if ch.islower() else -1)
        if out and out[-1][0] == l:
            out[-1][1] += e
            if l in ORDER5:
                out[-1][1] %= 5
            if out[-1][1] == 0:
                out.pop()
        else:
            out.append([l, e % 5 if l in ORDER5 else e])
    return [tuple(s) for s in out]

def inv(w): return w[::-1].swapcase()
def conj(g, s): return inv(s) + g + s
def pw(w, n): return w * n if n >= 0 else inv(w) * (-n)

def W(r, A, q):
    u, v = conj(A, q + q), conj(A, inv(q + q))
    return pw(u, r) + pw(v, -r) + pw(u, -r) + pw(v, r)

def D(r, A, p): return pw(A, r) + pw(p, -r) + pw(A, -r) + pw(p, r)

ok = True
def check(name, x, y):
    global ok
    good = nf(x) == nf(y)
    ok &= good
    print(("OK   " if good else "FAIL ") + name)

A, q = "a", "q"
for r in (1, -1):
    check(f"1. r={r:2}: W_r(A,q) = D_r(A,A^q)^(q^2)", W(r, A, q), conj(D(r, A, conj(A, q)), q + q))
    check(f"2. r={r:2}: W_-r(A,q) = W_r(A,q^-1)^-1", W(-r, A, q), inv(W(r, A, inv(q))))
    check(f"3. r={r:2}: D_r(p,A) = D_-r(A,p)^-1", D(r, conj(A, q), A), inv(D(-r, A, conj(A, q))))
    u, v = conj(A, q + q), conj(A, inv(q + q))
    U, V = pw(u, r), pw(v, r)
    m = inv(W(r, A, q))
    check(f"4. r={r:2}: m t = t^V", m + U, conj(U, V))
    a1, am1 = conj(A, q), conj(A, inv(q))
    x = pw(am1, 2 * r) + pw(a1, -2 * r) + pw(am1, -2 * r) + pw(a1, 2 * r)
    check(f"6. r={r:2}: W_2r(A,q^2) on a_-1, a_1", W(2 * r, A, q + q), x)
    check(f"6. r={r:2}: W_3r(A,q^3) is its inverse", W(3 * r, A, q + q + q), inv(x))
m, t = "m", "t"            # free letters
mi = lambda i: conj(m, pw(t, i))
check("5. (mt)^3 t^-3 = m m^(t^-1) m^(t^-2)", (m + t) * 3 + inv(t) * 3, m + mi(-1) + mi(-2))
e = mi(-1) + mi(-2)
check("5. (mt)^5 t^-5 = m e e^(t^-2)", (m + t) * 5 + inv(t) * 5, m + e + conj(e, inv(t + t)))
sys.exit(0 if ok else 1)
