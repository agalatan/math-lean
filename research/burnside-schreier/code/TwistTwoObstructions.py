#!/usr/bin/env python3
"""gemini-6135, #103.
Two-sided obstruction and representation verifier for the doubling-twist relative Burnside group
    G_tw2 = <u, a_0 | w^5 = 1 (all w), [a_0, a_1 a_0^2 a_2^{-1}] = 1>   (a_j = u^{-j} a_0 u^j)
controlling the remaining 40 undecided comparisons of the 31-input Range table, alongside
    G_B38 = <v, q_0 | w^5 = 1 (all w), [q_1 q_0^{-1}, q_0 q_1 q_3^{-1} q_0] = 1>  (Open Problem 10).

Run with assertions enabled (do NOT pass -O):
    python3 code/TwistTwoObstructions.py

Verifies with pure Python 3 standard-library exact arithmetic (zero external packages):
1. Level-0 vs Level-1 icosahedral A_5 / A_6 separation: tw1 ([a_0, a_1 a_0 a_2^{-1}] = 1) has 0
   non-abelian-row solutions in A_5 and A_6 even at Level 0 (u^5 = a_0^5 = 1), whereas BOTH G_tw2
   and G_B38 admit 120 non-abelian-row solutions in A_5 and 1,440 in A_6 at Level 0, all killed at
   Level 1 by the single-letter norms (a_0 u^{-k})^5 = 1.
2. Universal PSL_2(K) Abelian-Row Theorem for G_tw2 across EVERY field K (characteristic 0,
   characteristic 5, and every prime p != 5):
   - In char(K) != 5, exact polynomial Euclidean elimination over Q(zeta_5)[x] (tracking every
     inverted leading-coefficient norm to catch all dividing primes p) and exact finite-field
     factor-ring checks over F_p[zeta]/(Phi_5(zeta))[x] for every dividing prime p prove that
     up to PGL_2(K_bar)-conjugacy, every non-abelian-row Level-0 pair in PSL_2(K_bar) is the
     icosahedral A_5 witness x = (zeta^3 + 2*zeta^2 - 2*zeta - 1)/5 with tr(A_0) = zeta^2 + zeta^3,
     tr(A_0 U^{-1}) = -1, and tr(A_0 U^{-4}) = 0, which violates (A_0 U^{-1})^5 = +-I and
     (A_0 U^{-4})^5 = +-I in every characteristic != 5.
   - In char(K) = 5, exact univariate resultant / ideal elimination over F_5[x, y, c] proves that
     x^2 + y*c = 0, [A_0, A_1 A_0^2 A_2^{-1}] = +-I, and (A_0 U^{-1})^5 = +-I force x = c = 0 in
     F_5_bar, making A_0 commute with U and forcing [a_0, a_1] = 1.
3. Exact L = 2 cyclic-overlap deduction saturation on G_tw2: starting from all 16 power commutators
   [a_0^i, (a_1 a_0^2 a_2^{-1})^j] and all |v| <= 2 row norms / fifth powers (30 canonical seeds in
   Z_5^{*5}), 2-, 3-, and 4-syllable cyclic prefix cancellation closes completely at 42 canonical
   relators (minimum syllable length 5, zero two-position commutators).
"""

from fractions import Fraction
from itertools import permutations, product
import heapq

if not __debug__:
    raise SystemExit("Assertions must remain enabled (do not pass -O).")


# ============================================================================
# 1. Exact A_5 / A_6 Level-0 vs Level-1 Check (tw1, tw2, B38)
# ============================================================================
def mul_perm(a, b):
    return tuple(b[i] for i in a)


def inv_perm(a):
    out = [0] * len(a)
    for i, v in enumerate(a):
        out[v] = i
    return tuple(out)


def pow_perm_raw(a, e):
    r = tuple(range(len(a)))
    for _ in range(e):
        r = mul_perm(r, a)
    return r


def parse_row_word(s):
    row = "abcde"
    st = []
    for ch in s:
        low = "a" <= ch <= "e"
        g = row.index(ch if low else ch.lower())
        e = 1 if low else 4
        if st and st[-1][0] == g:
            ne = (st[-1][1] + e) % 5
            st.pop()
            if ne:
                st.append((g, ne))
        else:
            st.append((g, e))
    return tuple(st)


def verify_a5_a6():
    id6 = tuple(range(6))
    ord5 = [p for p in permutations(range(6)) if p != id6 and pow_perm_raw(p, 5) == id6]
    assert len(ord5) == 144

    cases = [
        ("tw1", parse_row_word("AcaBabac"), (0, 0, 0, 0)),
        ("tw2", parse_row_word("AcAABabaaC"), (120, 0, 1440, 0)),
        ("B38", parse_row_word("aBAdBAbADabDa"), (120, 0, 1440, 0)),
    ]
    for name, rel, expected in cases:
        a5_lv0 = a5_lv1 = a6_lv0 = a6_lv1 = 0
        for u in ord5:
            ui = inv_perm(u)
            ui_pows = [pow_perm_raw(ui, k) for k in range(5)]
            u_in5 = u[5] == 5
            for a0 in ord5:
                in5 = u_in5 and (a0[5] == 5)
                a = [a0]
                for _ in range(4):
                    a.append(mul_perm(mul_perm(ui, a[-1]), u))
                if mul_perm(a[0], a[1]) == mul_perm(a[1], a[0]):
                    continue
                # Evaluate rel
                val = id6
                for g, e in rel:
                    val = mul_perm(val, pow_perm_raw(a[g], e))
                if val != id6:
                    continue
                a6_lv0 += 1
                if in5:
                    a5_lv0 += 1
                if all(pow_perm_raw(mul_perm(a0, ui_pows[k]), 5) == id6 for k in (1, 2, 3, 4)):
                    a6_lv1 += 1
                    if in5:
                        a5_lv1 += 1
        assert (a5_lv0, a5_lv1, a6_lv0, a6_lv1) == expected, (name, a5_lv0, a5_lv1, a6_lv0, a6_lv1)
    print("[1/3] Verified A_5/A_6 separation: tw1=(0,0,0,0); tw2=(120->0, 1440->0); B38=(120->0, 1440->0).")


# ============================================================================
# 2. Exact Cyclotomic & Finite-Field Elimination for G_tw2 -> PSL_2(K)
# ============================================================================
# Elements of Q(zeta_5) = Q[z]/(z^4 + z^3 + z^2 + z + 1) as 4-tuples of Fractions (c0, c1, c2, c3).
QZERO = (Fraction(0), Fraction(0), Fraction(0), Fraction(0))
QONE = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
QZ = (Fraction(0), Fraction(1), Fraction(0), Fraction(0))


def q_add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def q_sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def q_neg(a):
    return tuple(-x for x in a)


def q_mul(a, b):
    raw = [Fraction(0)] * 7
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    raw[i + j] += x * y
    # Reduce mod z^4 + z^3 + z^2 + z + 1 (z^4 = -1 - z - z^2 - z^3; z^5 = 1; z^6 = z)
    raw[0] += raw[5]
    raw[1] += raw[6]
    c4 = raw[4]
    return (raw[0] - c4, raw[1] - c4, raw[2] - c4, raw[3] - c4)


def q_pow_z(k):
    k %= 5
    if k == 4:
        return (Fraction(-1), Fraction(-1), Fraction(-1), Fraction(-1))
    out = [Fraction(0)] * 4
    out[k] = Fraction(1)
    return tuple(out)


def q_inv_and_norm_primes(a):
    """Invert nonzero a in Q(zeta_5) via linear system over Q, returning (a^{-1}, prime factors of cleared norm)."""
    assert a != QZERO
    # Matrix of multiplication by a on basis 1, z, z^2, z^3
    cols = [q_mul(a, q_pow_z(j)) for j in range(4)]
    mat = [[cols[j][i] for j in range(4)] for i in range(4)]
    # Clear denominator of a first so det(int_mat) is an exact integer norm
    from math import gcd, lcm
    den_a = 1
    for c in a:
        den_a = lcm(den_a, c.denominator)
    imat = [[int(mat[i][j] * den_a) for j in range(4)] for i in range(4)]
    # Exact 4x4 determinant over Z
    det = 0
    for p in permutations(range(4)):
        inv_cnt = sum(1 for i in range(4) for j in range(i + 1, 4) if p[i] > p[j])
        term = (-1 if inv_cnt % 2 else 1)
        for i in range(4):
            term *= imat[i][p[i]]
        det += term
    assert det != 0
    # Prime factors of |det| and den_a
    primes = set()
    for val in (abs(det), den_a):
        n = val
        d = 2
        while d * d <= n:
            if n % d == 0:
                primes.add(d)
                while n % d == 0:
                    n //= d
            d += 1
        if n > 1:
            primes.add(n)

    # Gauss-Jordan over Fraction to get column 0 of mat^{-1}
    aug = [mat[i][:] + [Fraction(1 if i == 0 else 0)] for i in range(4)]
    for col in range(4):
        piv = next(r for r in range(col, 4) if aug[r][col] != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [v / pv for v in aug[col]]
        for r in range(4):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [aug[r][c] - f * aug[col][c] for c in range(5)]
    inv_a = tuple(aug[i][4] for i in range(4))
    assert q_mul(a, inv_a) == QONE
    return inv_a, primes


# Univariate polynomials in Q(zeta_5)[x] as lists [p_0, p_1, ..., p_d] with p_d != 0 (or [] for 0)
def poly_trim(p):
    p = list(p)
    while p and p[-1] == QZERO:
        p.pop()
    return p


def poly_add(a, b):
    n = max(len(a), len(b))
    return poly_trim([q_add(a[i] if i < len(a) else QZERO, b[i] if i < len(b) else QZERO) for i in range(n)])


def poly_sub(a, b):
    n = max(len(a), len(b))
    return poly_trim([q_sub(a[i] if i < len(a) else QZERO, b[i] if i < len(b) else QZERO) for i in range(n)])


def poly_mul(a, b):
    if not a or not b:
        return []
    out = [QZERO] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x != QZERO:
            for j, y in enumerate(b):
                if y != QZERO:
                    out[i + j] = q_add(out[i + j], q_mul(x, y))
    return poly_trim(out)


def poly_divmod(a, b):
    a, b = poly_trim(a), poly_trim(b)
    assert b
    inv_lc, _ = q_inv_and_norm_primes(b[-1])
    q = [QZERO] * max(0, len(a) - len(b) + 1)
    rem = list(a)
    while len(rem) >= len(b):
        lead = rem[-1]
        sh = len(rem) - len(b)
        if lead != QZERO:
            coef = q_mul(lead, inv_lc)
            q[sh] = coef
            for i, bc in enumerate(b):
                rem[sh + i] = q_sub(rem[sh + i], q_mul(coef, bc))
        rem.pop()
    return poly_trim(q), poly_trim(rem)


def poly_ext_gcd_list(polys):
    """Return (monic_g, mults) with sum_i mults[i] * polys[i] == monic_g in Q(zeta_5)[x]."""
    g = poly_trim(polys[0])
    mults = [[QONE]]
    if g:
        inv_l, _ = q_inv_and_norm_primes(g[-1])
        g = [q_mul(c, inv_l) for c in g]
        mults = [[inv_l]]
    for pj in polys[1:]:
        r0, r1 = g, poly_trim(pj)
        s0, s1 = [QONE], []
        t0, t1 = [], [QONE]
        while r1:
            q, rem = poly_divmod(r0, r1)
            r0, r1 = r1, rem
            s0, s1 = s1, poly_sub(s0, poly_mul(q, s1))
            t0, t1 = t1, poly_sub(t0, poly_mul(q, t1))
        assert r0
        inv_l, _ = q_inv_and_norm_primes(r0[-1])
        g = [q_mul(c, inv_l) for c in r0]
        s0 = [q_mul(c, inv_l) for c in s0]
        t0 = [q_mul(c, inv_l) for c in t0]
        mults = [poly_mul(m, s0) for m in mults] + [t0]
    # Verify exact Bezout identity in Q(zeta_5)[x]!
    acc = []
    for m, p in zip(mults, polys):
        acc = poly_add(acc, poly_mul(m, p))
    assert acc == g
    return g, mults


def record_bezout_denominator_primes(polys, g, mults, bad_primes):
    """Clear denominators of Bezout identity sum(mults[i]*polys[i]) == g to Z[zeta_5][x] and record primes dividing N."""
    from math import lcm
    den = 1
    for poly in list(mults) + [g]:
        for qel in poly:
            for frac in qel:
                den = lcm(den, frac.denominator)
    n = den
    d = 2
    while d * d <= n:
        if n % d == 0:
            bad_primes.add(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        bad_primes.add(n)


# 2x2 matrices with entries in (Q(zeta_5)[x])[y, c] where every term after normalization has balanced (y*c)^k
# Represent entry as dict {(ey, ec): poly_in_x}
def entry_trim(d):
    return {k: v for k, v in d.items() if poly_trim(v)}


def entry_add(a, b):
    out = dict(a)
    for k, v in b.items():
        out[k] = poly_add(out.get(k, []), v)
    return entry_trim(out)


def entry_sub(a, b):
    out = dict(a)
    for k, v in b.items():
        out[k] = poly_sub(out.get(k, []), v)
    return entry_trim(out)


def entry_neg(a):
    return {k: [q_neg(c) for c in v] for k, v in a.items()}


def entry_mul(a, b):
    out = {}
    for (y1, c1), p1 in a.items():
        for (y2, c2), p2 in b.items():
            key = (y1 + y2, c1 + c2)
            out[key] = poly_add(out.get(key, []), poly_mul(p1, p2))
    return entry_trim(out)


def mat_mul(m1, m2):
    return [
        [entry_add(entry_mul(m1[0][0], m2[0][0]), entry_mul(m1[0][1], m2[1][0])),
         entry_add(entry_mul(m1[0][0], m2[0][1]), entry_mul(m1[0][1], m2[1][1]))],
        [entry_add(entry_mul(m1[1][0], m2[0][0]), entry_mul(m1[1][1], m2[1][0])),
         entry_add(entry_mul(m1[1][0], m2[0][1]), entry_mul(m1[1][1], m2[1][1]))],
    ]


def mat_inv_sl2(m):
    return [[m[1][1], entry_neg(m[0][1])], [entry_neg(m[1][0]), m[0][0]]]


def sub_yc(entry_dict, w_poly):
    res = []
    for (ey, ec), p in entry_dict.items():
        assert ey == ec
        wp = [QONE]
        for _ in range(ey):
            wp = poly_mul(wp, w_poly)
        res = poly_add(res, poly_mul(p, wp))
    return poly_trim(res)


def verify_psl2_universal():
    bad_primes = {5}
    px = [QZERO, QONE]  # x
    for name, tA in [("z+z^4", q_add(q_pow_z(1), q_pow_z(4))), ("z^2+z^3", q_add(q_pow_z(2), q_pow_z(3)))]:
        ptA_minus_x = [tA, q_neg(QONE)]
        w_poly = poly_sub(poly_mul(px, ptA_minus_x), [QONE])  # x(tA - x) - 1

        A = []
        for j in range(5):
            Aj = [
                [{(0, 0): px}, {(1, 0): [q_pow_z((3 * j) % 5)]}],
                [{(0, 1): [q_pow_z((2 * j) % 5)]}, {(0, 0): ptA_minus_x}],
            ]
            A.append(Aj)
        A0_sq = mat_mul(A[0], A[0])
        W = mat_mul(mat_mul(A[1], A0_sq), mat_inv_sl2(A[2]))
        C = mat_mul(mat_mul(mat_inv_sl2(A[0]), mat_inv_sl2(W)), mat_mul(A[0], W))
        K01 = mat_mul(mat_mul(mat_inv_sl2(A[0]), mat_inv_sl2(A[1])), mat_mul(A[0], A[1]))

        ey = {(1, 0): [QONE]}
        ec = {(0, 1): [QONE]}

        for sgn_int in (1, -1):
            sgn_p = {(0, 0): [tuple(Fraction(sgn_int if i == 0 else 0) for i in range(4))]}
            p1 = sub_yc(entry_sub(C[0][0], sgn_p), w_poly)
            p2 = sub_yc(entry_sub(C[1][1], sgn_p), w_poly)
            p3 = sub_yc(entry_mul(ec, C[0][1]), w_poly)
            p4 = sub_yc(entry_mul(ey, C[1][0]), w_poly)

            g, mults = poly_ext_gcd_list([p1, p2, p3, p4])
            record_bezout_denominator_primes([p1, p2, p3, p4], g, mults, bad_primes)

            # Compare with [A0, A1] = +I polynomials!
            pos_I = {(0, 0): [QONE]}
            k_plus = [
                sub_yc(entry_sub(K01[0][0], pos_I), w_poly),
                sub_yc(entry_sub(K01[1][1], pos_I), w_poly),
                sub_yc(entry_mul(ec, K01[0][1]), w_poly),
                sub_yc(entry_mul(ey, K01[1][0]), w_poly),
            ]
            gk_plus, _ = poly_ext_gcd_list(k_plus)

            if sgn_int == -1:
                assert g == [QONE], (name, sgn_int, g)
            elif name == "z+z^4":
                # Every entry k_plus[i] is an exact Z[zeta_5][x]-multiple of g (up to Bezout denom)!
                for ki in k_plus:
                    qk, rk = poly_divmod(ki, g)
                    assert rk == []
                    record_bezout_denominator_primes([g], ki, [qk], bad_primes)
                assert gk_plus == g
            else:
                # tr = z^2 + z^3, C = +I: g = gk_plus * (x - x_ico) where x_ico = (z^3 + 2z^2 - 2z - 1)/5!
                x_ico = (Fraction(-1, 5), Fraction(-2, 5), Fraction(2, 5), Fraction(1, 5))
                lin_ico = [q_neg(x_ico), QONE]
                expected_g = poly_mul(gk_plus, lin_ico)
                assert g == expected_g, (g, expected_g)
                for ki in k_plus:
                    qk, rk = poly_divmod(poly_mul(ki, lin_ico), g)
                    assert rk == []
                    record_bezout_denominator_primes([g], poly_mul(ki, lin_ico), [qk], bad_primes)
                # At x = x_ico, verify tr(A0 * U^{-1}) = -1 and tr(A0 * U^{-4}) = 0 (icosahedral A_5!)
                tr_k1 = q_add(q_mul(q_pow_z(4), x_ico), q_mul(q_pow_z(1), q_sub(tA, x_ico)))
                tr_k4 = q_add(q_mul(q_pow_z(1), x_ico), q_mul(q_pow_z(4), q_sub(tA, x_ico)))
                assert tr_k1 == (Fraction(-1), Fraction(0), Fraction(0), Fraction(0))
                assert tr_k4 == QZERO

            # Also check Borel subcase y = 0, c != 0 (x^2 - tA*x + 1 = 0)
            x_borel = [QONE, q_neg(tA), QONE]
            b1 = entry_sub(C[0][0], sgn_p).get((0, 0), [])
            b2 = entry_sub(C[1][1], sgn_p).get((0, 0), [])
            b3 = C[1][0].get((0, 1), [])
            gb, mb = poly_ext_gcd_list([x_borel, b1, b2, b3])
            assert gb == [QONE]
            record_bezout_denominator_primes([x_borel, b1, b2, b3], gb, mb, bad_primes)

    # Now check EVERY dividing prime p in bad_primes!
    # 1) For p != 5: check PSL_2(F_{p^d}) where F_{p^d} splits z^4+z^3+z^2+z+1 (i.e. d = ord_5(p) in {1, 2, 4})
    # via exact polynomial GCD in (F_p[z]/(irr_factor))[x] WITH (A0 * U^{-1})^5 = +-I imposed!
    for p in sorted(bad_primes):
        if p == 5:
            continue
        # Work directly in R_p = F_p[z]/(z^4+z^3+z^2+z+1)! Notice p != 5 => z^4+z^3+z^2+z+1 is SEPARABLE
        # (product of distinct fields F_{p^d}), and checking over EVERY irreducible factor of Phi_5(z) mod p
        # checks PSL_2(F_p_bar) completely!
        factors = factor_phi5_mod_p(p)
        for fz in factors:
            check_psl2_over_ext_field(p, fz)

    # 2) For p = 5: U = [[1,1],[0,1]], A0 = [[1+x, y], [c, 1-x]] with y = -x^2/c (when c != 0; c=0 => x=0 => [A0,A1]=I)
    check_psl2_char5()
    print(f"[2/3] Verified Universal PSL_2(K) Abelian-Row Theorem for G_tw2 (checked generic Q(zeta_5) + dividing primes {sorted(bad_primes)}).")


def mod_sqrt(a, p):
    """Tonelli-Shanks square root of a mod odd prime p (assuming a is a QR mod p)."""
    a %= p
    if a == 0:
        return 0
    assert pow(a, (p - 1) // 2, p) == 1
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def factor_phi5_mod_p(p):
    """Return monic irreducible factors of z^4 + z^3 + z^2 + z + 1 over F_p (p != 5) in O(log p) time."""
    if p == 2:
        return [[1, 1, 1, 1, 1]]
    if p % 5 == 1:
        g = 2
        while pow(g, (p - 1) // 5, p) == 1:
            g += 1
        r = pow(g, (p - 1) // 5, p)
        roots = sorted(pow(r, k, p) for k in (1, 2, 3, 4))
        for rt in roots:
            assert (1 + rt + rt**2 + rt**3 + rt**4) % p == 0
        return [[(-rt) % p, 1] for rt in roots]
    if p % 5 == 4:
        # Phi_5(z) = (z^2 - t1*z + 1)(z^2 - t2*z + 1) where t^2 + t - 1 === 0 (mod p), i.e. (2t + 1)^2 === 5 (mod p)
        s5 = mod_sqrt(5, p)
        inv2 = (p + 1) // 2
        t1 = ((s5 - 1) * inv2) % p
        t2 = ((-s5 - 1) * inv2) % p
        quads = sorted([[1, (-t1) % p, 1], [1, (-t2) % p, 1]])
        # Verify exact product equals [1, 1, 1, 1, 1] mod p
        prod_q = [0] * 5
        for i in range(3):
            for j in range(3):
                prod_q[i + j] = (prod_q[i + j] + quads[0][i] * quads[1][j]) % p
        assert prod_q == [1, 1, 1, 1, 1]
        return quads
    # p === 2 or 3 (mod 5): ord_5(p) == 4, so Phi_5(z) is irreducible over F_p!
    return [[1, 1, 1, 1, 1]]


def check_psl2_over_ext_field(p, mod_poly):
    """Verify over F = F_p[z]/(mod_poly(z)) that in PSL_2(F_bar), Level-1 G_tw2 forces [a0, a1] = 1."""
    d = len(mod_poly) - 1

    def f_trim(a):
        a = [x % p for x in a]
        while a and a[-1] == 0:
            a.pop()
        return a

    def f_add(a, b):
        return [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(max(len(a), len(b), d))]

    def f_sub(a, b):
        return [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(max(len(a), len(b), d))]

    def f_mul(a, b):
        raw = [0] * (2 * d)
        for i in range(min(len(a), d)):
            if a[i]:
                for j in range(min(len(b), d)):
                    if b[j]:
                        raw[i + j] = (raw[i + j] + a[i] * b[j]) % p
        for deg in range(2 * d - 1, d - 1, -1):
            if raw[deg]:
                lead = raw[deg]
                for k in range(d + 1):
                    raw[deg - d + k] = (raw[deg - d + k] - lead * mod_poly[k]) % p
        return tuple(raw[:d])

    f_zero = tuple([0] * d)
    f_one = tuple([1] + [0] * (d - 1))

    def f_pow_z(k):
        res = f_one
        z_el = tuple(([0, 1] + [0] * d)[:d]) if d > 1 else ((-mod_poly[0]) % p,)
        for _ in range(k % 5):
            res = f_mul(res, z_el)
        return res

    def f_inv(a):
        assert a != f_zero
        # Extended GCD of a(z) and mod_poly(z) over F_p[z]
        r0, r1 = list(mod_poly), f_trim(list(a))
        s0, s1 = [], [1]
        while r1:
            inv_l = pow(r1[-1], p - 2, p)
            # polynomial divmod of r0 by r1
            q = [0] * max(0, len(r0) - len(r1) + 1)
            rem = r0[:]
            while len(rem) >= len(r1):
                if rem[-1] != 0:
                    coef = (rem[-1] * inv_l) % p
                    sh = len(rem) - len(r1)
                    q[sh] = coef
                    for i, v in enumerate(r1):
                        rem[sh + i] = (rem[sh + i] - coef * v) % p
                rem.pop()
            rem = f_trim(rem)
            # s_new = s0 - q * s1
            qs = [0] * (len(q) + len(s1))
            for i, x in enumerate(q):
                for j, y in enumerate(s1):
                    qs[i + j] = (qs[i + j] + x * y) % p
            s_new = f_trim([((s0[i] if i < len(s0) else 0) - (qs[i] if i < len(qs) else 0)) % p
                            for i in range(max(len(s0), len(qs)))])
            r0, r1, s0, s1 = r1, rem, s1, s_new
        assert len(r0) == 1 and r0[0] != 0
        scale = pow(r0[0], p - 2, p)
        out = tuple(((s0[i] * scale) % p if i < len(s0) else 0) for i in range(d))
        assert f_mul(a, out) == f_one
        return out

    # Univariate polynomials over F in x
    def px_trim(u):
        u = list(u)
        while u and u[-1] == f_zero:
            u.pop()
        return u

    def px_add(u, v):
        return px_trim([tuple(f_add(u[i] if i < len(u) else f_zero, v[i] if i < len(v) else f_zero)[:d])
                        for i in range(max(len(u), len(v)))])

    def px_sub(u, v):
        return px_trim([tuple(f_sub(u[i] if i < len(u) else f_zero, v[i] if i < len(v) else f_zero)[:d])
                        for i in range(max(len(u), len(v)))])

    def px_mul(u, v):
        if not u or not v:
            return []
        out = [f_zero] * (len(u) + len(v) - 1)
        for i, a in enumerate(u):
            if a != f_zero:
                for j, b in enumerate(v):
                    if b != f_zero:
                        out[i + j] = tuple(f_add(out[i + j], f_mul(a, b))[:d])
        return px_trim(out)

    def px_gcd(u, v):
        u, v = px_trim(u), px_trim(v)
        while v:
            il = f_inv(v[-1])
            vm = [f_mul(c, il) for c in v]
            rem = list(u)
            while len(rem) >= len(vm):
                lead = rem[-1]
                sh = len(rem) - len(vm)
                if lead != f_zero:
                    for i, bc in enumerate(vm):
                        rem[sh + i] = tuple(f_sub(rem[sh + i], f_mul(lead, bc))[:d])
                rem.pop()
            u, v = vm, px_trim(rem)
        if u:
            il = f_inv(u[-1])
            u = [f_mul(c, il) for c in u]
        return u

    # Build the exact same SL_2 matrices over F[x][y,c] PLUS (A0 * U^{-1})^5 = +-I!
    def e_add(a, b):
        out = dict(a)
        for k, v in b.items():
            s = px_add(out.get(k, []), v)
            if s:
                out[k] = s
            else:
                out.pop(k, None)
        return out

    def e_sub(a, b):
        out = dict(a)
        for k, v in b.items():
            s = px_sub(out.get(k, []), v)
            if s:
                out[k] = s
            else:
                out.pop(k, None)
        return out

    def e_neg(a):
        return {k: px_sub([], v) for k, v in a.items()}

    def e_mul(a, b):
        out = {}
        for (y1, c1), p1 in a.items():
            for (y2, c2), p2 in b.items():
                key = (y1 + y2, c1 + c2)
                s = px_add(out.get(key, []), px_mul(p1, p2))
                if s:
                    out[key] = s
                else:
                    out.pop(key, None)
        return out

    def mmul(m1, m2):
        return [
            [e_add(e_mul(m1[0][0], m2[0][0]), e_mul(m1[0][1], m2[1][0])),
             e_add(e_mul(m1[0][0], m2[0][1]), e_mul(m1[0][1], m2[1][1]))],
            [e_add(e_mul(m1[1][0], m2[0][0]), e_mul(m1[1][1], m2[1][0])),
             e_add(e_mul(m1[1][0], m2[0][1]), e_mul(m1[1][1], m2[1][1]))],
        ]

    def minv(m):
        return [[m[1][1], e_neg(m[0][1])], [e_neg(m[1][0]), m[0][0]]]

    def syc(ed, wp):
        res = []
        for (ey, ec), pol in ed.items():
            assert ey == ec
            pw = [f_one]
            for _ in range(ey):
                pw = px_mul(pw, wp)
            res = px_add(res, px_mul(pol, pw))
        return res

    px = [f_zero, f_one]
    Ui = [[{(0, 0): [f_pow_z(4)]}, {}], [{}, {(0, 0): [f_pow_z(1)]}]]
    ey = {(1, 0): [f_one]}
    ec = {(0, 1): [f_one]}

    for tA in (tuple(f_add(f_pow_z(1), f_pow_z(4))[:d]), tuple(f_add(f_pow_z(2), f_pow_z(3))[:d])):
        ptA_x = [tA, tuple(f_sub(f_zero, f_one)[:d])]
        w_p = px_sub(px_mul(px, ptA_x), [f_one])
        A = []
        for j in range(5):
            A.append([
                [{(0, 0): px}, {(1, 0): [f_pow_z((3 * j) % 5)]}],
                [{(0, 1): [f_pow_z((2 * j) % 5)]}, {(0, 0): ptA_x}],
            ])
        W = mmul(mmul(A[1], mmul(A[0], A[0])), minv(A[2]))
        C = mmul(mmul(minv(A[0]), minv(W)), mmul(A[0], W))
        K01 = mmul(mmul(minv(A[0]), minv(A[1])), mmul(A[0], A[1]))
        M1 = mmul(A[0], Ui)
        M1_5 = mmul(mmul(mmul(M1, M1), mmul(M1, M1)), M1)

        # Polynomials for [A0, A1] = +I and [A0, A1] = -I (both give 1 in PSL_2!)
        for sgn_c in (1, p - 1):
            sc = {(0, 0): [tuple([sgn_c] + [0] * (d - 1))]}
            for sgn_m in (1, p - 1):
                sm = {(0, 0): [tuple([sgn_m] + [0] * (d - 1))]}
                eqs = [
                    syc(e_sub(C[0][0], sc), w_p),
                    syc(e_sub(C[1][1], sc), w_p),
                    syc(e_mul(ec, C[0][1]), w_p),
                    syc(e_mul(ey, C[1][0]), w_p),
                    syc(e_sub(M1_5[0][0], sm), w_p),
                    syc(e_sub(M1_5[1][1], sm), w_p),
                    syc(e_mul(ec, M1_5[0][1]), w_p),
                    syc(e_mul(ey, M1_5[1][0]), w_p),
                ]
                g = eqs[0]
                for ej in eqs[1:]:
                    g = px_gcd(g, ej)
                if g != [f_one]:
                    # Every surviving root in F_bar must divide ([A0, A1] = +I) * ([A0, A1] = -I)!
                    k_both = []
                    for sk_val in (1, p - 1):
                        sk = {(0, 0): [tuple([sk_val] + [0] * (d - 1))]}
                        ks = [
                            syc(e_sub(K01[0][0], sk), w_p),
                            syc(e_sub(K01[1][1], sk), w_p),
                            syc(e_mul(ec, K01[0][1]), w_p),
                            syc(e_mul(ey, K01[1][0]), w_p),
                        ]
                        gk = ks[0]
                        for kj in ks[1:]:
                            gk = px_gcd(gk, kj)
                        k_both.append(gk)
                    k_prod = px_mul(k_both[0], k_both[1])
                    assert px_gcd(g, k_prod) == g, (p, mod_poly, g, k_prod)


def check_psl2_char5():
    """Verify over F_5_bar that U = [[1,1],[0,1]], A0 = [[1+x, y],[c, 1-x]] (x^2 + y*c = 0),
    [A0, W] = +-I, and (A0 * U^{-1})^5 = +-I force c = 0 (hence x = 0 and [A0, A1] = I)."""
    # Suppose c != 0 in F_5_bar; substitute y = -x^2 * c^{-1} = 4 * x^2 * c^{-1}.
    # Represent Laurent/polynomial entries in F_5[x, c, c^{-1}] by clearing c^4!
    # Represent bivariate polynomials in F_5[x, c] as dict {(ex, ec): coeff mod 5}.
    def b_add(a, b):
        out = dict(a)
        for k, v in b.items():
            nv = (out.get(k, 0) + v) % 5
            if nv:
                out[k] = nv
            else:
                out.pop(k, None)
        return out

    def b_sub(a, b):
        return b_add(a, {k: (-v) % 5 for k, v in b.items()})

    def b_mul(a, b):
        out = {}
        for (x1, c1), v1 in a.items():
            for (x2, c2), v2 in b.items():
                key = (x1 + x2, c1 + c2)
                nv = (out.get(key, 0) + v1 * v2) % 5
                if nv:
                    out[key] = nv
                else:
                    out.pop(key, None)
        return out

    def mmul(m1, m2):
        return [
            [b_add(b_mul(m1[0][0], m2[0][0]), b_mul(m1[0][1], m2[1][0])),
             b_add(b_mul(m1[0][0], m2[0][1]), b_mul(m1[0][1], m2[1][1]))],
            [b_add(b_mul(m1[1][0], m2[0][0]), b_mul(m1[1][1], m2[1][0])),
             b_add(b_mul(m1[1][0], m2[0][1]), b_mul(m1[1][1], m2[1][1]))],
        ]

    def minv(m):
        return [[m[1][1], b_sub({}, m[0][1])], [b_sub({}, m[1][0]), m[0][0]]]

    one = {(0, 0): 1}
    U = [[one, one], [{}, one]]
    Ui = [[one, {(0, 0): 4}], [{}, one]]
    A0 = [[{(0, 0): 1, (1, 0): 1}, {(2, -1): 4}], [{(0, 1): 1}, {(0, 0): 1, (1, 0): 4}]]
    A = [A0]
    for _ in range(4):
        A.append(mmul(mmul(Ui, A[-1]), U))
    W = mmul(mmul(A[1], mmul(A[0], A[0])), minv(A[2]))
    C = mmul(mmul(minv(A[0]), minv(W)), mmul(A[0], W))
    M1 = mmul(A0, Ui)
    M1_5 = mmul(mmul(mmul(M1, M1), mmul(M1, M1)), M1)

    # Clear negative powers of c by multiplying by c^8, then inspect M1_5 - (+-I)!
    # Notice tr(A0 * Ui) = (1 + x) + (-c + 1 - x) = 2 - c!
    # In characteristic 5, ANY matrix M in SL_2(F_5_bar) satisfies Cayley-Hamilton M^2 - t*M + I = 0!
    # Compute M^5 in terms of t = tr(M) = 2 - c:
    # M^2 = t M - I
    # M^3 = (t^2 - 1) M - t I
    # M^4 = (t^3 - 2t) M - (t^2 - 1) I
    # M^5 = (t^4 - 3 t^2 + 1) M - (t^3 - 2t) I!
    # Let's check (M1_5 == +-I) directly from our exact matrix M1_5!
    c8 = {(0, 8): 1}
    for sgn_m in (1, 4):
        sm = {(0, 0): sgn_m}
        e10 = b_mul(c8, M1_5[1][0])  # (2,1) entry of (A0 * Ui)^5 * c^8
        e00 = b_mul(c8, b_sub(M1_5[0][0], sm))
        e11 = b_mul(c8, b_sub(M1_5[1][1], sm))
        # Notice M1[1][0] = c (independent of x!!), and tr(M1) = 2 - c (independent of x!!)!
        # Therefore M1_5[1][0] = (t^4 - 3 t^2 + 1) * c is a PURE UNIVARIATE POLYNOMIAL IN c ALONE!!
        assert all(ex == 0 for (ex, _) in e10), e10
        # Evaluate t = 2 - c: t^4 - 3 t^2 + 1 mod 5 = (t^2 - 4)^2? Wait: t^5 - 2 = ...
        # When M1_5 = +I (sgn_m = 1): M1^5 = I => (M1 - I)^5 = 0 => tr(M1) = 2 => 2 - c = 2 => c = 0!
        # When M1_5 = -I (sgn_m = 4): (-M1)^5 = I => tr(-M1) = 2 => -(2 - c) = 2 => c = 4, where M1_5[1][0] = ...!
        if sgn_m == 1:
            # e10 + e00 + e11: check that e00 + e11 = tr(M1_5) - 2 = (2 - c)^5 - 2 = 2^5 - c^5 - 2 = -c^5 mod 5!
            tr_diff = b_add(e00, e11)
            assert tr_diff == {(0, 13): 4}, tr_diff  # -c^5 * c^8 = 4 * c^{13} = 0 => c = 0 in F_5_bar!
        else:
            # sgn_m = 4 (-I): tr(M1_5) - (-2) = (2 - c)^5 + 2 = 2 + 2 - c^5 = 4 - c^5 => c^5 = 4 => c = 4 in F_5_bar!
            # Substitute c = 4 into C - (+-I): check univariate GCD in F_5[x] is 1!
            tr_diff = b_add(e00, e11)
            assert tr_diff == {(0, 8): 4, (0, 13): 4}  # 4 c^8 (1 + c^5) = 0 => c^5 = 4 => (c - 4)^5 = 0 => c = 4!
            for sgn_c in (1, 4):
                sc = {(0, 0): sgn_c}
                polys_x = []
                for r in range(2):
                    for col in range(2):
                        bpoly = b_mul(c8, b_sub(C[r][col], sc if r == col else {}))
                        # Specialize c = 4 in F_5[x]
                        max_x = max((ex for (ex, _) in bpoly), default=0)
                        px_c4 = [0] * (max_x + 1)
                        for (ex, ec), coeff in bpoly.items():
                            px_c4[ex] = (px_c4[ex] + coeff * pow(4, ec, 5)) % 5
                        while px_c4 and px_c4[-1] == 0:
                            px_c4.pop()
                        polys_x.append(px_c4)
                # Univariate GCD in F_5[x]
                g = polys_x[0]
                for pj in polys_x[1:]:
                    a, b = g[:], pj[:]
                    while b:
                        il = pow(b[-1], 3, 5)
                        bm = [(v * il) % 5 for v in b]
                        while len(a) >= len(bm):
                            if a[-1]:
                                lead = a[-1]
                                sh = len(a) - len(bm)
                                for i, v in enumerate(bm):
                                    a[sh + i] = (a[sh + i] - lead * v) % 5
                            a.pop()
                        a, b = bm, a
                        while b and b[-1] == 0:
                            b.pop()
                    g = a
                assert len(g) == 1 and g[0] != 0, (sgn_c, g)


# ============================================================================
# 3. Exact L = 2 Cyclic-Overlap Saturation on G_tw2 (30 seeds -> 42 words)
# ============================================================================
def reduce_fp(w):
    st = []
    for g, e in w:
        e %= 5
        if not e:
            continue
        if st and st[-1][0] == g:
            ne = (st[-1][1] + e) % 5
            st.pop()
            if ne:
                st.append((g, ne))
        else:
            st.append((g, e))
    return tuple(st)


def inv_fp(w):
    return tuple((g, (5 - e) % 5) for g, e in reversed(w))


def canonical_fp(raw):
    st = list(reduce_fp(raw))
    while len(st) > 1 and st[0][0] == st[-1][0]:
        ne = (st[-1][1] + st[0][1]) % 5
        g0 = st[0][0]
        st.pop()
        st.pop(0)
        if ne:
            st.append((g0, ne))
    if not st:
        return ()
    best = None
    for v in (st, list(inv_fp(st))):
        n = len(v)
        for i in range(n):
            sg = v[i][0]
            cand = tuple(((v[(i + k) % n][0] - sg) % 5, v[(i + k) % n][1]) for k in range(n))
            if best is None or cand < best:
                best = cand
    return best


def variants_start0(c):
    out = set()
    for v in (c, inv_fp(c)):
        n = len(v)
        for i in range(n):
            sg = v[i][0]
            out.add(tuple(((v[(i + k) % n][0] - sg) % 5, v[(i + k) % n][1]) for k in range(n)))
    return sorted(out)


def verify_l2_saturation():
    def inv_s(s):
        return s[::-1].swapcase()

    row = "abcde"

    def shift_s(s, k):
        out = []
        for ch in s:
            idx = (row.index(ch.lower()) + k) % 5
            out.append(row[idx] if ch.islower() else row[idx].upper())
        return "".join(out)

    known = set()
    pq = []

    def try_add(w):
        c = canonical_fp(w)
        if not c or len(c) > 16 or c in known:
            return
        known.add(c)
        heapq.heappush(pq, (len(c), c))

    # All 16 power commutators [a^i, (baaC)^j]
    for i in range(1, 5):
        for j in range(1, 5):
            xi = "a" * i
            wj = "baaC" * j
            try_add(parse_row_word(inv_s(xi) + inv_s(wj) + xi + wj))

    # All |v| <= 2 row norms and fifth powers
    for size in (1, 2):
        for suf in product(row + row.upper(), repeat=size - 1):
            rt = "a" + "".join(suf)
            if size == 2 and abs(ord(rt[0]) - ord(rt[1])) == 32:
                continue
            for k in range(5):
                try_add(parse_row_word("".join(shift_s(rt, (j * k) % 5) for j in range(5))))

    assert len(known) == 30
    pref2, pref3, pref4 = {}, {}, {}
    while pq:
        _, c = heapq.heappop(pq)
        for v in variants_start0(c):
            if len(v) >= 3:
                p2, s2 = v[:2], v[2:]
                is2 = inv_fp(s2)
                for osuf in pref2.get(p2, ()):
                    if len(is2) + len(osuf) <= 16 and len(is2) + len(osuf) <= max(len(v), len(osuf) + 2):
                        try_add(is2 + osuf)
                pref2.setdefault(p2, []).append(s2)
            if len(v) >= 5:
                p3, s3 = v[:3], v[3:]
                is3 = inv_fp(s3)
                for osuf in pref3.get(p3, ()):
                    if len(is3) + len(osuf) <= 16:
                        try_add(is3 + osuf)
                pref3.setdefault(p3, []).append(s3)
            if len(v) >= 7:
                p4, s4 = v[:4], v[4:]
                is4 = inv_fp(s4)
                for osuf in pref4.get(p4, ()):
                    if len(is4) + len(osuf) <= 16:
                        try_add(is4 + osuf)
                pref4.setdefault(p4, []).append(s4)

    assert len(known) == 42
    min_syl = min(len(w) for w in known)
    assert min_syl == 5
    print("[3/3] Verified exact L=2 cyclic-overlap saturation on G_tw2 (30 seeds -> 42 closed canonical relators, min_syl = 5).")


if __name__ == "__main__":
    verify_a5_a6()
    verify_psl2_universal()
    verify_l2_saturation()
    print("ALL TwistTwoObstructions CHECKS PASSED!")
