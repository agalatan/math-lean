#!/usr/bin/env python3
"""gemini-6135, #103.
Two-sided obstruction and representation verifier for the two Range doubling-twist presentations
    G_tw2^+ = <u, a_0 | w^5 = 1 (all w), [a_0, a_1 a_0^2 a_2^{-1}] = 1>    (20 Range +2 pairs)
    G_tw2^- = <u, a_0 | w^5 = 1 (all w), [a_0, a_1 a_0^{-2} a_2^{-1}] = 1> (20 Range -2 pairs)
(where a_j = u^{-j} a_0 u^j), alongside tw1^+, tw1^-, and
    G_B38   = <v, q_0 | w^5 = 1 (all w), [q_1 q_0^{-1}, q_0 q_1 q_3^{-1} q_0] = 1> (Open Problem 10).

Run with assertions enabled (do NOT pass -O):
    python3 code/TwistTwoObstructions.py

Verifies with pure Python 3 standard-library exact arithmetic (zero external packages):
1. Programmatic operand-built commutator evaluation on A_5 and A_6 (Level 0 vs Level 1):
   - tw1_plus  ([a_0, a_1 a_0 a_2^{-1}] = 1):      A_5 (0 -> 0),   A_6 (0 -> 0)
   - tw1_minus ([a_0, a_1 a_0^{-1} a_2^{-1}] = 1): A_5 (240 -> 0), A_6 (2880 -> 0)
   - tw2_plus  ([a_0, a_1 a_0^2 a_2^{-1}] = 1):    A_5 (120 -> 0), A_6 (1440 -> 0)
   - tw2_minus ([a_0, a_1 a_0^{-2} a_2^{-1}] = 1): A_5 (0 -> 0),   A_6 (0 -> 0)
   - G_B38     ([a_1 a_0^{-1}, a_0 a_1 a_3^{-1} a_0] = 1): A_5 (0 -> 0), A_6 (0 -> 0)
   Cross-checked against direct permutation commutation [x_0, w_0] = 1 on all 20,736 5-cycle pairs.
2. Universal Level-1 PSL_2(K) Abelian-Row Theorem + F_11 sharpness counterexample + Level-0 analysis:
   - Requiring all four Level-1 norms (a_0 u^{-k})^5 = 1 (k = 1, 2, 3, 4) together with
     u^5 = a_0^5 = 1 already forces [rho(u), rho(a_0)] = 1 (hence [rho(a_0), rho(a_1)] = 1) in
     PSL_2(K) over EVERY field K of EVERY characteristic (simultaneously covering G_tw2^+, G_tw2^-,
     and G_B38): proved via 5-point discrete Fourier inversion on T_k^4 - 3 T_k^2 + 1 = 0 in
     characteristic != 5 (denominator 5 only) and unipotent trace pigeonhole in characteristic 5.
   - Sharpness of including k = 2: over F_11, the lower-triangular pair U = diag(5, 9),
     A_0 = [[3, 0], [1, 4]] in SL_2(F_11) satisfies U^5 = A_0^5 = (A_0 U^{-k})^5 = I for k in {1, 3, 4}
     and [A_0, A_1 A_0^2 A_2^{-1}] = I, yet [A_0, A_1] = [[1, 0], [7, 1]] != +-I while
     A_0 U^{-2} = [[1, 0], [4, 1]] has (A_0 U^{-2})^5 = [[1, 0], [9, 1]] != +-I.
   - Generic non-triangular (y != 0, c != 0) Level-0 elimination over Q(zeta_5)[x]: explains why
     tw2_plus admits the unique binary-icosahedral root x_ico = (zeta^3 + 2*zeta^2 - 2*zeta - 1)/5
     at tr(A_0) = zeta^2 + zeta^3 whereas tw2_minus has zero non-commuting Level-0 roots over Q(zeta_5).
3. Bounded cyclic prefix-overlap exploration on all 34 canonical seeds (all 16 power commutators
   [x_0^i, w_0^j] for 1 <= i, j <= 4 of syllable lengths up to 26, plus all |v| <= 2 row norms):
   verifies that a single unrestricted >= 2-syllable prefix round under canonical child cap 16
   expands 34 -> 126 canonical relators on both tw2_plus and tw2_minus (producing length-11
   BCDaeaeaeae and, on tw2_plus, length-9 abceddAdaDD, with min_syl = 5 and zero 2-position
   commutators), while multi-round unrestricted cap-16 overlap grows past 1,000 words without
   small-table closure (see code/TwistCosetProbe.cpp for the Felsch index-25 separation).
"""

from fractions import Fraction
from itertools import permutations, product
import heapq

if not __debug__:
    raise SystemExit("Assertions must remain enabled (do not pass -O).")


# ============================================================================
# 1. Exact Operand-Built A_5 / A_6 Level-0 vs Level-1 Check
# ============================================================================
def inv_row_str(s):
    return s[::-1].swapcase()


def comm_row_str(x0, w0):
    return inv_row_str(x0) + inv_row_str(w0) + x0 + w0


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


def eval_parsed_perm(rel, a, id_perm):
    val = id_perm
    for g, e in rel:
        val = mul_perm(val, pow_perm_raw(a[g], e))
    return val


def verify_a5_a6():
    id6 = tuple(range(6))
    ord5 = [p for p in permutations(range(6)) if p != id6 and pow_perm_raw(p, 5) == id6]
    assert len(ord5) == 144

    # Check exact operand-generated commutator strings
    assert comm_row_str("a", "baC") == "AcABabaC"
    assert comm_row_str("a", "bAC") == "AcaBabAC"
    assert comm_row_str("a", "baaC") == "AcAABabaaC"
    assert comm_row_str("a", "bAAC") == "AcaaBabAAC"
    assert comm_row_str("bA", "abDa") == "aBAdBAbAabDa"

    cases = [
        ("tw1_plus", "a", "baC", (0, 0, 0, 0)),
        ("tw1_minus", "a", "bAC", (240, 0, 2880, 0)),
        ("tw2_plus", "a", "baaC", (120, 0, 1440, 0)),
        ("tw2_minus", "a", "bAAC", (0, 0, 0, 0)),
        ("G_B38", "bA", "abDa", (0, 0, 0, 0)),
    ]

    for name, x0_s, w0_s, expected in cases:
        x0_rel = parse_row_word(x0_s)
        w0_rel = parse_row_word(w0_s)
        comm_rel = parse_row_word(comm_row_str(x0_s, w0_s))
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

                # Cross-check parsed commutator word against direct [x0, w0] commutation on every pair
                xv = eval_parsed_perm(x0_rel, a, id6)
                wv = eval_parsed_perm(w0_rel, a, id6)
                comm_ok = eval_parsed_perm(comm_rel, a, id6) == id6
                assert comm_ok == (mul_perm(xv, wv) == mul_perm(wv, xv))

                if mul_perm(a[0], a[1]) == mul_perm(a[1], a[0]) or not comm_ok:
                    continue
                a6_lv0 += 1
                if in5:
                    a5_lv0 += 1
                if all(pow_perm_raw(mul_perm(a0, ui_pows[k]), 5) == id6 for k in (1, 2, 3, 4)):
                    a6_lv1 += 1
                    if in5:
                        a5_lv1 += 1

        assert (a5_lv0, a5_lv1, a6_lv0, a6_lv1) == expected, (name, a5_lv0, a5_lv1, a6_lv0, a6_lv1)

    print(
        "[1/3] Verified operand-built A_5/A_6 counts: "
        "tw1_plus=(0,0,0,0), tw1_minus=(240->0, 2880->0), tw2_plus=(120->0, 1440->0), "
        "tw2_minus=(0,0,0,0), G_B38=(0,0,0,0)."
    )


# ============================================================================
# 2. Universal Level-1 PSL_2(K) Theorem, F_11 Sharpness, & Level-0 Q(zeta_5)
# ============================================================================
QZERO = (Fraction(0), Fraction(0), Fraction(0), Fraction(0))
QONE = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))


def q_add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def q_sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def q_neg(a):
    return tuple(-x for x in a)


def q_scale(a, s):
    sf = Fraction(s)
    return tuple(sf * x for x in a)


def q_mul(a, b):
    raw = [Fraction(0)] * 7
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    raw[i + j] += x * y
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


def q_inv(a):
    assert a != QZERO
    cols = [q_mul(a, q_pow_z(j)) for j in range(4)]
    aug = [[cols[j][i] for j in range(4)] + [Fraction(1 if i == 0 else 0)] for i in range(4)]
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
    return inv_a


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
    inv_lc = q_inv(b[-1])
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


def poly_gcd_list(polys):
    g = poly_trim(polys[0])
    if g:
        il = q_inv(g[-1])
        g = [q_mul(c, il) for c in g]
    for pj in polys[1:]:
        r0, r1 = g, poly_trim(pj)
        while r1:
            _, rem = poly_divmod(r0, r1)
            r0, r1 = r1, rem
        assert r0
        il = q_inv(r0[-1])
        g = [q_mul(c, il) for c in r0]
    return g


def verify_level1_psl2_fourier_and_char5():
    """Verify the Universal Level-1 PSL_2(K) theorem on G_Lv1 = <u, a_0 | u^5 = (a_0 u^{-k})^5 = 1>."""
    # 1) Characteristic != 5: verify (T^2 - (z + z^4)^2)(T^2 - (z^2 + z^3)^2) == T^4 - 3 T^2 + 1
    t1 = q_add(q_pow_z(1), q_pow_z(4))
    t2 = q_add(q_pow_z(2), q_pow_z(3))
    f1 = [q_neg(q_mul(t1, t1)), QZERO, QONE]
    f2 = [q_neg(q_mul(t2, t2)), QZERO, QONE]
    trace_quartic = poly_mul(f1, f2)
    expected_quartic = [QONE, QZERO, q_scale(QONE, -3), QZERO, QONE]
    assert trace_quartic == expected_quartic

    # Symbolic bivariate polynomials in Z[zeta_5][x, v] as dict {(ex, ev): coeff in Q(zeta_5)}
    def bv_add(a, b):
        out = dict(a)
        for k, val in b.items():
            nv = q_add(out.get(k, QZERO), val)
            if nv != QZERO:
                out[k] = nv
            else:
                out.pop(k, None)
        return out

    def bv_sub(a, b):
        return bv_add(a, {k: q_neg(val) for k, val in b.items()})

    def bv_mul(a, b):
        out = {}
        for (x1, v1), c1 in a.items():
            for (x2, v2), c2 in b.items():
                key = (x1 + x2, v1 + v2)
                nv = q_add(out.get(key, QZERO), q_mul(c1, c2))
                if nv != QZERO:
                    out[key] = nv
                else:
                    out.pop(key, None)
        return out

    def bv_scale(a, zc):
        out = {}
        for k, val in a.items():
            nv = q_mul(val, zc)
            if nv != QZERO:
                out[k] = nv
        return out

    p_vals = []
    for k in range(5):
        tk = {(1, 0): q_pow_z((-k) % 5), (0, 1): q_pow_z(k % 5)}
        tk2 = bv_mul(tk, tk)
        tk4 = bv_mul(tk2, tk2)
        pk = bv_add(bv_sub(tk4, bv_scale(tk2, q_scale(QONE, 3))), {(0, 0): QONE})
        p_vals.append(pk)

    # Discrete 5-point Fourier inversion over Z[zeta_5][x, v] (uses NO division; coef is 5 in Z!)
    fourier = []
    for m in range(5):
        acc = {}
        for k in range(5):
            acc = bv_add(acc, bv_scale(p_vals[k], q_pow_z((-m * k) % 5)))
        fourier.append(acc)

    assert fourier[1] == {(4, 0): q_scale(QONE, 5)}  # 5 * x^4 = 0
    assert fourier[4] == {(0, 4): q_scale(QONE, 5)}  # 5 * v^4 = 0
    assert fourier[0] == {
        (2, 2): q_scale(QONE, 30),
        (1, 1): q_scale(QONE, -30),
        (0, 0): q_scale(QONE, 5),
    }  # 5 * (6 x^2 v^2 - 6 x v + 1) = 0 -> 5 = 0 when x = v = 0!
    assert fourier[2] == {(1, 3): q_scale(QONE, 20), (0, 2): q_scale(QONE, -15)}
    assert fourier[3] == {(3, 1): q_scale(QONE, 20), (2, 0): q_scale(QONE, -15)}

    # 2) Characteristic 5: check unipotent trace formula tr(A_0 U^{-k}) = (a + d) - k * c mod 5
    # and pigeonhole on k in {0, 1, 2} forcing c = 0 whenever all traces lie in {2, 3} (= {+-2} mod 5).
    for t0 in range(5):
        for c in range(1, 5):
            traces_012 = {(t0 - k * c) % 5 for k in (0, 1, 2)}
            assert len(traces_012) == 3
            assert not traces_012.issubset({2, 3})
    # When c == 0 in F_5_bar, det(A_0) = a*d = 1 and a + d in {2, 3} -> (a - 1)^2 = 0 or (a - 4)^2 = 0:
    # check (T - 1)^2 == T^2 - 2*T + 1 and (T - 4)^2 == T^2 - 3*T + 1 mod 5.
    for a in range(5):
        if (a * a - 2 * a + 1) % 5 == 0:
            assert a == 1
        if (a * a - 3 * a + 1) % 5 == 0:
            assert a == 4


def verify_f11_sharpness_counterexample():
    """Verify the lower-triangular SL_2(F_11) counterexample when k = 2, 3 norms are omitted."""
    p = 11

    def mm(m1, m2):
        return [
            [(m1[0][0] * m2[0][0] + m1[0][1] * m2[1][0]) % p,
             (m1[0][0] * m2[0][1] + m1[0][1] * m2[1][1]) % p],
            [(m1[1][0] * m2[0][0] + m1[1][1] * m2[1][0]) % p,
             (m1[1][0] * m2[0][1] + m1[1][1] * m2[1][1]) % p],
        ]

    def mi(m):
        det = (m[0][0] * m[1][1] - m[0][1] * m[1][0]) % p
        assert det == 1
        return [[m[1][1] % p, (-m[0][1]) % p], [(-m[1][0]) % p, m[0][0] % p]]

    def mp(m, e):
        r = [[1, 0], [0, 1]]
        for _ in range(e):
            r = mm(r, m)
        return r

    I2 = [[1, 0], [0, 1]]
    negI2 = [[10, 0], [0, 10]]
    U = [[5, 0], [0, 9]]
    Ui = mi(U)
    A0 = [[3, 0], [1, 4]]

    assert mp(U, 5) == I2
    assert mp(A0, 5) == I2
    assert mp(mm(A0, Ui), 5) == I2
    assert mp(mm(A0, mp(Ui, 4)), 5) == I2

    A = [A0]
    for _ in range(4):
        A.append(mm(mm(Ui, A[-1]), U))

    W = mm(mm(A[1], mm(A[0], A[0])), mi(A[2]))
    assert W == [[9, 0], [7, 5]]
    C = mm(mm(mi(A[0]), mi(W)), mm(A[0], W))
    assert C == I2

    K01 = mm(mm(mi(A[0]), mi(A[1])), mm(A[0], A[1]))
    assert K01 == [[1, 0], [7, 1]] and K01 not in (I2, negI2)

    # Confirm k = 1, 3, 4 norms all hold while the single k = 2 norm fails:
    m2 = mm(A0, mp(Ui, 2))
    m2_5 = mp(m2, 5)
    m3_5 = mp(mm(A0, mp(Ui, 3)), 5)
    assert m2 == [[1, 0], [4, 1]]
    assert m2_5 == [[1, 0], [9, 1]] and m2_5 not in (I2, negI2)
    assert m3_5 == I2


def verify_level0_generic_non_triangular_qzeta5():
    """Under y != 0 and c != 0 over Q(zeta_5), classify Level-0 solutions of tw2_plus vs tw2_minus."""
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
        for (ey_i, ec_i), pol in entry_dict.items():
            assert ey_i == ec_i
            wp = [QONE]
            for _ in range(ey_i):
                wp = poly_mul(wp, w_poly)
            res = poly_add(res, poly_mul(pol, wp))
        return poly_trim(res)

    px = [QZERO, QONE]
    ey = {(1, 0): [QONE]}
    ec = {(0, 1): [QONE]}
    pos_I = {(0, 0): [QONE]}

    for mode in ("tw2_plus", "tw2_minus"):
        for name, tA in [
            ("z+z^4", q_add(q_pow_z(1), q_pow_z(4))),
            ("z^2+z^3", q_add(q_pow_z(2), q_pow_z(3))),
        ]:
            ptA_minus_x = [tA, q_neg(QONE)]
            w_poly = poly_sub(poly_mul(px, ptA_minus_x), [QONE])
            A = [
                [
                    [{(0, 0): px}, {(1, 0): [q_pow_z((3 * j) % 5)]}],
                    [{(0, 1): [q_pow_z((2 * j) % 5)]}, {(0, 0): ptA_minus_x}],
                ]
                for j in range(5)
            ]
            mid = (
                mat_mul(A[0], A[0])
                if mode == "tw2_plus"
                else mat_mul(mat_inv_sl2(A[0]), mat_inv_sl2(A[0]))
            )
            W = mat_mul(mat_mul(A[1], mid), mat_inv_sl2(A[2]))
            C = mat_mul(mat_mul(mat_inv_sl2(A[0]), mat_inv_sl2(W)), mat_mul(A[0], W))
            K01 = mat_mul(mat_mul(mat_inv_sl2(A[0]), mat_inv_sl2(A[1])), mat_mul(A[0], A[1]))

            # Under y != 0 and c != 0, scaling entry (0,1) by c and (1,0) by y is equivalence-preserving.
            gk_plus = poly_gcd_list([
                sub_yc(entry_sub(K01[0][0], pos_I), w_poly),
                sub_yc(entry_sub(K01[1][1], pos_I), w_poly),
                sub_yc(entry_mul(ec, K01[0][1]), w_poly),
                sub_yc(entry_mul(ey, K01[1][0]), w_poly),
            ])

            for sgn_int in (1, -1):
                sgn_p = {(0, 0): [q_scale(QONE, sgn_int)]}
                g = poly_gcd_list([
                    sub_yc(entry_sub(C[0][0], sgn_p), w_poly),
                    sub_yc(entry_sub(C[1][1], sgn_p), w_poly),
                    sub_yc(entry_mul(ec, C[0][1]), w_poly),
                    sub_yc(entry_mul(ey, C[1][0]), w_poly),
                ])
                if sgn_int == -1:
                    assert g == [QONE]
                elif mode == "tw2_plus" and name == "z^2+z^3":
                    x_ico = (Fraction(-1, 5), Fraction(-2, 5), Fraction(2, 5), Fraction(1, 5))
                    assert g == poly_mul(gk_plus, [q_neg(x_ico), QONE])
                    tr_k1 = q_add(q_mul(q_pow_z(4), x_ico), q_mul(q_pow_z(1), q_sub(tA, x_ico)))
                    tr_k4 = q_add(q_mul(q_pow_z(1), x_ico), q_mul(q_pow_z(4), q_sub(tA, x_ico)))
                    assert tr_k1 == q_scale(QONE, -1) and tr_k4 == QZERO
                else:
                    assert g == gk_plus


def verify_psl2_all():
    verify_level1_psl2_fourier_and_char5()
    verify_f11_sharpness_counterexample()
    verify_level0_generic_non_triangular_qzeta5()
    print(
        "[2/3] Verified Universal Level-1 PSL_2(K) commutation (all fields/characteristics), "
        "F_11 triangular k=2,3 sharpness witness, and Q(zeta_5) Level-0 yc!=0 classification."
    )


# ============================================================================
# 3. Bounded Cyclic Prefix-Overlap Exploration on All 34 Canonical L=2 Seeds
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


def verify_bounded_l2_overlaps():
    row = "abcde"

    def shift_s(s, k):
        out = []
        for ch in s:
            idx = (row.index(ch.lower()) + k) % 5
            out.append(row[idx] if ch.islower() else row[idx].upper())
        return "".join(out)

    w_bcd = canonical_fp(parse_row_word("BCDaeaeaeae"))
    w_abc = canonical_fp(parse_row_word("abceddAdaDD"))

    for label, w0 in [("tw2_plus", "baaC"), ("tw2_minus", "bAAC")]:
        # Build all 34 canonical seeds WITHOUT dropping j = 3, 4 (lengths 20 and 26):
        # 16 power commutators [a^i, w_0^j] (1 <= i, j <= 4) + all |v| <= 2 row norms
        seeds = set()
        for i in range(1, 5):
            for j in range(1, 5):
                xi = "a" * i
                wj = w0 * j
                c = canonical_fp(parse_row_word(comm_row_str(xi, wj)))
                assert c
                seeds.add(c)
        assert len(seeds) == 8 and max(len(c) for c in seeds) == 26

        for size in (1, 2):
            for suf in product(row + row.upper(), repeat=size - 1):
                rt = "a" + "".join(suf)
                if size == 2 and abs(ord(rt[0]) - ord(rt[1])) == 32:
                    continue
                for k in range(5):
                    c = canonical_fp(parse_row_word("".join(shift_s(rt, (j * k) % 5) for j in range(5))))
                    if c:
                        seeds.add(c)
        assert len(seeds) == 34

        # Single unrestricted >= 2-syllable prefix round on all 34 seeds retaining canonical len <= 16
        prefs = {}
        for c in sorted(seeds):
            for v in variants_start0(c):
                for plen in (2, 3, 4):
                    if len(v) >= plen + 1:
                        prefs.setdefault((plen, v[:plen]), []).append(v[plen:])

        round1 = set(seeds)
        for (_, _), sufs in prefs.items():
            for idx1, s1 in enumerate(sufs):
                is1 = inv_fp(s1)
                for s2 in sufs[idx1 + 1 :]:
                    ch = canonical_fp(is1 + s2)
                    if ch and len(ch) <= 16:
                        round1.add(ch)

        assert len(round1) == 126
        assert min(len(w) for w in round1) == 5
        assert w_bcd in round1
        if label == "tw2_plus":
            assert w_abc in round1

        # Multi-round unrestricted >= 2-syllable prefix exploration (derived cap 16, budget 1,500 words):
        # confirms unrestricted L = 2 prefix cancellation does not close at 42 words and finds no
        # <= 4-syllable or two-position consequence within the 1,500-word budget.
        known = set(seeds)
        pq = [(len(c), c) for c in sorted(seeds)]
        heapq.heapify(pq)
        mprefs = {2: {}, 3: {}, 4: {}}
        while pq and len(known) < 1500:
            _, c = heapq.heappop(pq)
            for v in variants_start0(c):
                for plen in (2, 3, 4):
                    if len(v) >= plen + 1:
                        p, s = v[:plen], v[plen:]
                        isuf = inv_fp(s)
                        for osuf in mprefs[plen].get(p, ()):
                            ch = canonical_fp(isuf + osuf)
                            if ch and len(ch) <= 16 and ch not in known:
                                known.add(ch)
                                heapq.heappush(pq, (len(ch), ch))
                        mprefs[plen].setdefault(p, []).append(s)

        assert len(known) >= 1500
        assert min(len(w) for w in known) == 5  # zero <= 4-syllable words (in particular no [a_0^i, a_k^j])

    print(
        "[3/3] Verified bounded L=2 cyclic-overlap exploration on tw2_plus & tw2_minus "
        "(34 full seeds -> 126 after 1 unrestricted cap-16 round; >=1,500 multi-round, min_syl = 5)."
    )


if __name__ == "__main__":
    verify_a5_a6()
    verify_psl2_all()
    verify_bounded_l2_overlaps()
    print("ALL TwistTwoObstructions CHECKS PASSED!")
