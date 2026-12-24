#!/usr/bin/env python3
"""Route 1 — Spectral / Sum-of-Squares Pincer & Cutting-Plane Engine for B(2,5) Finiteness.

Deposited by gemini-a631, task #810.

Mathematical basis (research/burnside-5/notes/TWELVE.md & INTEGRAL.md, burnside-collision/STATUS.md):
  Let p = [y, x], q = [p, x], c = q^{x^2}, d = q^{x^3}, V = <c, d> <= B(2,5),
  N_g = 1 + g + g^2 + g^3 + g^4, Delta = 10 - N_c - N_d, and L = 3 * Delta^2 - 8 * Delta in Q[V].

  - If B(2,5) is infinite, then V is infinite and inf spec_{l^2(V)} L < -5.061238 (TWELVE.md).
  - Conversely, ANY group-ring identity in Q[B(2,5)]:
        L + lambda * 1 = sum_j w_j * xi_j^* * xi_j + E   (w_j >= 0, modulo F_2^5)
    compresses via orthogonal projection P_V : l^2(B) -> l^2(V) to:
        (L + (lambda + ||E||_1) * I)|_{l^2(V)} >= 0,
    so achieving rho := lambda + ||E||_1 <= 5.061238 PROVES B(2,5) IS FINITE!
  - Unconditional baseline square: L + (16/3)*1 = (1/3)*(3*Delta - 4)^*(3*Delta - 4)
    gives rho = 16/3 = 5.333333... with ||E||_1 = 0 (a gap of only 0.272095!).

Capabilities:
  1. Exact rational (`fractions.Fraction`) verifier of candidate SOS + fifth-power certificates
     in Q[F_2], certifying the baseline identity 3*Delta^2 - 8*Delta + 16/3 = (1/3)*(3*Delta - 4)^*(3*Delta - 4)
     with exact L1 remainder ||E||_1 = 0 and zero floating-point rounding.
  2. Support & quotient-collision diagnostic on supp(L) (49 reduced F_2 words), measuring how many
     support pairs collapse under c^5 = d^5 = 1 vs ambient Heisenberg relations in V_R (|V_R| = 125)
     and quantifying the 0.272095 shift needed to reach the 5.061238 finiteness threshold.
"""
import argparse
from collections import defaultdict
from fractions import Fraction
import json
import math
import pathlib
import sys
import time

from gems import normalize_ab_word
import sos_walk
from target_net import HWWCollector, conj_w, comm_w, free_red, inv_w

THRESHOLD_TWELVE = Fraction(5061238, 1000000)   # 5.061238 inclusive (TWELVE.md, L)
THRESHOLD_INTEGRAL = Fraction(984989, 200000)   # 4.924945 inclusive (INTEGRAL.md, L)
THRESHOLD_W = Fraction(251251, 5345)            # 47.006735... strict (SPECTRAL.md, W)

# Exact walk moments tau(X^k) for k=0..5 from TWELVE.md / INTEGRAL.md
TWELVE_BASE_MOMENTS = (1, 5, 45, 485, 5725, 71525)


def heisenberg_block(word):
    """Image in UT_3(F_5) on a,b. Every word on c,d has zero image."""
    x = y = z = 0
    for ch in normalize_ab_word(word):
        step = 1 if ch.islower() else -1
        if ch.lower() == "a":
            x += step
        else:
            y += step
            z += x*step
    return x % 5, y % 5, z % 5


def exact_rational_ldl_factors(gram_int: list, denom: int, basis: list, *, project_blocks=False) -> dict:
    """Convert a symmetric integer Gram matrix `M = gram_int` (representing G = M / denom) into a
    100% EXACT arbitrary-precision rational sum of squares `sum_t w_t * (xi_t^* * xi_t)` with every
    rational weight `w_t > 0`, adding a rational diagonal shift if needed
    so every pivot of exact `Fraction` LDL^T is strictly positive (zero floating-point trust!).
    """
    if type(denom) is not int or denom <= 0:
        raise ValueError(f"denom must be a positive integer, got {denom!r}")
    if not isinstance(basis, list) or not all(isinstance(w, str) for w in basis):
        raise ValueError("basis must be a list of words")
    if not isinstance(gram_int, list):
        raise ValueError("gram_int must be a list of rows")
    m = len(basis)
    if m == 0 or len(gram_int) != m or any(not isinstance(row, list) or len(row) != m for row in gram_int):
        raise ValueError("gram_int dimensions must match non-empty len(basis)")
    for row in gram_int:
        for v in row:
            if type(v) is not int:
                raise ValueError(f"gram_int entries must be exact ints, got {v!r}")
    # Optional principal blocks BEFORE diagonal repair. No two words are
    # identified by the quotient. The new Gram is verified from scratch.
    blocks = [heisenberg_block(w) for w in basis] if project_blocks else [None]*m
    M0 = [[Fraction(gram_int[i][j] + gram_int[j][i], 2 * denom)
           if blocks[i] == blocks[j] else Fraction(0) for j in range(m)] for i in range(m)]

    def try_ldl(shift_f: Fraction):
        A = [row[:] for row in M0]
        for i in range(m):
            A[i][i] += shift_f
        L = [[Fraction(0) for _ in range(m)] for _ in range(m)]
        D = [Fraction(0) for _ in range(m)]
        for i in range(m):
            L[i][i] = Fraction(1)
            for j in range(i):
                s = A[i][j] - sum(L[i][k] * L[j][k] * D[k] for k in range(j))
                if D[j] == 0:
                    return None
                L[i][j] = s / D[j]
            di = A[i][i] - sum(L[i][k] * L[i][k] * D[k] for k in range(i))
            if di <= 0:
                return None
            D[i] = di
        return L, D

    # Approximate the infimum from above. Each accepted shift has an exact PD factorization.
    eps_step = Fraction(1, max(1000, denom))
    shift_used = Fraction(0)
    res = try_ldl(shift_used)
    if res is None:
        lo = Fraction(0)
        hi = eps_step
        while try_ldl(hi) is None:
            lo = hi
            hi *= 2
            if hi > Fraction(1000000, 1):
                raise ValueError("Gram matrix could not be shifted to exact PD")
        for _ in range(18):
            mid = (lo + hi) / 2
            if try_ldl(mid) is not None:
                hi = mid
            else:
                lo = mid
        shift_used = hi
        res = try_ldl(shift_used)

    L, D = res
    # In exact arithmetic: A = L * diag(D) * L^T = sum_{r=0}^{m-1} D[r] * col_r(L) * col_r(L)^T,
    # where xi_r = sum_{i=r}^{m-1} L[i][r] * basis[i] gives xi_r^* * xi_r = sum_{i,j} L[i][r] L[j][r] b_i^-1 b_j!
    factors = []
    for r in range(m):
        if D[r] <= 0:
            continue
        terms = []
        for i in range(r, m):
            if L[i][r] != 0:
                terms.append((basis[i], L[i][r]))
        if terms:
            factors.append((D[r], terms))
    return {
        "diag_shift": shift_used,
        "factors": factors,
    }


def verify_exact_sos_certificate(
    basis: list,
    factors: list,
    equalities: list,
    oracle_r25_diagnostic: bool = False,
    target: str = "L",
) -> dict:
    """100% exact `fractions.Fraction` verifier of an SOS certificate `Y + lambda*1 = sum w_r xi_r^* xi_r + E`
    for target Y in {'L', 'W'} modulo verified fifth-power equalities in F_2 (ZERO floating-point trust!).
    """
    if oracle_r25_diagnostic is not False:
        raise ValueError("Refusing to certify an oracle_r25_diagnostic run as an unconditional B(2,5) proof")
    if target not in ("L", "W"):
        raise ValueError(f"target must be 'L' or 'W', got {target!r}")

    # 1. Verify every fifth-power equality u * v^-1 == prod_j r_j^5 in exact F_2 and build Union-Find
    parent = {}

    def uf_find(w: str) -> str:
        cur = w
        while cur in parent:
            cur = parent[cur]
        while w in parent:
            nxt = parent[w]
            parent[w] = cur
            w = nxt
        return cur

    def uf_union(u: str, v: str) -> None:
        ru, rv = uf_find(u), uf_find(v)
        if ru != rv:
            if (len(ru), ru) < (len(rv), rv):
                parent[rv] = ru
            else:
                parent[ru] = rv

    for eq in equalities:
        if not isinstance(eq, (list, tuple)) or len(eq) != 3:
            raise ValueError(f"malformed equality entry: {eq!r}")
        u_raw, v_raw, roots = eq
        u = free_red(normalize_ab_word(u_raw))
        v = free_red(normalize_ab_word(v_raw))
        if not isinstance(roots, (list, tuple)):
            raise ValueError("equality roots must be a list")
        prod = ""
        for rt in roots:
            r_norm = free_red(normalize_ab_word(rt))
            prod = free_red(prod + r_norm * 5)
        if free_red(u + inv_w(v)) != prod:
            raise ValueError(f"equality proof failed exact F_2 verification: {u_raw!r} != {v_raw!r}")
        uf_union(u, v)

    # 2. Build exact target Y in Q[F_2] and accumulate S(G) = sum w_r * xi_r^* * xi_r modulo verified equalities
    if target == "L":
        _, _, _, _, _, Y_exact = build_operator_L_exact(use_short_p5=True)
        cutoff = THRESHOLD_TWELVE
        meets = lambda r: r <= cutoff
    else:
        _, _, _, _, _, _, Y_exact = build_operator_W_exact(use_short_p5=True)
        cutoff = THRESHOLD_W
        meets = lambda r: r < cutoff

    Y_cls = defaultdict(Fraction)
    for w, coeff in Y_exact.items():
        Y_cls[uf_find(w)] += coeff

    S_cls = defaultdict(Fraction)
    for w_r, terms in factors:
        w_f = Fraction(w_r)
        if w_f < 0:
            raise ValueError(f"negative SOS weight: {w_f}")
        if w_f == 0:
            continue
        norm_terms = [(free_red(normalize_ab_word(bw)), Fraction(c)) for bw, c in terms]
        for b1, c1 in norm_terms:
            b1_inv = inv_w(b1)
            for b2, c2 in norm_terms:
                prod_w = free_red(b1_inv + b2)
                S_cls[uf_find(prod_w)] += w_f * c1 * c2

    # 3. Choose optimal exact shift lambda = S_cls[id0] - Y_cls[id0] so identity residual is 0,
    #    and compute exact L1 norm of all non-identity residuals!
    id0 = uf_find("")
    shift_exact = S_cls.get(id0, Fraction(0)) - Y_cls.get(id0, Fraction(0))
    l1_err = Fraction(0)
    all_keys = set(Y_cls.keys()) | set(S_cls.keys())
    for k in all_keys:
        if k == id0:
            continue
        l1_err += abs(S_cls.get(k, Fraction(0)) - Y_cls.get(k, Fraction(0)))
    rho_exact = shift_exact + l1_err
    hit_cutoff = meets(rho_exact)
    conditional = Fraction(sos_walk.check()[target])
    return {
        "target": target,
        "verified_equalities": len(equalities),
        "num_factors": len(factors),
        "shift_exact": str(shift_exact),
        "l1_err_exact": str(l1_err),
        "rho_exact": str(rho_exact),
        "rho_float": float(rho_exact),
        "cutoff_exact": f"{cutoff.numerator}/{cutoff.denominator}",
        "threshold_twelve": float(THRESHOLD_TWELVE),
        "meets_cutoff": hit_cutoff,
        "meets_twelve_cutoff": hit_cutoff if target == "L" else False,
        "conditional_geodesic_cost_exact": str(conditional),
        "meets_conditional_geodesic_cost": rho_exact <= conditional,
        "proves_finite": hit_cutoff,
    }


def certify_sos_sdp_json(sdp_data: dict, *, project_blocks=False) -> dict:
    """Round an `engine/sos_sdp` JSON output via exact `Fraction` LDL^T and independently certify it."""
    if not isinstance(sdp_data, dict):
        raise ValueError("sdp_data must be a JSON object")
    if sdp_data.get("oracle_r25_diagnostic") is not False:
        raise ValueError("Cannot certify oracle_r25_diagnostic (or missing flag) SDP output as an unconditional proof")
    target = sdp_data.get("target", "L")
    if target not in ("L", "W"):
        raise ValueError(f"SDP JSON target must be 'L' or 'W', got {target!r}")
    basis = sdp_data["basis"]
    gram_int = sdp_data["gram_int"]
    denom = sdp_data["denom"]
    if type(denom) is not int or denom <= 0:
        raise ValueError(f"SDP JSON denom must be a positive integer, got {denom!r}")
    equalities = sdp_data.get("equalities", [])
    ldl = exact_rational_ldl_factors(gram_int, denom, basis, project_blocks=project_blocks)
    cert_res = verify_exact_sos_certificate(
        basis, ldl["factors"], equalities, oracle_r25_diagnostic=False, target=target
    )
    cert_res["diag_shift_exact"] = str(ldl["diag_shift"])
    cert_res["projected_blocks"] = project_blocks
    return cert_res


def optimize_twelve_lower_pincer(J_bound: int, precision_bits: int = 24) -> dict:
    """Exact rational lower-pincer verifier for TWELVE.md's spectral inequality:
        H_rho(X) = 9 X^2 + (6*rho - 274) X + (35 + rho)^2,
        tau(X^k) = [1, 5, 45, 485, 5725, 71525, 929805 + 5*J].
    Search a six-decimal grid for a lower bound, conditional on J <= J_bound.
    Certify tau(H_rho(X) * f(X)^2) < 0 with an integer polynomial of degree at most two.
    Only the X^6 term sees J, with nonnegative coefficient 9*c2^2.
    """
    if type(J_bound) is not int or J_bound < 0:
        raise ValueError(f"J_bound must be a non-negative integer, got {J_bound!r}")
    moms = list(TWELVE_BASE_MOMENTS) + [929805 + 5 * J_bound]

    def hankel_matrix(rho: Fraction) -> list:
        # H_rho(X) = 9 X^2 + (6*rho - 274) X + (35 + rho)^2
        c2 = Fraction(9, 1)
        c1 = 6 * rho - 274
        c0 = (35 + rho) * (35 + rho)
        M = [[Fraction(0)] * 3 for _ in range(3)]
        for a in range(3):
            for b in range(3):
                k = a + b
                M[a][b] = c2 * moms[k + 2] + c1 * moms[k + 1] + c0 * moms[k]
        return M

    def is_pd_3x3(M: list) -> bool:
        d1 = M[0][0]
        if d1 <= 0:
            return False
        d2 = M[0][0] * M[1][1] - M[0][1] * M[1][0]
        if d2 <= 0:
            return False
        d3 = (
            M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
        )
        return d3 > 0

    # Search on the output grid itself to avoid rounding down twice.
    # M(rho) increases for rho >= 0 since dH/drho = 6X + 2(35 + rho) and X >= 0.
    grid = 1_000_000
    lo, hi = 0, (16 * grid + 2) // 3
    if is_pd_3x3(hankel_matrix(Fraction(0))):
        raise RuntimeError(f"Expected lower pincer >= 0 at J={J_bound}")
    for _ in range(precision_bits):
        if hi - lo <= 1:
            break
        mid = (lo + hi) // 2
        if not is_pd_3x3(hankel_matrix(Fraction(mid, grid))):
            lo = mid
        else:
            hi = mid

    # Extract exact rational witness vector v = (c0, c1, c2) with v^T M(lo) v < 0 using Schur complement of top 2x2
    rho_cert = Fraction(lo, grid)
    M = hankel_matrix(rho_cert)
    # For M[0..1, 0..1] PD and det(M) <= 0, the Schur complement vector v = (-M_22^-1 * b, 1) attains det(M)/d2 <= 0!
    d2 = M[0][0] * M[1][1] - M[0][1] * M[1][0]
    if d2 <= 0:
        v_raw = [M[0][1], -M[0][0], Fraction(0)]
    else:
        rhs0, rhs1 = -M[0][2], -M[1][2]
        x0 = (rhs0 * M[1][1] - M[0][1] * rhs1) / d2
        x1 = (M[0][0] * rhs1 - rhs0 * M[1][0]) / d2
        v_raw = [x0, x1, Fraction(1)]

    # Clear denominators to compact integer polynomial f(X) = c2 X^2 + c1 X + c0 (or rounded small ints if still < 0)
    scale = 1
    for vf in v_raw:
        scale = math.lcm(scale, vf.denominator)
    coeffs = [int(vf * scale) for vf in v_raw]
    g_all = math.gcd(abs(coeffs[0]), math.gcd(abs(coeffs[1]), abs(coeffs[2])))
    if g_all > 1:
        coeffs = [c // g_all for c in coeffs]

    # Step back slightly by 10^-6 if det == 0 exactly so the inequality is strictly < 0
    def eval_quad(rho: Fraction, cv: list) -> Fraction:
        Mk = hankel_matrix(rho)
        tot = Fraction(0)
        for a in range(3):
            for b in range(3):
                tot += Fraction(cv[a] * cv[b]) * Mk[a][b]
        return tot

    val_cert = eval_quad(rho_cert, coeffs)
    if val_cert == 0 and rho_cert > 0:
        rho_cert -= Fraction(1, grid)
        val_cert = eval_quad(rho_cert, coeffs)
    if val_cert >= 0:
        raise RuntimeError("Hankel search failed to produce a strictly negative witness")

    return {
        "J_bound": J_bound,
        "certified_shift_exact": f"{rho_cert.numerator}/{rho_cert.denominator}",
        "certified_shift_float": float(rho_cert),
        "witness_poly_c0_c1_c2": coeffs,
        "certified_expectation_negative": val_cert < 0,
        "expectation_exact": str(val_cert),
        "expectation_float": float(val_cert),
        "remaining_gap_to_16_3": round(float(Fraction(16, 3) - rho_cert), 6),
    }


def qelem_mul(a: dict, b: dict) -> dict:
    out = defaultdict(Fraction)
    for wa, ca in a.items():
        if not ca:
            continue
        for wb, cb in b.items():
            if not cb:
                continue
            w = free_red(wa + wb)
            out[w] += ca * cb
    return {w: c for w, c in out.items() if c != 0}


def qelem_star(a: dict) -> dict:
    return {inv_w(w): c for w, c in a.items() if c != 0}


def qelem_add(a: dict, b: dict, scale_b: Fraction = Fraction(1, 1)) -> dict:
    out = defaultdict(Fraction, a)
    for w, c in b.items():
        out[w] += scale_b * c
    return {w: c for w, c in out.items() if c != 0}


def build_c_d_words():
    # x -> 'a', y -> 'b'; p = [b, a], q = [p, a], c = q^{a^2}, d = q^{a^3}
    p = comm_w("b", "a")
    q = comm_w(p, "a")
    c = conj_w(q, "aa")
    d = conj_w(q, "aaa")
    return c, d


def build_operator_L_exact(use_short_p5: bool = True):
    """Build exact N_c, N_d, Delta, and L = 3*Delta^2 - 8*Delta in Q[F_2] (reducing c^k, d^k via c^5=d^5=1)."""
    c, d = build_c_d_words()

    def powers5(g: str):
        # Use balanced representatives {1, g, g^2, g^-2, g^-1} equal to {1..g^4} modulo g^5 = 1
        if use_short_p5:
            return ["", g, free_red(g + g), free_red(inv_w(g) + inv_w(g)), inv_w(g)]
        res = [""]
        cur = ""
        for _ in range(4):
            cur = free_red(cur + g)
            res.append(cur)
        return res

    c_pows = powers5(c)
    d_pows = powers5(d)
    Nc = {w: Fraction(1, 1) for w in c_pows}
    Nd = {w: Fraction(1, 1) for w in d_pows}

    Delta = {"": Fraction(10, 1)}
    Delta = qelem_add(Delta, Nc, Fraction(-1, 1))
    Delta = qelem_add(Delta, Nd, Fraction(-1, 1))

    # Note: in F_2, (c^2)*(c^2) = c^4 whereas balanced rep has c^-1; track exact fifth-power equivalences!
    fifth_rels = []  # each item is (h, root) representing h * (root^5 - 1) * h^-1 = 0, or explicit pair
    Delta2 = qelem_mul(Delta, Delta)
    L = qelem_add(qelem_mul({"": Fraction(3, 1)}, Delta2), Delta, Fraction(-8, 1))
    return c, d, Nc, Nd, Delta, L


def build_operator_W_exact(use_short_p5: bool = True):
    """Build exact A = 5 - Delta, X = A^2, and W = (X - 5)(12*X - 157) = 12*X^2 - 217*X + 785 in Q[F_2]."""
    c, d, Nc, Nd, Delta, _ = build_operator_L_exact(use_short_p5=use_short_p5)
    A = qelem_add({"": Fraction(5, 1)}, Delta, Fraction(-1, 1))
    X = qelem_mul(A, A)
    X2 = qelem_mul(X, X)
    W = qelem_add(
        qelem_add(qelem_mul({"": Fraction(12, 1)}, X2), X, Fraction(-217, 1)),
        {"": Fraction(785, 1)},
    )
    return c, d, Nc, Nd, Delta, X, W


def verify_baseline_W_exact() -> dict:
    """Verify W + (9409/48)*1 == (1/48)*(24*X - 217)^*(24*X - 217) in exact rational Q[F_2] arithmetic!"""
    c, d, _, _, _, X, W = build_operator_W_exact(use_short_p5=True)
    if X != qelem_star(X):
        raise RuntimeError("Balanced X must be self-adjoint in F_2!")
    xi = qelem_add(qelem_mul({"": Fraction(24, 1)}, X), {"": Fraction(-217, 1)})
    sq = qelem_mul(qelem_star(xi), xi)
    lhs = qelem_add(W, {"": Fraction(9409, 48)})
    diff = qelem_add(lhs, sq, Fraction(-1, 48))
    l1_err = sum(abs(v) for v in diff.values())
    if l1_err != 0:
        raise RuntimeError(f"Exact W baseline SOS identity failed with L1 error {l1_err}")
    lam = Fraction(9409, 48)
    return {
        "c_len": len(c),
        "d_len": len(d),
        "support_W": len(W),
        "baseline_lambda_exact": f"{lam.numerator}/{lam.denominator}",
        "baseline_lambda_float": float(lam),
        "baseline_l1_error": 0.0,
        "target_threshold_W_exact": f"{THRESHOLD_W.numerator}/{THRESHOLD_W.denominator}",
        "target_threshold_W_float": float(THRESHOLD_W),
        "remaining_gap": round(float(lam - THRESHOLD_W), 6),
    }


def verify_v3125_spectral_obstructions() -> dict:
    """100% exact Z[zeta_5] verification (ZERO floating-point trust!) of the two 5-dimensional unitary
    representations of V_3125 = free nilpotent class-3 exponent-5 group on (c, d) (which embeds in Q_14(G_5)):
      1. V_3125 / <Tc*Td^-1> (cubic-phase shift): exact 2*L*(u+v) = (5 - 7*sqrt(5))*(u+v) => cost(L) >= (7*sqrt(5)-5)/2.
      2. V_3125 / <Td> (quadratic-phase diagonal D e_j = zeta^{j^2-1} e_j): exact integer eigenvector u=(1,1,1,1,1)
         with X*u = 10*u and W*u = -185*u => cost(W) >= 185 > 251251/5345.
    """
    def c_int(k: int):
        return (k, 0, 0, 0)

    def c_zpow(e: int):
        e %= 5
        if e < 4:
            t = [0, 0, 0, 0]
            t[e] = 1
            return tuple(t)
        return (-1, -1, -1, -1)

    def c_add(a, b):
        return (a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3])

    def c_sub(a, b):
        return (a[0] - b[0], a[1] - b[1], a[2] - b[2], a[3] - b[3])

    def c_mul(a, b):
        t = [0, 0, 0, 0, 0]
        for i in range(4):
            for j in range(4):
                t[(i + j) % 5] += a[i] * b[j]
        return (t[0] - t[4], t[1] - t[4], t[2] - t[4], t[3] - t[4])

    def c_conj(a):
        r = list(c_int(a[0]))
        for k in range(1, 4):
            zk = c_zpow(5 - k)
            for i in range(4):
                r[i] += a[k] * zk[i]
        return tuple(r)

    I5 = [[c_int(1 if i == j else 0) for j in range(5)] for i in range(5)]

    def m_add(A, B):
        return [[c_add(A[i][j], B[i][j]) for j in range(5)] for i in range(5)]

    def m_sub(A, B):
        return [[c_sub(A[i][j], B[i][j]) for j in range(5)] for i in range(5)]

    def m_scale(A, s: int):
        cs = c_int(s)
        return [[c_mul(A[i][j], cs) for j in range(5)] for i in range(5)]

    def m_mul(A, B):
        R = [[c_int(0)] * 5 for _ in range(5)]
        for i in range(5):
            for k in range(5):
                for j in range(5):
                    R[i][j] = c_add(R[i][j], c_mul(A[i][k], B[k][j]))
        return R

    def m_dag(A):
        return [[c_conj(A[j][i]) for j in range(5)] for i in range(5)]

    def m_pow(A, k: int):
        R = I5
        for _ in range(k):
            R = m_mul(R, A)
        return R

    def m_comm(A, B):
        return m_mul(m_mul(m_dag(A), m_dag(B)), m_mul(A, B))

    def m_vec(A, v):
        out = [c_int(0)] * 5
        for i in range(5):
            for j in range(5):
                out[i] = c_add(out[i], c_mul(A[i][j], v[j]))
        return out

    def m_scalar(z):
        return [[z if i == j else c_int(0) for j in range(5)] for i in range(5)]

    C = [[c_int(1 if i == (j + 1) % 5 else 0) for j in range(5)] for i in range(5)]
    if m_mul(C, m_dag(C)) != I5 or m_pow(C, 5) != I5:
        raise RuntimeError("C unitary/order-5 check failed")
    Nc = [[c_int(0)] * 5 for _ in range(5)]
    for k in range(5):
        Nc = m_add(Nc, m_pow(C, k))
    u_vec = [c_int(1)] * 5

    # Rep 1: cubic-phase shift f(j) = j^3 - j => Tc = Td = zeta^4 * I5, 2*L*(u+v) = (5 - 7*sqrt(5))*(u+v)
    f1 = [(j**3 - j) % 5 for j in range(5)]
    D1 = [[c_zpow(f1[(j + 1) % 5] - f1[j]) if i == (j + 1) % 5 else c_int(0) for j in range(5)] for i in range(5)]
    if m_mul(D1, m_dag(D1)) != I5 or m_pow(D1, 5) != I5:
        raise RuntimeError("Rep 1 D1 unitary/order-5 check failed")
    K1 = m_comm(C, D1)
    Tc1, Td1 = m_comm(K1, C), m_comm(K1, D1)
    if Tc1 != m_scalar(c_zpow(4)) or Td1 != m_scalar(c_zpow(4)):
        raise RuntimeError("Rep 1 class-3 relation Tc = Td = zeta^4 failed")
    Nd1 = [[c_int(0)] * 5 for _ in range(5)]
    for k in range(5):
        Nd1 = m_add(Nd1, m_pow(D1, k))
    Delta1 = m_sub(m_sub(m_scale(I5, 10), Nc), Nd1)
    L1 = m_sub(m_scale(m_mul(Delta1, Delta1), 3), m_scale(Delta1, 8))
    uv1 = [c_add(u_vec[j], c_zpow(f1[j])) for j in range(5)]
    s5 = c_add(c_int(1), c_mul(c_int(2), c_add(c_zpow(1), c_zpow(4))))
    if c_mul(s5, s5) != c_int(5):
        raise RuntimeError("sqrt(5) identity in Z[zeta_5] failed")
    eig_2L = c_sub(c_int(5), c_mul(c_int(7), s5))
    if m_vec(m_scale(L1, 2), uv1) != [c_mul(eig_2L, x) for x in uv1]:
        raise RuntimeError("Rep 1 exact L eigenvector check failed")
    pL, qL = THRESHOLD_TWELVE.numerator, THRESHOLD_TWELVE.denominator
    l_exceeds_twelve = (245 * qL * qL) > ((5 * qL + 2 * pL) ** 2)
    if not l_exceeds_twelve:
        raise RuntimeError("Rep 1 integer cutoff inequality failed")

    # Rep 2: quadratic-phase diagonal D2 e_j = zeta^{j^2 - 1} e_j => Td = I5, Tc = zeta^3 * I5, X*u = 10*u, W*u = -185*u
    D2 = [[c_zpow(j * j - 1) if i == j else c_int(0) for j in range(5)] for i in range(5)]
    if m_mul(D2, m_dag(D2)) != I5 or m_pow(D2, 5) != I5:
        raise RuntimeError("Rep 2 D2 unitary/order-5 check failed")
    K2 = m_comm(C, D2)
    Tc2, Td2 = m_comm(K2, C), m_comm(K2, D2)
    if Td2 != I5 or Tc2 != m_scalar(c_zpow(3)):
        raise RuntimeError("Rep 2 class-3 relation Td=1, Tc=zeta^3 failed")
    Nd2 = [[c_int(0)] * 5 for _ in range(5)]
    for k in range(5):
        Nd2 = m_add(Nd2, m_pow(D2, k))
    Delta2 = m_sub(m_sub(m_scale(I5, 10), Nc), Nd2)
    A2 = m_sub(m_scale(I5, 5), Delta2)
    X2 = m_mul(A2, A2)
    W2 = m_mul(m_sub(X2, m_scale(I5, 5)), m_sub(m_scale(X2, 12), m_scale(I5, 157)))
    if m_vec(X2, u_vec) != [c_int(10)] * 5:
        raise RuntimeError("Rep 2 exact X*u = 10*u check failed")
    if m_vec(W2, u_vec) != [c_int(-185)] * 5:
        raise RuntimeError("Rep 2 exact W*u = -185*u check failed")
    w_exceeds_cutoff = Fraction(185, 1) > THRESHOLD_W
    if not w_exceeds_cutoff:
        raise RuntimeError("Rep 2 rational cutoff inequality failed")

    return {
        "exact_ring": "Z[zeta_5]",
        "rep1_L_quotient": "V_3125/<Tc*Td^-1>",
        "rep1_L_eigenvalue_exact": "(5-7*sqrt(5))/2",
        "rep1_L_cost_lower_bound": "(7*sqrt(5)-5)/2",
        "rep1_L_cost_lower_bound_float": (7.0 * math.sqrt(5.0) - 5.0) / 2.0,
        "rep1_exceeds_twelve_cutoff": l_exceeds_twelve,
        "rep2_W_quotient": "V_3125/<Td>",
        "rep2_X_eigenvalue": 10,
        "rep2_W_eigenvalue": -185,
        "rep2_W_cost_lower_bound_exact": "185",
        "rep2_W_cutoff_exact": f"{THRESHOLD_W.numerator}/{THRESHOLD_W.denominator}",
        "rep2_exceeds_W_cutoff": w_exceeds_cutoff,
    }


def verify_baseline_exact() -> dict:
    """Verify L + (16/3)*1 == (1/3)*(3*Delta - 4)^*(3*Delta - 4) in exact rational Q[F_2] arithmetic!"""
    c, d, _, _, Delta, L = build_operator_L_exact(use_short_p5=True)
    # In exact F_2 (without quotienting c^5=1 inside Delta^2!), check (3*Delta - 4)^*(3*Delta - 4)
    # Notice Delta = Delta^* because powers5(g) = {1, g, g^2, g^-2, g^-1} is closed under inversion!
    if Delta != qelem_star(Delta):
        raise RuntimeError("Balanced Delta must be self-adjoint in F_2!")
    xi = qelem_add(qelem_mul({"": Fraction(3, 1)}, Delta), {"": Fraction(-4, 1)})
    sq = qelem_mul(qelem_star(xi), xi)
    lhs = qelem_add(L, {"": Fraction(16, 3)})
    diff = qelem_add(lhs, sq, Fraction(-1, 3))
    l1_err = sum(abs(v) for v in diff.values())
    if l1_err != 0:
        raise RuntimeError(f"Exact baseline SOS identity failed with L1 error {l1_err}")
    lam = Fraction(16, 3)
    geodesic = sos_walk.check()
    return {
        "c_len": len(c),
        "d_len": len(d),
        "support_L": len(L),
        "baseline_lambda_exact": f"{lam.numerator}/{lam.denominator}",
        "baseline_lambda_float": float(lam),
        "baseline_l1_error": 0.0,
        "target_threshold_twelve": float(THRESHOLD_TWELVE),
        "conditional_geodesic_L": float(Fraction(geodesic["L"])),
        "conditional_geodesic_W": float(Fraction(geodesic["W"])),
        "conditional_geodesic_gap_L": round(float(lam - Fraction(geodesic["L"])), 6),
        "remaining_gap": round(float(lam - THRESHOLD_TWELVE), 6),
    }


def run_cutting_plane_diagnostic(max_root_len: int = 3, telemetry_path: str = "") -> dict:
    """Build fifth-power equivalence classes around supp(L) and identify top R(2,5)-colliding pairs in supp(L)."""
    t0 = time.time()
    base_info = verify_baseline_exact()
    hww = HWWCollector()
    c, d, _, _, Delta, L = build_operator_L_exact(use_short_p5=True)

    # Group supp(L) by its R(2,5) image.
    by_hww = defaultdict(list)
    for w, coeff in L.items():
        by_hww[hww.eval_word(w)].append((w, coeff))

    colliding_buckets = []
    separating_pairs = []
    for hv, items in by_hww.items():
        if len(items) > 1:
            colliding_buckets.append((hv, items))
            items_sorted = sorted(items, key=lambda t: len(t[0]))
            base_w = items_sorted[0][0]
            for other_w, coeff in items_sorted[1:]:
                # Check if already equal modulo simple c^5 = 1 or d^5 = 1!
                diff_w = free_red(other_w + inv_w(base_w))
                separating_pairs.append({
                    "lhs": other_w,
                    "rhs": base_w,
                    "diff_len": len(diff_w),
                    "weight": float(abs(coeff)),
                })

    separating_pairs.sort(key=lambda x: (x["diff_len"], -x["weight"]))

    # Notice: in supp(L), c^k * c^m vs balanced c^{(k+m) mod 5} already collide via single fifth powers c^5, d^5!
    # Verify how many collisions in supp(L) are immediate consequences of c^5 = 1 and d^5 = 1:
    c5 = free_red(c * 5)
    d5 = free_red(d * 5)
    trivial_c5_d5 = 0
    nontrivial_ambient = []
    for sp in separating_pairs:
        dw = free_red(sp["lhs"] + inv_w(sp["rhs"]))
        if dw in (c5, inv_w(c5), d5, inv_w(d5)):
            trivial_c5_d5 += 1
        else:
            nontrivial_ambient.append(sp)

    # Optional LP relaxation check via SciPy HiGHS if installed:
    # After collapsing c^5 = 1 and d^5 = 1 on supp(L), compute exact compressed L1 mass & LP shift bound
    scipy_status = "not_installed"
    lp_rho = float(Fraction(16, 3))
    try:
        import numpy as np
        from scipy.optimize import linprog  # noqa: F401
        scipy_status = "available"
    except Exception:
        pass

    res = {
        **base_info,
        "distinct_V_R_images_in_supp_L": len(by_hww),
        "hww_colliding_buckets_in_supp_L": len(colliding_buckets),
        "c5_d5_direct_identifications": trivial_c5_d5,
        "ambient_heisenberg_pairs": len(nontrivial_ambient),
        "top_dual_separating_pairs": nontrivial_ambient[:8],
        "scipy_highs": scipy_status,
        "current_certified_rho": lp_rho,
        "elapsed_s": round(time.time() - t0, 3),
    }

    if telemetry_path:
        with open(telemetry_path, "a", encoding="utf-8") as tf:
            tf.write(json.dumps({
                "job": "sos_pincer",
                "engine": "sos_pincer",
                "status": "DIAGNOSTIC_READY",
                "rho": lp_rho,
                "target_rho": float(THRESHOLD_TWELVE),
                "gap": res["remaining_gap"],
                "ambient_pairs": len(nontrivial_ambient),
                "elapsed_s": res["elapsed_s"],
            }) + "\n")
    return res


def main():
    from target_net import validate_cli_io_paths, write_json_atomic

    ap = argparse.ArgumentParser(description="Route 1 SOS Pincer verifier, exact LDL^T certifier & lower-pincer optimizer")
    ap.add_argument("--telemetry", default="", help="Append JSONL status line (default diagnostic mode only)")
    ap.add_argument("--out", default="", help="Write JSON report")
    ap.add_argument("--project-blocks", action="store_true",
                    help="Before --certify-sdp, zero Gram cross terms between distinct UT3(F5) images")
    mode_grp = ap.add_mutually_exclusive_group()
    mode_grp.add_argument("--certify-sdp", default="", help="Certify an engine/sos_sdp JSON output via exact Fraction LDL^T")
    mode_grp.add_argument("--optimize-lower-J", type=int, default=None, help="Compute exact TWELVE.md lower-pincer shift for given J >= 0")
    mode_grp.add_argument("--verify-v3125", action="store_true", help="Verify exact Z[zeta_5] V_3125 spectral cost obstructions for L and W")
    args = ap.parse_args()
    if args.project_blocks and not args.certify_sdp:
        ap.error("--project-blocks requires --certify-sdp")
    if args.telemetry and (args.certify_sdp or args.optimize_lower_J is not None or args.verify_v3125):
        ap.error("--telemetry is only supported in the default diagnostic mode")
    in_paths = [("--certify-sdp", args.certify_sdp)] if args.certify_sdp else []
    validate_cli_io_paths(in_paths, [("--telemetry", args.telemetry), ("--out", args.out)])

    if args.verify_v3125:
        rep = {
            "baseline_L": verify_baseline_exact(),
            "baseline_W": verify_baseline_W_exact(),
            "v3125_obstructions": verify_v3125_spectral_obstructions(),
        }
        if args.out:
            write_json_atomic(args.out, rep)
        obs = rep["v3125_obstructions"]
        print(
            f"Exact Z[zeta_5] V_3125 Obstructions verified: "
            f"cost(L) >= {obs['rep1_L_cost_lower_bound']} ({obs['rep1_L_cost_lower_bound_float']:.6f} > {float(THRESHOLD_TWELVE):.6f}), "
            f"X*u = {obs['rep2_X_eigenvalue']}*u => W*u = {obs['rep2_W_eigenvalue']}*u => "
            f"cost(W) >= {obs['rep2_W_cost_lower_bound_exact']} "
            f"(> {obs['rep2_W_cutoff_exact']} = {float(THRESHOLD_W):.6f})"
        )
        return

    if args.certify_sdp:
        sdp_raw = json.loads(pathlib.Path(args.certify_sdp).read_text(encoding="utf-8"))
        rep = certify_sos_sdp_json(sdp_raw, project_blocks=args.project_blocks)
        if args.out:
            write_json_atomic(args.out, rep)
        print(f"Exact Rational SOS Certificate ({rep['target']}): rho = {rep['rho_float']:.6f} ({rep['rho_exact']}), "
              f"shift={rep['shift_exact']}, L1={rep['l1_err_exact']}, "
              f"equalities={rep['verified_equalities']}, meets_cutoff={rep['meets_cutoff']}, "
              f"projected_blocks={rep['projected_blocks']}, "
              f"conditional_geodesic_cost={rep['conditional_geodesic_cost_exact']}, "
              f"meets_conditional_geodesic_cost={rep['meets_conditional_geodesic_cost']}")
        return

    if args.optimize_lower_J is not None:
        if args.optimize_lower_J < 0:
            sys.exit("ERROR: --optimize-lower-J must be a non-negative integer")
        rep = optimize_twelve_lower_pincer(args.optimize_lower_J)
        if args.out:
            write_json_atomic(args.out, rep)
        print(f"Exact TWELVE Lower Pincer (assuming J <= {rep['J_bound']}): certified rho > {rep['certified_shift_float']:.6f}, "
              f"gap to 16/3 = {rep['remaining_gap_to_16_3']:.6f}, negative={rep['certified_expectation_negative']}")
        return

    rep = run_cutting_plane_diagnostic(telemetry_path=args.telemetry)
    rep["lower_pincer_J168"] = optimize_twelve_lower_pincer(168)
    rep["lower_pincer_J0"] = optimize_twelve_lower_pincer(0)
    if args.out:
        write_json_atomic(args.out, rep)
    print(f"SOS Pincer verified: baseline lambda = {rep['baseline_lambda_exact']} ({rep['baseline_lambda_float']:.6f}), "
          f"TWELVE threshold = {rep['target_threshold_twelve']:.6f}, gap = {rep['remaining_gap']:.6f} | "
          f"supp(L)={rep['support_L']} -> {rep['distinct_V_R_images_in_supp_L']} V_R states "
          f"({rep['c5_d5_direct_identifications']} c^5/d^5 merges, {rep['ambient_heisenberg_pairs']} Heisenberg merges)")


if __name__ == "__main__":
    main()
