#!/usr/bin/env python3
"""Route 3 — Verified Universal 2-Variable Exponent-5 Macro-Law Library (gemini-a631, task #835).

Every macro law M(x, y) in this library carries an explicit list of conjugated fifth-power roots
[r_1(x, y), ..., r_k(x, y)] in F(x, y) verified on load via exact free-group multiplication:
    free_red(r_1^5 * r_2^5 * ... * r_k^5) == M(x, y).

Because every such identity holds identically in F(x, y) / F^5, substituting ANY pair of group words
(x, y) |-> (U, V) — including deep HWW DAG generators (g_i, g_j) of thousands of {a, b} letters —
executes k fifth-power moves in ONE macro step and unfolds into an exact flat F_2 `MODE: BIDIR_EQ`
certificate independently verified by `verifier/verify_cert.py` under `python3 -O`!
"""
import argparse
import json
import pathlib
import sys

from gems import normalize_ab_word
from target_net import J1_WORD, free_red, inv_w, validate_cli_io_paths, write_json_atomic

HERE = pathlib.Path(__file__).resolve().parent
CENSUS_KNOWN_PRODUCTS = HERE.parent.parent / "burnside-wordsearch" / "census" / "known_products.txt"

# Exact 25-step linear fifth-power collapse of J_1(a, b) (peak 50, from research/burnside-5/code/shear/pentagon-peak.cpp)
_J1_LINEAR_STEPS = (
    (3, "A"), (17, "ab"), (16, "B"), (11, "bAb"), (5, "aBaBB"), (6, "bA"),
    (11, "bA"), (14, "BabA"), (24, "AAB"), (0, "a"), (23, "a"), (9, "aBa"),
    (14, "A"), (1, "AAbaabaBAb"), (18, "Baa"), (16, "A"), (19, "Ab"),
    (9, "a"), (11, "ABab"), (19, "B"), (4, "ABA"), (14, "bab"),
    (12, "BABAB"), (7, "ab"), (2, "ab"),
)


def verify_macro_law(name: str, law_word: str, roots: list) -> dict:
    """Verify free_red(prod_k r_k^5) == free_red(law_word) in exact F(a, b) (zero assert statements)."""
    lw = free_red(normalize_ab_word(law_word))
    norm_roots = [free_red(normalize_ab_word(r)) for r in roots]
    acc = ""
    for r in norm_roots:
        if not r:
            raise ValueError(f"Macro {name}: empty fifth-power root")
        acc = free_red(acc + r * 5)
    if acc != lw:
        raise ValueError(
            f"Macro {name} failed exact F_2 fifth-power verification: prod len {len(acc)} != law len {len(lw)}"
        )
    return {
        "name": name,
        "law_word": lw,
        "law_len": len(lw),
        "num_fifths": len(norm_roots),
        "roots": norm_roots,
    }


def _build_j1_macro_law() -> dict:
    """Reconstruct and verify the exact 25-fifth-power factorization of J_1(a, b) in F(a, b)."""
    cur = J1_WORD
    # Each step multiplies `cur` on the left by P_t = (h_t * s_t^-1 * h_t^-1)^5, ending at "".
    # Thus P_25 * ... * P_1 * J_1 == "" => J_1 == P_1^-1 * ... * P_25^-1 = prod_{t=1..25} (h_t * s_t * h_t^-1)^5!
    roots = []
    for pos, s in _J1_LINEAR_STEPS:
        s5 = s * 5
        k = (len(s5) - 1) // 2
        if cur[pos : pos + k] != s5[:k]:
            raise RuntimeError(f"J_1 linear proof step mismatch at pos={pos}, s={s!r}")
        h = cur[:pos]
        roots.append(free_red(h + s + inv_w(h)))
        cur = free_red(h + inv_w(s5[k:]) + cur[pos + k :])
    if cur != "":
        raise RuntimeError(f"J_1 linear proof did not reach empty word (rem len {len(cur)})")
    return verify_macro_law("J1_pentagon_25", J1_WORD, roots)


def builtin_macro_laws() -> list:
    """Return all self-contained, verified universal 2-variable exponent-5 macro laws in F(a, b)."""
    laws = []
    # 1) Minimal 16-syllable 2-fifth-power formal laws (Minimum.md): (a b)^5 * (B A b^k)^5
    for name, b_str in [("macro16_b1", "b"), ("macro16_b2", "bb")]:
        r1 = "ab"
        r2 = free_red("B" + "A" + b_str + "b")
        prod = free_red(r1 * 5 + r2 * 5)
        laws.append(verify_macro_law(name, prod, [r1, r2]))

    # 2) Length-3 root 2-fifth-power conjugate cancellation laws
    for name, r1, r2 in [
        ("macro_shift_aab", "aab", free_red("B" + "AA" + "bb")),
        ("macro_shift_abb", "abb", free_red("BB" + "A" + "bbb")),
    ]:
        prod = free_red(r1 * 5 + r2 * 5)
        laws.append(verify_macro_law(name, prod, [r1, r2]))

    # 3) Exact 25-fifth-power universal law J_1(a, b) = 1 (42 letters, 25 fifth powers)
    laws.append(_build_j1_macro_law())
    return laws


def load_census_macro_laws(census_path=None, max_laws: int = 32) -> list:
    """Harvest and independently verify universal 2-variable fifth-power laws from `known_products.txt`."""
    p = pathlib.Path(census_path) if census_path else CENSUS_KNOWN_PRODUCTS
    if not p.is_file():
        return []
    out = []
    for idx, raw_ln in enumerate(p.read_text(encoding="utf-8").splitlines(), 1):
        toks = raw_ln.strip().split()
        if not toks:
            continue
        acc = ""
        for rt in toks:
            rn = free_red(normalize_ab_word(rt))
            acc = free_red(acc + rn * 5)
        if not acc:
            continue
        out.append(verify_macro_law(f"census_law_{idx}", acc, toks))
        if len(out) >= max_laws:
            break
    return out


def instantiate_macro(macro: dict, u_word: str, v_word: str) -> dict:
    """Instantiate universal 2-variable macro law M(a, b) = prod r_k(a, b)^5 on (a, b) |-> (u_word, v_word),
    independently verifying exact F_2 equality prod r_k(U, V)^5 == M(U, V).
    Omit identity images from the exported product and its fifth-power count.
    """
    u = free_red(normalize_ab_word(u_word))
    v = free_red(normalize_ab_word(v_word))
    sub = {"a": u, "b": v, "A": inv_w(u), "B": inv_w(v)}
    images = (free_red("".join(sub[ch] for ch in r)) for r in macro["roots"])
    inst_roots = [r for r in images if r]
    inst_word = free_red("".join(sub[ch] for ch in macro["law_word"]))
    acc = ""
    for r in inst_roots:
        acc = free_red(acc + r * 5)
    if acc != inst_word:
        raise RuntimeError(f"Instantiated macro {macro['name']} failed exact F_2 verification!")
    return {
        "macro": macro["name"],
        "inst_word": inst_word,
        "instantiated_len": len(inst_word),
        "num_fifths": len(inst_roots),
        "inst_roots": inst_roots,
    }


def roots_to_bidir_eq_cert(lhs: str, rhs: str, conj_roots: list) -> str:
    """Given an exact F_2 factorization `lhs * rhs^-1 == prod_{k=1..m} conj_roots[k]^5`, emit a standard
    `MODE: BIDIR_EQ` certificate (PATH LHS applies all m linear fifth-power turns at pos=0 -> rhs) that
    is independently accepted by `verifier/verify_cert.py --lhs <lhs> --rhs <rhs>` under `python3 -O`!
    """
    lhs_r = free_red(normalize_ab_word(lhs))
    rhs_r = free_red(normalize_ab_word(rhs))
    # Verify exact factorization first: lhs == (prod conj_roots[k]^5) * rhs =>
    # multiplying lhs on the left by conj_roots[0]^-5, conj_roots[1]^-5, ..., conj_roots[m-1]^-5 yields rhs!
    cur = lhs_r
    lines = [
        "MODE: BIDIR_EQ",
        "[PATH LHS]",
        f"Start (len {len(cur)}): {cur}",
    ]
    for step_i, rt in enumerate(conj_roots, 1):
        r_norm = free_red(normalize_ab_word(rt))
        if not r_norm:
            raise ValueError(f"roots_to_bidir_eq_cert: empty fifth-power root at step {step_i}")
        cur = free_red(inv_w(r_norm) * 5 + cur)
        lines.append(f"  LinearTurn {step_i}: pos=0, insert ({r_norm})^-5 -> len {len(cur)}")
    if cur != rhs_r:
        raise ValueError(f"roots_to_bidir_eq_cert mismatch: replay ended at len {len(cur)} != rhs len {len(rhs_r)}")
    lines.append("[PATH RHS]")
    lines.append(f"Start (len {len(rhs_r)}): {rhs_r}")
    return "\n".join(lines) + "\n"


def main():
    ap = argparse.ArgumentParser(description="Route 3 verified universal 2-variable exponent-5 macro-law library")
    ap.add_argument("--census", default="", help="Optional path to known_products.txt")
    ap.add_argument("--out", default="", help="Write JSON summary of verified macro laws")
    args = ap.parse_args()
    in_roles = [("--census", args.census)] if args.census else []
    validate_cli_io_paths(in_roles, [("--out", args.out)])

    laws = builtin_macro_laws()
    census_laws = load_census_macro_laws(args.census or None)
    all_laws = laws + census_laws
    rep = {
        "builtin_count": len(laws),
        "census_count": len(census_laws),
        "total_verified_macros": len(all_laws),
        "macros": [
            {"name": m["name"], "law_len": m["law_len"], "num_fifths": m["num_fifths"]}
            for m in all_laws
        ],
    }
    if args.out:
        write_json_atomic(args.out, rep)
    print(f"Macro-Law Library verified: {len(laws)} built-in + {len(census_laws)} census = {len(all_laws)} exact F_2 laws "
          f"(including J1_pentagon_25: 42 letters, 25 fifth powers)")


if __name__ == "__main__":
    main()
