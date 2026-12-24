#!/usr/bin/env python3
"""Automated Semidirect Shear-Cocycle Compiler & Orbit Decomposition Scanner.

Deposited by gemini-a631, task #921.

Implements the semidirect shear-cocycle mechanism behind J_1 (Burnside-Pentagon.tex §1)
directly inside the exact free-group semidirect product F_2 x_tau Z (zero pre-baked
root lists, zero floating-point arithmetic, zero `assert` statements so `python3 -O`
enforces every free-group check fail-closed):

  1. Given an elementary Whitehead shear tau in Aut(F_2) (whose 5th iterate differs
     from id_{F_2} only by actor fifth powers a^{+-5} or b^{+-5}), an orbit seed
     g = (w, k) in F_2 x_tau Z (k in {1, 2, 3, 4}), and a degree-1 cocycle c = (u, 1):
       - Computes N_tau(u) = (c^5)_0 in F_2 and mu_1 = (g c^-1 g^-1 c)_0 in F_2;
       - Factors N_tau(u) and mu_1 into short fifth powers (|r|_cyc <= 4) via bounded
         free-group search;
       - Compiles the exact free-semidirect telescoping identity in F_2:
           W_raw = (prod_{m=4,3,2,1} prod_{j=0}^{m-1} (g^m d^-j) mu (g^m d^-j)^-1)
                   * (g d^-1)^5 * prod_{j=0}^{k-1} tau^{5j}(N_tau(u))
         where d = c^k and mu = prod_{i=0}^{k-1} c^-i mu_1 c^i;
       - Strips actor fifth powers between W_raw and the reduced exponent-5 target,
         shortens via `verifier/export_product.py`, verifies prod_i r_i^5 == target
         identically in F_2, and emits a `MODE: BIDIR_EQ` certificate accepted by
         `verifier/verify_cert.py`.
  2. `solve_via_shear_cocycle(target_word)` takes ONLY the target word string (e.g. J_1),
     automatically discovers any 5-piece elementary Whitehead shear-orbit factorization
     and commuting short cocycle u, and compiles the verified F_2 certificate from scratch.
  3. `scan_targets_shear_profile` audits open finiteness and J_2 targets across all 8
     elementary Whitehead shears for exact 5-piece shear-orbit factorizations and minimum
     single-norm mod-5 residual lengths.
"""
import argparse
import json
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
if str(ROOT / "verifier") not in sys.path:
    sys.path.insert(0, str(ROOT / "verifier"))

import export_product  # noqa: E402
import hww_dag  # noqa: E402
import macro_laws  # noqa: E402
import target_net  # noqa: E402

INV_MAP = {"a": "A", "A": "a", "b": "B", "B": "b"}

# All 8 elementary Whitehead shears tau in Aut(F_2):
# (target_gen, actor_letter_for_positive_power, side: 'R' for x -> x*y^m, 'L' for x -> y^m*x)
ELEMENTARY_SHEARS = {
    "a->aB": ("a", "B", "R"),
    "a->ab": ("a", "b", "R"),
    "a->Ba": ("a", "B", "L"),
    "a->ba": ("a", "b", "L"),
    "b->bA": ("b", "A", "R"),
    "b->ba": ("b", "a", "R"),
    "b->Ab": ("b", "A", "L"),
    "b->ab": ("b", "a", "L"),
}


def validate_ab_word(word: str, label: str = "word") -> str:
    if not isinstance(word, str):
        raise ValueError(f"{label} must be a string")
    for ch in word:
        if ch not in INV_MAP:
            raise ValueError(f"Invalid generator character {ch!r} in {label}")
    return word


def inv_word(word: str) -> str:
    return "".join(INV_MAP[c] for c in reversed(word))


def free_red(word: str) -> str:
    st = []
    for c in word:
        if st and st[-1] == INV_MAP[c]:
            st.pop()
        else:
            st.append(c)
    return "".join(st)


def conj_word(prefix: str, root: str) -> str:
    if not root:
        return ""
    return free_red(prefix + root + inv_word(prefix))


def prod_fifths(roots) -> str:
    acc = ""
    for r in roots:
        validate_ab_word(r, "fifth-power root")
        if not r:
            raise ValueError("Empty fifth-power root is not allowed")
        acc = free_red(acc + r * 5)
    return acc


def apply_shear(shear_name: str, word: str, power: int = 1) -> str:
    """Apply tau^power in Aut(F_2) for an elementary Whitehead shear tau."""
    if shear_name not in ELEMENTARY_SHEARS:
        raise ValueError(f"Unknown shear {shear_name!r}")
    if isinstance(power, bool) or not isinstance(power, int):
        raise ValueError("power must be an int")
    validate_ab_word(word, "shear input")
    if power == 0 or not word:
        return free_red(word)
    t_gen, actor, side = ELEMENTARY_SHEARS[shear_name]
    t_inv = INV_MAP[t_gen]
    shift = actor * power if power > 0 else INV_MAP[actor] * (-power)
    inv_shift = inv_word(shift)
    out = []
    for ch in word:
        if ch == t_gen:
            out.append((t_gen + shift) if side == "R" else (shift + t_gen))
        elif ch == t_inv:
            out.append((inv_shift + t_inv) if side == "R" else (t_inv + inv_shift))
        else:
            out.append(ch)
    return free_red("".join(out))


def sd_mul(shear_name: str, x, y):
    return (free_red(x[0] + apply_shear(shear_name, y[0], x[1])), x[1] + y[1])


def sd_inv(shear_name: str, x):
    return (apply_shear(shear_name, inv_word(x[0]), -x[1]), -x[1])


def sd_pow(shear_name: str, x, k: int):
    if isinstance(k, bool) or not isinstance(k, int):
        raise ValueError("exponent k must be an int")
    if k < 0:
        return sd_pow(shear_name, sd_inv(shear_name, x), -k)
    res = ("", 0)
    for _ in range(k):
        res = sd_mul(shear_name, res, x)
    return res


def sd_conj_deg0(shear_name: str, p, w0: str) -> str:
    return conj_word(p[0], apply_shear(shear_name, w0, p[1]))


def strip_actor_fifths(word: str, actor_base: str):
    """Reduce runs of `actor_base` ('a' or 'b') modulo 5, returning `(short_word, left_roots)`
    such that `free_red(word) == free_red(prod_fifths(left_roots) + short_word)` in F_2."""
    if actor_base not in ("a", "b"):
        raise ValueError(f"actor_base must be 'a' or 'b', got {actor_base!r}")
    validate_ab_word(word, "strip_actor_fifths input")
    lo = actor_base
    hi = INV_MAP[lo]
    patterns = (
        (hi * 5, "", hi),
        (lo * 5, "", lo),
        (hi * 4, lo, hi),
        (lo * 4, hi, lo),
        (hi * 3, lo * 2, hi),
        (lo * 3, hi * 2, lo),
    )
    cur = free_red(word)
    rts = []
    changed = True
    while changed:
        changed = False
        for pat, rep, r_ch in patterns:
            idx = cur.find(pat)
            if idx != -1:
                h = cur[:idx]
                rts.append(conj_word(h, r_ch))
                cur = free_red(h + rep + cur[idx + len(pat):])
                changed = True
                break
    if free_red(prod_fifths(rts) + cur) != free_red(word):
        raise ValueError("Internal error in strip_actor_fifths decomposition")
    return cur, rts


def _build_short_fifths(max_root_len: int = 4):
    bricks = []

    def rec(target_len: int, cur: str):
        if len(cur) == target_len:
            if INV_MAP[cur[0]] != cur[-1]:
                bricks.append((cur, cur * 5))
            return
        for c in "abAB":
            if not cur or INV_MAP[cur[-1]] != c:
                rec(target_len, cur + c)

    for length in range(1, max_root_len + 1):
        rec(length, "")
    return bricks


SHORT_FIFTHS_L4 = _build_short_fifths(4)


def solve_short_fifths(target: str, max_steps: int = 16, beam_width: int = 96, max_rise: int = 2):
    """Factor a short Burnside identity `target` into fifth powers of roots `|r|_cyc <= 4`."""
    cur_target = free_red(validate_ab_word(target, "short target"))
    if not cur_target:
        return []
    frontier = {cur_target: []}
    seen = {cur_target}
    for _ in range(max_steps):
        cand = []
        for cur, rts in frontier.items():
            n = len(cur)
            for i in range(n + 1):
                h = cur[:i]
                suf = cur[i:]
                for r, r5 in SHORT_FIFTHS_L4:
                    need = len(r5) // 2
                    if not suf.startswith(r5[:need]):
                        continue
                    nxt = free_red(h + inv_word(r5) + suf)
                    next_rts = rts + [conj_word(h, r)]
                    if not nxt:
                        if prod_fifths(next_rts) != cur_target:
                            raise ValueError("Short fifths product verification failed")
                        return next_rts
                    if len(nxt) <= n + max_rise and nxt not in seen:
                        seen.add(nxt)
                        cand.append((len(nxt), nxt, next_rts))
        if not cand:
            break
        cand.sort(key=lambda item: (item[0], item[1]))
        frontier = {nxt: rts for _, nxt, rts in cand[:beam_width]}
    return None


def compile_shear_cocycle_certificate(
    shear_name: str,
    w: str,
    k: int,
    u: str,
    outer_conj: str = "",
    expected_target: str = None,
    shorten_roots: bool = True,
):
    """Compile an exact F_2 fifth-power product and `MODE: BIDIR_EQ` certificate from
    a semidirect shear-cocycle witness `(shear_name, w, k, u)`."""
    if not isinstance(shorten_roots, bool):
        raise ValueError("shorten_roots must be a bool")
    if shear_name not in ELEMENTARY_SHEARS:
        raise ValueError(f"Unknown shear {shear_name!r}")
    if isinstance(k, bool) or not isinstance(k, int) or k not in (1, 2, 3, 4):
        raise ValueError(f"Degree k must be in {{1, 2, 3, 4}}, got {k!r}")
    w = free_red(validate_ab_word(w, "orbit seed w"))
    u = free_red(validate_ab_word(u, "cocycle u"))
    outer_conj = free_red(validate_ab_word(outer_conj, "outer_conj"))
    if not w:
        raise ValueError("orbit seed w must be nonempty")

    actor_base = ELEMENTARY_SHEARS[shear_name][1].lower()
    g = (w, k)
    c = (u, 1)
    d = sd_pow(shear_name, c, k)
    z = sd_mul(shear_name, g, sd_inv(shear_name, d))
    if z[1] != 0:
        raise ValueError("Degree mismatch on z = g c^-k")
    z0 = z[0]

    c5 = sd_pow(shear_name, c, 5)[0]
    mu1 = sd_mul(
        shear_name,
        sd_mul(shear_name, g, sd_inv(shear_name, c)),
        sd_mul(shear_name, sd_inv(shear_name, g), c),
    )[0]

    rts_c5 = solve_short_fifths(c5)
    if rts_c5 is None:
        raise ValueError(f"Cocycle norm N_tau(u)={c5!r} did not factor over L<=4 fifths")
    rts_mu1 = solve_short_fifths(mu1)
    if rts_mu1 is None:
        raise ValueError(f"Semidirect commutator mu_1={mu1!r} did not factor over L<=4 fifths")

    rts_mu = [
        sd_conj_deg0(shear_name, sd_pow(shear_name, c, -i), r)
        for i in range(k)
        for r in rts_mu1
    ]

    roots_wraw = []
    for m in (4, 3, 2, 1):
        gm_sd = sd_pow(shear_name, g, m)
        for j in range(m):
            p_sd = sd_mul(shear_name, gm_sd, sd_pow(shear_name, d, -j))
            for r in rts_mu:
                roots_wraw.append(sd_conj_deg0(shear_name, p_sd, r))
    if z0:
        roots_wraw.append(z0)
    for j in range(k):
        for r in rts_c5:
            roots_wraw.append(apply_shear(shear_name, r, 5 * j))

    w_raw = sd_pow(shear_name, g, 5)[0]
    if prod_fifths(roots_wraw) != w_raw:
        raise ValueError("Exact free-semidirect unfolding check failed on W_raw")

    short_rot, actor_rts = strip_actor_fifths(w_raw, actor_base)
    inv_actor_rts = [inv_word(r) for r in reversed(actor_rts)]
    target_built = conj_word(outer_conj, short_rot) if outer_conj else short_rot
    if expected_target is not None:
        exp_red = free_red(validate_ab_word(expected_target, "expected_target"))
        if target_built != exp_red:
            raise ValueError(
                f"Compiled target {target_built!r} does not match expected {exp_red!r}"
            )

    raw_roots = [
        conj_word(outer_conj, r) if outer_conj else r
        for r in (inv_actor_rts + roots_wraw)
        if r
    ]
    short_roots = export_product.shorten(target_built, raw_roots) if shorten_roots else list(raw_roots)
    export_product.check_product(target_built, short_roots)
    cert_text = macro_laws.roots_to_bidir_eq_cert(target_built, "", short_roots)
    return {
        "target": target_built,
        "shear": shear_name,
        "w": w,
        "k": k,
        "u": u,
        "outer_conj": outer_conj,
        "z0_root": z0,
        "norm_fifths_count": len(rts_c5),
        "comm_fifths_count": len(rts_mu1),
        "raw_fifths_count": len(raw_roots),
        "shortened_fifths_count": len(short_roots),
        "total_root_len": sum(len(r) for r in short_roots),
        "roots": short_roots,
        "cert_text": cert_text,
    }


def discover_shear_orbit_seeds(target_word: str, min_seed_len: int = 4, max_seed_len: int = 14):
    """Find all exact 5-piece elementary Whitehead shear-orbit representations
    `rotation(target_word) == strip_actor_fifths((w, k)^5)` across all rotations,
    all 8 elementary shears, and degrees `k in {1, 2, 3, 4}`."""
    w_red = free_red(validate_ab_word(target_word, "target_word"))
    if not w_red:
        raise ValueError("target_word must be nonempty")
    n = len(w_red)
    hits = []
    seen_keys = set()
    for rot in range(n):
        rotated = free_red(w_red[rot:] + w_red[:rot])
        # w_red = w_red[:rot] * rotated * (w_red[:rot])^-1
        outer_conj = w_red[:rot]
        for shear_name, (t_gen, actor_ch, _) in ELEMENTARY_SHEARS.items():
            actor_base = actor_ch.lower()
            t_inv = INV_MAP[t_gen]
            total_t_exp = rotated.count(t_gen) - rotated.count(t_inv)
            if total_t_exp % 5 != 0:
                continue
            req_seed_t_exp = total_t_exp // 5
            rot_mod5, _ = strip_actor_fifths(rotated, actor_base)
            if rot_mod5 != rotated:
                continue
            hi_len = min(max_seed_len, len(rotated))
            for s_len in range(min_seed_len, hi_len + 1):
                seed = rotated[:s_len]
                if seed.count(t_gen) - seed.count(t_inv) != req_seed_t_exp:
                    continue
                for k in (1, 2, 3, 4):
                    w_raw = sd_pow(shear_name, (seed, k), 5)[0]
                    cand_short, _ = strip_actor_fifths(w_raw, actor_base)
                    if cand_short == rotated:
                        key = (shear_name, seed, k, outer_conj)
                        if key not in seen_keys:
                            seen_keys.add(key)
                            hits.append({
                                "rot": rot,
                                "outer_conj": outer_conj,
                                "rotated_target": rotated,
                                "shear": shear_name,
                                "w": seed,
                                "k": k,
                            })
    return hits


def _enum_reduced_words(max_len: int):
    words = [""]
    layer = [""]
    for _ in range(1, max_len + 1):
        nxt = []
        for w in layer:
            for c in "abAB":
                if not w or INV_MAP[w[-1]] != c:
                    nw = w + c
                    nxt.append(nw)
                    words.append(nw)
        layer = nxt
    return words


def solve_via_shear_cocycle(target_word: str, max_cocycle_len: int = 6):
    """Automatically discover a shear-orbit seed `(shear, w, k)` and short cocycle `u`
    (`|u| <= max_cocycle_len`) for `target_word`, compiling a verified F_2 certificate."""
    if isinstance(max_cocycle_len, bool) or not isinstance(max_cocycle_len, int) or max_cocycle_len < 1:
        raise ValueError("max_cocycle_len must be a positive int")
    w_red = free_red(validate_ab_word(target_word, "target_word"))
    seeds = discover_shear_orbit_seeds(w_red)
    if not seeds:
        return {"found": False, "reason": "no_5piece_elementary_shear_orbit", "seeds_found": 0}

    hww = hww_dag.HWWCollector()
    cand_cocycles = [u for u in _enum_reduced_words(max_cocycle_len) if u]

    for seed_info in seeds:
        shear_name = seed_info["shear"]
        w = seed_info["w"]
        k = seed_info["k"]
        outer_conj = seed_info["outer_conj"]
        g = (w, k)
        for u in cand_cocycles:
            c = (u, 1)
            c5 = sd_pow(shear_name, c, 5)[0]
            if not hww.is_trivial(c5):
                continue
            mu1 = sd_mul(
                shear_name,
                sd_mul(shear_name, g, sd_inv(shear_name, c)),
                sd_mul(shear_name, sd_inv(shear_name, g), c),
            )[0]
            if not hww.is_trivial(mu1):
                continue
            if solve_short_fifths(c5, max_steps=8, beam_width=32) is None:
                continue
            if solve_short_fifths(mu1, max_steps=8, beam_width=32) is None:
                continue
            compiled = compile_shear_cocycle_certificate(
                shear_name=shear_name,
                w=w,
                k=k,
                u=u,
                outer_conj=outer_conj,
                expected_target=w_red,
            )
            compiled["found"] = True
            compiled["seeds_found"] = len(seeds)
            return compiled

    return {"found": False, "reason": "no_short_commuting_cocycle", "seeds_found": len(seeds)}


def scan_targets_shear_profile(targets_dict=None, max_norm_seed_len: int = 4):
    """Audit named targets for exact 5-piece elementary Whitehead shear-orbit seeds and
    minimum residual length after cancelling one short 5-piece shear norm."""
    if targets_dict is None:
        targets_dict = {
            "J1_control": target_net.J1_WORD,
            "J2_pentagon": target_net.J2_WORD,
            "W42_FortyTwo": "BAbABaabAABaabABAbaBabABAbaaBAAbaaBAbABaba",
            "Bridge50": "aBAbabABBabAbaBAbaBBAbabABBabbABaBAbbaBAbaBABabbAB",
            "Test54_26x28": "BAbAABAAbABabaaBaabaBAbAABAbaBaabaaBabABAAbAABAbaBaaba",
            "Bridge60_zero": "aBAbabABBabAbaBABabAbaBBAbabABabABaBAbbaBABabAbaBABabbABaBAb",
            "Pos31_diff62": free_red(
                "aabbbababbbaabbbababbaaabbababb"
                + inv_word("bbababbaaabbababbbaabbbababbbaa")
            ),
        }

    # Precompute unique mod-5 reduced 5-piece shear norms for short seeds |w| <= max_norm_seed_len
    short_seeds = [s for s in _enum_reduced_words(max_norm_seed_len) if len(s) >= 2]
    shear_norms = []
    seen_norms = set()
    hww = hww_dag.HWWCollector()
    for shear_name, (_, actor_ch, _) in ELEMENTARY_SHEARS.items():
        actor_base = actor_ch.lower()
        for s in short_seeds:
            w_raw = sd_pow(shear_name, (s, 1), 5)[0]
            if not hww.is_trivial(w_raw):
                continue
            w_short, _ = strip_actor_fifths(w_raw, actor_base)
            if w_short and w_short not in seen_norms:
                seen_norms.add(w_short)
                shear_norms.append((shear_name, s, w_short))
                inv_short = inv_word(w_short)
                if inv_short not in seen_norms:
                    seen_norms.add(inv_short)
                    shear_norms.append((shear_name, inv_word(s), inv_short))

    rows = []
    for name, word in targets_dict.items():
        w_red = free_red(validate_ab_word(word, name))
        exact_seeds = discover_shear_orbit_seeds(w_red)
        best_res_len = len(w_red)
        best_norm_meta = None
        for i in range(len(w_red) + 1):
            pref, suf = w_red[:i], w_red[i:]
            for sh_name, seed_s, norm_w in shear_norms:
                # Require prefix match of at least 8 letters to test nontrivial cancellation
                if len(norm_w) >= 8 and suf.startswith(norm_w[:8]):
                    cand = target_net.cyc_red(pref + inv_word(norm_w) + suf)
                    if len(cand) < best_res_len:
                        best_res_len = len(cand)
                        best_norm_meta = {"shear": sh_name, "seed": seed_s, "norm_len": len(norm_w)}
        rows.append({
            "name": name,
            "len": len(w_red),
            "exact_5piece_shear_seeds": len(exact_seeds),
            "first_seed": exact_seeds[0] if exact_seeds else None,
            "best_single_norm_residual_len": best_res_len,
            "best_single_norm": best_norm_meta,
        })
    return rows


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--demo-j1", action="store_true", help="discover & compile J_1 certificate from scratch")
    parser.add_argument("--solve", type=str, default=None, help="discover & compile shear-cocycle proof for WORD")
    parser.add_argument("--scan-short-targets", action="store_true", help="audit short finiteness targets")
    parser.add_argument("--emit-cert", type=pathlib.Path, default=None, help="write compiled BIDIR_EQ certificate")
    args = parser.parse_args(argv)

    modes = int(bool(args.demo_j1)) + int(args.solve is not None) + int(bool(args.scan_short_targets))
    if modes != 1:
        print("ERROR: specify exactly one of --demo-j1, --solve WORD, or --scan-short-targets", file=sys.stderr)
        return 2
    if args.emit_cert is not None and args.scan_short_targets:
        print("ERROR: --emit-cert requires --demo-j1 or --solve WORD", file=sys.stderr)
        return 2

    if args.scan_short_targets:
        print(json.dumps(scan_targets_shear_profile(), indent=2))
        return 0

    target = target_net.J1_WORD if args.demo_j1 else args.solve
    try:
        res = solve_via_shear_cocycle(target)
    except ValueError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2
    if not res.get("found"):
        print(json.dumps(res, indent=2))
        return 1
    if args.emit_cert is not None:
        if args.emit_cert.is_symlink():
            print("ERROR: refusing to write to symlink --emit-cert", file=sys.stderr)
            return 2
        args.emit_cert.write_text(res["cert_text"], encoding="utf-8")
    summary = {k: v for k, v in res.items() if k not in ("roots", "cert_text")}
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
