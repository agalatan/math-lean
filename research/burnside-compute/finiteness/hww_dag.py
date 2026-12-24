#!/usr/bin/env python3
"""Route 3 — 34-Generator HWW DAG, Sub-Tower Analyzer & Universal Macro-Law Instantiator.

Deposited by gemini-a631, task #810.

Why this exists:
  In flat {a, b} letters, HWW generator g_34 has 4,764 letters and [g_34, a] has 9,526 freely reduced
  letters (9,520 cyclically reduced), drowning flat string search. As a compressed DAG over the 32 singleton
  defining commutators g_3..g_34 (Lift/PC.md), the entire HWW basis has 34 nodes!

  Moreover:
  1. By PC34.tail_finite (Lift/PC.md), |B(2,5)| <= 5^34 follows from JUST the 33 non-defining
     generator-action memberships [g_j, a], [g_j, b] in <g_{j+1}..g_34>_B.
  2. For Reversal.lean / FortyTwo.lean, finiteness of B(2,5) already follows from the 6-dimensional
     class-4 sub-tower S_1 = <g_3, g_4> (order 15,625 in R(2,5), weight-4 element g_29 g_34^2 (inverse g_29^4 g_34^3)), specifically:
         g_3 * g_4 * g_3^2 * g_4^2 == g_4^2 * g_3^2 * g_4 * g_3   in B(2,5).
  3. Universal 2-variable exponent-5 macro laws M(X, Y) = prod_k u_k(X, Y)^5 proved in F(X, Y)
     can be instantiated on ANY pair (g_i, g_j), executing 15-30 fifth powers across huge {a, b}
     peaks in a single DAG macro step and exporting an exact F_2 fifth-power list!
"""
import argparse
import json
import os
import pathlib
import sys
import time

from macro_laws import (
    builtin_macro_laws,
    instantiate_macro,
    load_census_macro_laws,
    roots_to_bidir_eq_cert,
)
from target_net import HWWCollector, comm_w, free_red, inv_w, validate_cli_io_paths, write_json_atomic


def build_hww_generators_dag(hww: HWWCollector):
    """Recover the 32 singleton defining rows [g_j, g_i] = g_k from HWW table and compute DAG sizes."""
    defs = {1: ("GEN", "a"), 2: ("GEN", "b")}
    dag_len = {1: 1, 2: 1}  # exact unreduced tree length vs freely reduced length for small weights
    ab_words = {1: "a", 2: "b"}

    # Each generator k in 3..34 is defined by the unique singleton row (j, i) -> [k] with i in {1, 2} (or minimal)!
    singleton_defs = {}
    for j in range(2, 35):
        for i in range(1, j):
            tail = hww.rel[j][i]
            if len(tail) == 1:
                k = tail[0]
                if k > j and k not in singleton_defs:
                    singleton_defs[k] = (j, i)

    if len(singleton_defs) != 32:
        raise RuntimeError(f"Expected 32 singleton HWW definitions, found {len(singleton_defs)}")

    vec_dag = {
        1: tuple(1 if q == 0 else 0 for q in range(34)),
        2: tuple(1 if q == 1 else 0 for q in range(34)),
    }
    for k in range(3, 35):
        j, i = singleton_defs[k]
        defs[k] = ("COMM", j, i)
        dag_len[k] = 2 * dag_len[j] + 2 * dag_len[i]
        ab_words[k] = comm_w(ab_words[j], ab_words[i])
        vec_dag[k] = hww.comm_vec(vec_dag[j], vec_dag[i])
        expected_ek = tuple(1 if q == k - 1 else 0 for q in range(34))
        if vec_dag[k] != expected_ek:
            raise RuntimeError(f"Singleton DAG generator g_{k} = [g_{j}, g_{i}] != e_{k} in R(2,5)!")

    # Identify the 33 non-defining actor rows (j, i) with i in {1, 2} from Lift/PC.md!
    actor_rows = []
    for j in range(3, 35):
        for i in (1, 2):
            tail = hww.rel[j][i]
            if singleton_defs.get(tail[0] if len(tail) == 1 else -1) == (j, i):
                continue
            lhs_w = comm_w(ab_words[j], ab_words[i])
            rhs_w = ""
            rhs_vec = tuple(0 for _ in range(34))
            for t in tail:
                rhs_w = free_red(rhs_w + ab_words[t])
                rhs_vec = hww.mul_vec(rhs_vec, vec_dag[t])
            rel_w = free_red(lhs_w + inv_w(rhs_w))
            if hww.comm_vec(vec_dag[j], vec_dag[i]) != rhs_vec:
                raise RuntimeError(f"Actor row ({j}, {i}) failed R(2,5) DAG vector check!")
            if len(rel_w) <= 1200 and not hww.is_trivial(rel_w):
                raise RuntimeError(f"Actor row ({j}, {i}) failed flat string R(2,5) check!")
            actor_rows.append({
                "j": j,
                "i": i,
                "tail": tail,
                "ab_freely_reduced_len": len(rel_w),
            })

    if len(actor_rows) != 33:
        raise RuntimeError(f"Expected exactly 33 non-defining actor rows (Lift/PC.md), got {len(actor_rows)}")

    return defs, ab_words, actor_rows


def free_red_gens(word) -> tuple:
    """Free reduction of a signed HWW generator word (entries in {-34..-1, 1..34})."""
    st = []
    for g in word:
        if type(g) is not int or g == 0 or abs(g) > 34:
            raise ValueError(f"Invalid HWW generator index {g!r}")
        if st and st[-1] == -g:
            st.pop()
        else:
            st.append(g)
    return tuple(st)


def inv_gens(word) -> tuple:
    """Formal inverse of a signed HWW generator word."""
    return tuple(-int(g) for g in reversed(word))


def expand_gen_word(word, ab_words: dict) -> str:
    """Expand a signed HWW generator tuple into its exact freely reduced {a, b} word."""
    acc = ""
    for g in word:
        gi = int(g)
        acc = free_red(acc + (ab_words[gi] if gi > 0 else inv_w(ab_words[-gi])))
    return acc


def collect_with_actor_tails(hww: HWWCollector, gen_word, max_steps: int = 500000) -> dict:
    """Exact left-normal-form HWW commutator collection on a signed generator word in {+-1..+-34}.

    Uses the exact conjugation identity (x_1 ... x_m) * g = g * prod_r (x_r * [x_r, g]) on the
    collected suffix e[g+1..34] so intermediate state stays O(34) and terminates in milliseconds.
    Count every swap in the collection of the freely reduced input, including
    commuting pairs with empty tail. Defining and non-defining rows partition
    these swaps. PC actor rows are the subset of non-defining rows with i = 1 or 2.
    Fifth-power counts include replacing g_k^-1 by g_k^4 and removing g_k^5.
    """
    singleton_defs = {}
    for j in range(2, 35):
        for i in range(1, j):
            tail = hww.rel[j][i]
            if len(tail) == 1:
                k = tail[0]
                if k > j and k not in singleton_defs:
                    singleton_defs[k] = (j, i)
    defining_pairs = set(singleton_defs.values())

    e = [0] * 35  # 1-indexed exponent vector in 0..4
    comm_counts = {}
    fifth_counts = {}
    steps = 0

    def mul_gen(g: int) -> None:
        nonlocal steps
        suf = []
        for k in range(g + 1, 35):
            if e[k]:
                suf.append((k, e[k]))
                e[k] = 0
        if e[g] == 4:
            e[g] = 0
            fifth_counts[g] = fifth_counts.get(g, 0) + 1
        else:
            e[g] += 1
        for k, cnt in suf:
            tail = hww.rel[k][g]
            for _ in range(cnt):
                steps += 1
                if steps > max_steps:
                    raise RuntimeError(f"collect_with_actor_tails exceeded max_steps={max_steps}")
                pair = (k, g)
                comm_counts[pair] = comm_counts.get(pair, 0) + 1
                mul_gen(k)
                for t in tail:
                    mul_gen(t)

    for g in free_red_gens(gen_word):
        if g > 0:
            mul_gen(g)
        else:
            k = -g
            fifth_counts[k] = fifth_counts.get(k, 0) + 1
            for _ in range(4):
                mul_gen(k)

    nf = tuple(e[1:35])
    def_rows = {f"{j},{i}": c for (j, i), c in sorted(comm_counts.items()) if (j, i) in defining_pairs}
    nondef_rows = {f"{j},{i}": c for (j, i), c in sorted(comm_counts.items()) if (j, i) not in defining_pairs}
    actor_rows = {
        f"{j},{i}": c
        for (j, i), c in sorted(comm_counts.items())
        if (j, i) not in defining_pairs and i in (1, 2)
    }
    return {
        "normal_form": nf,
        "is_trivial_in_r25": all(x == 0 for x in nf),
        "total_comm_steps": steps,
        "defining_row_counts": def_rows,
        "non_defining_row_counts": nondef_rows,
        "pc_actor_row_counts": actor_rows,
        "fifth_power_counts": {str(k): v for k, v in sorted(fifth_counts.items())},
        "distinct_non_defining_rows": len(nondef_rows),
    }


def _gen_word_from_ab(ab_law: str, u_gen: tuple, v_gen: tuple) -> tuple:
    """Substitute (a, b) |-> (u_gen, v_gen) directly inside the compressed 34-generator DAG."""
    sub = {"a": u_gen, "b": v_gen, "A": inv_gens(u_gen), "B": inv_gens(v_gen)}
    out = []
    for ch in ab_law:
        out.extend(sub[ch])
    return free_red_gens(out)


def dag_macro_search(
    lhs_gens,
    rhs_gens,
    ab_words: dict,
    macros: list = None,
    macro_pairs: list = None,
    beam_width: int = 256,
    max_steps: int = 12,
    max_dag_len: int = 80,
    max_dag_root_len: int = 3,
    min_macro_overlap: int = 4,
) -> dict:
    """Compressed 34-generator DAG + universal macro-law bidirectional equality prover.

    Searches for a chain of compressed generator moves (short DAG fifth powers u^5 and
    universal 2-variable macro laws M(u, v) = prod r_k(u, v)^5 instantiated on generator pairs)
    transforming `lhs_gens` into `rhs_gens`, and unfolds any hit into an exact flat F_2
    `MODE: BIDIR_EQ` certificate accepted by `verifier/verify_cert.py` under `python3 -O`!
    """
    lhs_g = free_red_gens(lhs_gens)
    rhs_g = free_red_gens(rhs_gens)
    lhs_ab = expand_gen_word(lhs_g, ab_words)
    rhs_ab = expand_gen_word(rhs_g, ab_words)

    if lhs_g == rhs_g:
        cert = roots_to_bidir_eq_cert(lhs_ab, rhs_ab, [])
        return {"found": True, "dag_steps": 0, "num_flat_fifths": 0, "cert_text": cert, "visited": 1}

    if macros is None:
        macros = builtin_macro_laws()

    # Build generator pairs (u, v) present in lhs/rhs (plus any explicitly supplied pairs)
    present_gens = sorted({abs(g) for g in lhs_g + rhs_g})
    pairs = []
    seen_pairs = set()
    if macro_pairs:
        for u_p, v_p in macro_pairs:
            ut, vt = free_red_gens(u_p), free_red_gens(v_p)
            if ut and vt and (ut, vt) not in seen_pairs:
                seen_pairs.add((ut, vt))
                pairs.append((ut, vt))
    for i_idx in range(len(present_gens)):
        for j_idx in range(len(present_gens)):
            if i_idx == j_idx:
                continue
            ut, vt = (present_gens[i_idx],), (present_gens[j_idx],)
            if (ut, vt) not in seen_pairs:
                seen_pairs.add((ut, vt))
                pairs.append((ut, vt))

    # Pre-compile macro templates on all active generator pairs: each entry has
    # (name, dag_relator, sign_flip_roots_fn) where inserting dag_relator^-1 at prefix H
    # applies `roots_for_inv_rel` (an ordered list of F_2 roots whose 5th-power product == dag_relator in F_2).
    macro_templates = []
    for m in macros:
        for ut, vt in pairs:
            rel_g = _gen_word_from_ab(m["law_word"], ut, vt)
            if not rel_g:
                continue
            u_ab = expand_gen_word(ut, ab_words)
            v_ab = expand_gen_word(vt, ab_words)
            inst = instantiate_macro(m, u_ab, v_ab)
            # Forward: canceling rel_g multiplies by rel_g^-1 => left-multiply by [H r_1 H^-1, ..., H r_k H^-1]^-5
            macro_templates.append((m["name"], rel_g, inst["inst_roots"]))
            # Inverse: canceling rel_g^-1 multiplies by rel_g => roots are [r_k^-1, ..., r_1^-1]
            inv_roots = [inv_w(r) for r in reversed(inst["inst_roots"])]
            macro_templates.append((m["name"] + "_inv", inv_gens(rel_g), inv_roots))

    # Node format: (parent_idx, prefix_gens, flat_roots_list, cur_gens)
    # Applying a step replaces `cur = H + T` with `H + rel_g^-1 + T`, which in F_2 left-multiplies by
    # `(H_ab * r_k * H_ab^-1)^-5 ... (H_ab * r_1 * H_ab^-1)^-5` (i.e. roots `[H_ab*r_1*H_ab^-1, ...]`).
    hist_L = [(-1, (), [], lhs_g)]
    hist_R = [(-1, (), [], rhs_g)]
    seen_L = {lhs_g: 0}
    seen_R = {rhs_g: 0}
    beam_L = [0]
    beam_R = [0]

    def expand_node(hist, h_idx, seen_own, target_g):
        cur = hist[h_idx][3]
        n = len(cur)
        cands = []

        # (1) Universal macro-law moves (replace matching subword of rel_g of length >= min_ov with inverse remainder)
        for mname, rel_g, flat_roots in macro_templates:
            rl = len(rel_g)
            min_ov = min(rl, max(min_macro_overlap, rl // 2))
            for pos in range(n):
                k = 0
                while pos + k < n and k < rl and cur[pos + k] == rel_g[k]:
                    k += 1
                if k < min_ov:
                    continue
                rem_inv = inv_gens(rel_g[k:])
                nxt = free_red_gens(cur[:pos] + rem_inv + cur[pos + k :])
                if len(nxt) > max_dag_len or nxt in seen_own:
                    continue
                gap = len(free_red_gens(nxt + inv_gens(target_g)))
                cands.append((gap, len(nxt), h_idx, cur[:pos], flat_roots, nxt, mname))

        # (2) Compressed DAG fifth-power moves u^5 for contiguous subwords |u| <= max_dag_root_len
        for pos in range(n):
            for p in range(1, min(max_dag_root_len, n - pos) + 1):
                u = cur[pos : pos + p]
                if u[0] == -u[-1]:
                    continue
                u5 = u * 5
                k = p
                while pos + k < n and k < 5 * p and cur[pos + k] == u5[k]:
                    k += 1
                if k < max(1, (3 * p) // 2) and not (p == 1 and k >= 2):
                    continue
                rem_inv = inv_gens(u5[k:])
                nxt = free_red_gens(cur[:pos] + rem_inv + cur[pos + k :])
                if len(nxt) > max_dag_len or nxt in seen_own:
                    continue
                u_ab = expand_gen_word(u, ab_words)
                gap = len(free_red_gens(nxt + inv_gens(target_g)))
                # A nonempty DAG root can expand to the free identity, e.g. [b,a] g_3^-1.
                roots = [u_ab] if u_ab else []
                cands.append((gap, len(nxt), h_idx, cur[:pos], roots, nxt, "dag_fifth"))
        return cands

    def unfold_chain(hist, leaf_idx):
        chain = []
        cur_i = leaf_idx
        while cur_i != 0:
            p_i, pref_g, f_roots, _w = hist[cur_i]
            chain.append((pref_g, f_roots))
            cur_i = p_i
        chain.reverse()
        conj_roots = []
        for pref_g, f_roots in chain:
            h_ab = expand_gen_word(pref_g, ab_words)
            h_inv = inv_w(h_ab)
            for r in f_roots:
                conj_roots.append(free_red(h_ab + r + h_inv))
        return conj_roots, len(chain)

    hit_L, hit_R = -1, -1
    for _step in range(1, max_steps + 1):
        for side in (0, 1):
            if hit_L >= 0:
                break
            cur_beam = beam_L if side == 0 else beam_R
            hist = hist_L if side == 0 else hist_R
            seen_own = seen_L if side == 0 else seen_R
            seen_opp = seen_R if side == 0 else seen_L
            target_g = rhs_g if side == 0 else lhs_g
            if not cur_beam:
                continue
            all_cands = []
            for h_idx in cur_beam:
                all_cands.extend(expand_node(hist, h_idx, seen_own, target_g))
            all_cands.sort(key=lambda x: (x[0], x[1], x[5]))
            nxt_beam = []
            for _gap, _ln, p_idx, pref_g, f_roots, nxt, _tag in all_cands:
                if nxt in seen_own:
                    continue
                nid = len(hist)
                hist.append((p_idx, pref_g, f_roots, nxt))
                seen_own[nxt] = nid
                if nxt in seen_opp:
                    hit_L = nid if side == 0 else seen_opp[nxt]
                    hit_R = seen_opp[nxt] if side == 0 else nid
                    break
                if len(nxt_beam) < beam_width:
                    nxt_beam.append(nid)
            if side == 0:
                beam_L = nxt_beam
            else:
                beam_R = nxt_beam
        if hit_L >= 0:
            break

    if hit_L < 0:
        return {
            "found": False,
            "dag_steps": 0,
            "num_flat_fifths": 0,
            "cert_text": "",
            "visited": len(seen_L) + len(seen_R),
        }

    roots_L, steps_L = unfold_chain(hist_L, hit_L)
    roots_R, steps_R = unfold_chain(hist_R, hit_R)
    # Path L transforms lhs -> M via left-multiplying by (roots_L[k])^-5;
    # Path R transforms rhs -> M via left-multiplying by (roots_R[k])^-5;
    # Reversing Path R transforms M -> rhs via left-multiplying by (roots_R[k]^-1)^-5 in reverse order!
    full_roots = roots_L + [inv_w(r) for r in reversed(roots_R)]
    cert = roots_to_bidir_eq_cert(lhs_ab, rhs_ab, full_roots)
    return {
        "found": True,
        "dag_steps": steps_L + steps_R,
        "num_flat_fifths": len(full_roots),
        "cert_text": cert,
        "visited": len(seen_L) + len(seen_R),
    }


def universal_two_power_macros():
    """Return verified universal 2-variable fifth-power macro laws from `macro_laws.py`."""
    return builtin_macro_laws()


def instantiate_macro_on_pair(macro: dict, u_word: str, v_word: str) -> dict:
    inst = instantiate_macro(macro, u_word, v_word)
    return {
        "macro": inst["macro"],
        "instantiated_len": inst["instantiated_len"],
        "num_fifths": inst["num_fifths"],
    }


def run_dag_analysis(telemetry_path: str = "", include_actor_tails: bool = True) -> dict:
    t0 = time.time()
    hww = HWWCollector()
    _, ab_words, actor_rows = build_hww_generators_dag(hww)

    # Sort the 33 PC actor rows by freely-reduced {a,b} length to expose the easiest inductive targets!
    actor_rows_sorted = sorted(actor_rows, key=lambda r: r["ab_freely_reduced_len"])

    # Verify macro instantiation directly on (g_3, g_4) (the order-15,625 Reversal.lean pair!),
    # including J1_pentagon_25 (25 fifth powers, instantiated on (g_3, g_4)!)
    macros = universal_two_power_macros()
    census_macros = load_census_macro_laws()
    macro_checks = [instantiate_macro_on_pair(m, ab_words[3], ab_words[4]) for m in macros]

    # Verify Reversal.lean target on (g_3, g_4): g_3 g_4 g_3^2 g_4^2 == g_4^2 g_3^2 g_4 g_3
    g3, g4 = ab_words[3], ab_words[4]
    rev_lhs = free_red(g3 + g4 + g3 + g3 + g4 + g4)
    rev_rhs = free_red(g4 + g4 + g3 + g3 + g4 + g3)
    rev_rel = free_red(rev_lhs + inv_w(rev_rhs))
    if not hww.is_trivial(rev_rel):
        raise RuntimeError("Reversal (g_3, g_4) relation failed HWW check!")

    rev_gen_word = (3, 4, 3, 3, 4, 4, -3, -4, -3, -3, -4, -4)
    rev_tails = collect_with_actor_tails(hww, rev_gen_word) if include_actor_tails else None
    if rev_tails is not None and not rev_tails["is_trivial_in_r25"]:
        raise RuntimeError("collect_with_actor_tails did not collect Reversal(g_3, g_4) to trivial normal form!")

    report = {
        "num_hww_generators": 34,
        "num_pc_actor_memberships": len(actor_rows),
        "g3_len": len(g3),
        "g4_len": len(g4),
        "g34_freely_reduced_len": len(ab_words[34]),
        "reversal_g3_g4_len": len(rev_rel),
        "shortest_8_pc_actor_rows": actor_rows_sorted[:8],
        "verified_macro_instantiations_on_g3_g4": macro_checks,
        "census_macro_count": len(census_macros),
        "reversal_actor_tails": rev_tails,
        "elapsed_s": round(time.time() - t0, 3),
    }

    if telemetry_path:
        with open(telemetry_path, "a", encoding="utf-8") as tf:
            tf.write(json.dumps({
                "job": "hww_dag",
                "engine": "hww_dag",
                "status": "DAG_VERIFIED",
                "actor_rows": len(actor_rows),
                "min_actor_len": actor_rows_sorted[0]["ab_freely_reduced_len"],
                "max_actor_len": actor_rows_sorted[-1]["ab_freely_reduced_len"],
                "reversal_len": len(rev_rel),
                "verified_macros": len(macros) + len(census_macros),
                "elapsed_s": report["elapsed_s"],
            }) + "\n")
    return report


def main():
    ap = argparse.ArgumentParser(description="Route 3 HWW 34-generator DAG & macro-law analyzer/prover")
    ap.add_argument("--telemetry", default="", help="Append JSONL status")
    ap.add_argument("--out", default="", help="Write JSON report")
    ap.add_argument("--macro-demo", action="store_true",
                    help="Run compressed DAG macro-prover demo on J_1(g_3, g_4) and emit cert")
    ap.add_argument("--emit-cert", default="", help="Write unfolded F_2 BIDIR_EQ certificate from --macro-demo")
    args = ap.parse_args()
    if args.emit_cert and not args.macro_demo:
        sys.exit("ERROR: --emit-cert requires --macro-demo")
    validate_cli_io_paths(
        [],
        [("--telemetry", args.telemetry), ("--out", args.out), ("--emit-cert", args.emit_cert)],
    )

    rep = run_dag_analysis(telemetry_path=args.telemetry)
    if args.macro_demo:
        hww = HWWCollector()
        _, ab_words, _ = build_hww_generators_dag(hww)
        j1_m = [m for m in builtin_macro_laws() if m["name"] == "J1_pentagon_25"][0]
        j1_dag = _gen_word_from_ab(j1_m["law_word"], (3,), (4,))
        res = dag_macro_search(
            j1_dag, (), ab_words, macros=[j1_m], macro_pairs=[((3,), (4,))],
            beam_width=16, max_steps=2, max_dag_len=120,
        )
        if not res["found"]:
            raise RuntimeError("DAG macro-prover demo failed to solve J_1(g_3, g_4)!")
        rep["macro_demo"] = {
            "dag_len": len(j1_dag),
            "dag_steps": res["dag_steps"],
            "num_flat_fifths": res["num_flat_fifths"],
        }
        if args.emit_cert:
            dest = pathlib.Path(args.emit_cert)
            tmp_c = dest.parent / f".{dest.name}.tmp.{os.getpid()}"
            tmp_c.write_text(res["cert_text"], encoding="utf-8")
            os.replace(tmp_c, dest)
        print(f"DAG macro-prover demo solved J_1(g_3, g_4) (dag_len={len(j1_dag)}) in "
              f"{res['dag_steps']} DAG step -> {res['num_flat_fifths']} exact flat F_2 fifth powers!")

    if args.out:
        write_json_atomic(args.out, rep)
    shortest = rep["shortest_8_pc_actor_rows"][0]
    rt = rep["reversal_actor_tails"]
    print(f"HWW 34-Gen DAG ready in {rep['elapsed_s']}s: all 33 Lift/PC.md actor rows verified in R(2,5) "
          f"(shortest=({shortest['j']},{shortest['i']}) len {shortest['ab_freely_reduced_len']}, "
          f"g_34 len {rep['g34_freely_reduced_len']}, Reversal(g3,g4) len {rep['reversal_g3_g4_len']}, "
          f"non-defining rows in Reversal={rt['distinct_non_defining_rows']})")


if __name__ == "__main__":
    main()
