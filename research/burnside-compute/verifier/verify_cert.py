#!/usr/bin/env python3
"""Hardened independent free-group certificate verifier for burnside-compute (gemini-a631, task #810).

Shares zero code with the C++ search engines and uses zero `assert` statements (safe under `python3 -O`).
Binds every proof to an explicit CLI-supplied target word or equation so a log for a different word cannot pass.

Supported proof modes:
  1. COLLAPSE   (--target W):
       Cyclic fifth-power collapse of W to the empty word in F_2.
  2. MIRROR     (--target W):
       Two cyclic fifth-power paths from W to end_1 and end_2 with tau_b(W) ~ W^-1 and tau_b(end_1) ~ end_2,
       certifying W ~ W^-1 in B(2,5) and hence W = 1 by odd exponent 5.
  3. BIDIR_CONJ (--target W_A --target-b W_B):
       Two cyclic fifth-power paths from W_A and W_B to a common canonical cyclic word `mid`, certifying
       that W_A and W_B are conjugate modulo fifth powers (e.g. J_2 ~ Y_1^5 in G_5 across all gamma_3 phases).
  4. BIDIR_EQ   (--lhs U --rhs V [--emit-factors OUT.json]):
       Two linear fifth-power paths from freely reduced U and V to the exact same freely reduced word `mid`,
       certifying U * V^-1 in F_2^5 and reconstructing + verifying the explicit product of conjugated 5th powers.
"""
import argparse
import json
import re
import sys

ORDER = {c: i for i, c in enumerate("abAB")}
VALID_CHARS = set("abAB")

RE_MODE = re.compile(r"^MODE:\s*(COLLAPSE|MIRROR|BIDIR_CONJ|BIDIR_EQ)\s*$")
RE_MIRROR_AUT = re.compile(r"^MIRROR_AUT:\s*([abAB]{4})\s*$")
RE_SECTION = re.compile(r"^\[(PATH 1|PATH 2|PATH A|PATH B|PATH LHS|PATH RHS)\]\s*$")
RE_START = re.compile(r"^Start \(len (\d+)\): ([abAB]*)\s*$")
RE_CYC_TURN = re.compile(r"^\s*Turn (\d+): rot=(\d+), mult by \(([abAB]+)\)\^-5 -> len (\d+)(?:\s+\(.*\))?\s*$")
RE_LIN_TURN = re.compile(r"^\s*LinearTurn (\d+): pos=(\d+), insert \(([abAB]+)\)\^-5 -> len (\d+)(?:\s+\(.*\))?\s*$")


def reject(msg: str) -> None:
    sys.stderr.write(f"REJECTED: {msg}\n")
    sys.exit(1)


def check_word_chars(w: str, label: str) -> None:
    if any(ch not in VALID_CHARS for ch in w):
        reject(f"{label} contains characters outside abAB: {w!r}")


def inv_word(w: str) -> str:
    return w[::-1].swapcase()


VALID_WB2_AUTS = {"aBAb", "AbaB", "ABab", "baBA", "BAba", "bABa", "BaAb"}


def apply_wb2_aut(map4: str, w: str) -> str:
    if map4 not in VALID_WB2_AUTS:
        reject(f"invalid W(B_2) signed generator automorphism {map4!r}")
    return w.translate(str.maketrans("abAB", map4))


def free_red(w: str) -> str:
    st = []
    for c in w:
        if st and st[-1] == c.swapcase():
            st.pop()
        else:
            st.append(c)
    return "".join(st)


def cyc_red(w: str) -> str:
    r = free_red(w)
    i, j = 0, len(r)
    while j - i >= 2 and r[i] == r[j - 1].swapcase():
        i += 1
        j -= 1
    return r[i:j]


def least_rot(w: str) -> str:
    if not w:
        return ""
    return min((w[i:] + w[:i] for i in range(len(w))), key=lambda u: [ORDER[c] for c in u])


def canon_cyc(w: str) -> str:
    return least_rot(cyc_red(w))


def replay_cyclic_chain(start_line_info, turns):
    if start_line_info is None:
        reject("missing Start line in cyclic chain")
    declared_len, start_word = start_line_info
    if len(start_word) != declared_len:
        reject(f"Start length mismatch: header says {declared_len}, actual {len(start_word)}")
    if start_word != canon_cyc(start_word):
        reject("Start word is not in canonical cyclic normal form")
    cur = start_word
    peak = len(cur)
    for idx, (turn_no, r, s, next_len) in enumerate(turns, 1):
        if turn_no != idx:
            reject(f"non-sequential Turn index: expected {idx}, got {turn_no}")
        if len(cur) == 0:
            if r != 0:
                reject(f"turn {idx}: rotation {r} out of bounds on empty word")
        elif not (0 <= r < len(cur)):
            reject(f"turn {idx}: rotation {r} out of bounds for length {len(cur)}")
        rot_cur = cur[r:] + cur[:r] if cur else ""
        cur = canon_cyc(inv_word(s) * 5 + rot_cur)
        if len(cur) != next_len:
            reject(f"turn {idx}: replay length {len(cur)} != declared {next_len}")
        if len(cur) > peak:
            peak = len(cur)
    return start_word, cur, len(turns), peak


def replay_linear_chain(start_line_info, turns):
    if start_line_info is None:
        reject("missing Start line in linear chain")
    declared_len, start_word = start_line_info
    if len(start_word) != declared_len:
        reject(f"Start length mismatch: header says {declared_len}, actual {len(start_word)}")
    if start_word != free_red(start_word):
        reject("Linear Start word is not freely reduced")
    cur = start_word
    peak = len(cur)
    factors = []  # P_i = (h_i * s_i^-1 * h_i^-1)^5 such that P_k ... P_1 * start = cur
    for idx, (turn_no, pos, s, next_len) in enumerate(turns, 1):
        if turn_no != idx:
            reject(f"non-sequential LinearTurn index: expected {idx}, got {turn_no}")
        if not (0 <= pos <= len(cur)):
            reject(f"linear turn {idx}: pos={pos} out of bounds for length {len(cur)}")
        h = cur[:pos]
        factors.append((h, inv_word(s)))  # base root r = h * s^-1 * h^-1
        cur = free_red(h + inv_word(s) * 5 + cur[pos:])
        if len(cur) != next_len:
            reject(f"linear turn {idx}: replay length {len(cur)} != declared {next_len}")
        if len(cur) > peak:
            peak = len(cur)
    return start_word, cur, factors, peak


def parse_stream(lines):
    mode = "COLLAPSE"
    mode_seen = False
    mirror_aut = "aBAb"  # default tau_b (b <-> B)
    aut_seen = False
    sections = {}
    cur_sec = "DEFAULT"
    for raw in lines:
        line = raw.rstrip("\r\n")
        mm = RE_MODE.match(line)
        if mm:
            if mode_seen:
                reject("multiple MODE headers in certificate stream")
            mode = mm.group(1)
            mode_seen = True
            continue
        ma = RE_MIRROR_AUT.match(line)
        if ma:
            if aut_seen:
                reject("multiple MIRROR_AUT headers in certificate stream")
            mirror_aut = ma.group(1)
            aut_seen = True
            continue
        ms = RE_SECTION.match(line)
        if ms:
            cur_sec = ms.group(1)
            if cur_sec in sections:
                reject(f"duplicate section [{cur_sec}]")
            sections[cur_sec] = {"start": None, "cyc_turns": [], "lin_turns": []}
            continue
        m_st = RE_START.match(line)
        if m_st:
            entry = sections.setdefault(cur_sec, {"start": None, "cyc_turns": [], "lin_turns": []})
            if entry["start"] is not None:
                reject(f"multiple Start lines in section [{cur_sec}]")
            entry["start"] = (int(m_st.group(1)), m_st.group(2))
            continue
        m_ct = RE_CYC_TURN.match(line)
        if m_ct:
            if cur_sec not in sections or sections[cur_sec]["start"] is None:
                reject("Turn line appeared before Start line")
            sections[cur_sec]["cyc_turns"].append(
                (int(m_ct.group(1)), int(m_ct.group(2)), m_ct.group(3), int(m_ct.group(4)))
            )
            continue
        m_lt = RE_LIN_TURN.match(line)
        if m_lt:
            if cur_sec not in sections or sections[cur_sec]["start"] is None:
                reject("LinearTurn line appeared before Start line")
            sections[cur_sec]["lin_turns"].append(
                (int(m_lt.group(1)), int(m_lt.group(2)), m_lt.group(3), int(m_lt.group(4)))
            )
            continue
        if re.search(r"\b(Start \(len|Turn \d+:|LinearTurn \d+:|MIRROR_AUT:)", line):
            reject(f"malformed certificate line: {line!r}")
    return mode, mirror_aut, sections


def main():
    ap = argparse.ArgumentParser(description="Independent free-group certificate verifier")
    ap.add_argument("--target", help="Expected target word W (for COLLAPSE, MIRROR, BIDIR_CONJ)")
    ap.add_argument("--target-b", help="Expected second word W_B (for BIDIR_CONJ)")
    ap.add_argument("--lhs", help="Expected LHS word U (for BIDIR_EQ)")
    ap.add_argument("--rhs", help="Expected RHS word V (for BIDIR_EQ)")
    ap.add_argument("--emit-factors", help="Write verified conjugated fifth-power roots to JSON")
    ap.add_argument("cert_file", nargs="?", help="Certificate file (default: stdin)")
    args = ap.parse_args()

    stream = open(args.cert_file, "r", encoding="utf-8") if args.cert_file else sys.stdin
    mode, mirror_aut, sections = parse_stream(stream)
    if args.cert_file:
        stream.close()

    if mode == "COLLAPSE":
        if args.target is None:
            reject("COLLAPSE mode requires --target <word>")
        check_word_chars(args.target, "--target")
        if set(sections.keys()) != {"DEFAULT"}:
            reject(f"unexpected sections in COLLAPSE mode: {sorted(sections.keys())}")
        sec = sections["DEFAULT"]
        if sec["lin_turns"]:
            reject("LinearTurn not allowed in COLLAPSE mode")
        start_w, end_w, n_turns, peak = replay_cyclic_chain(sec["start"], sec["cyc_turns"])
        if start_w != canon_cyc(args.target):
            reject(f"Start word {start_w!r} != canonical target {canon_cyc(args.target)!r}")
        if end_w != "":
            reject(f"replay ended at non-empty word of length {len(end_w)}")
        print(f"ACCEPTED [COLLAPSE]: target (len {len(start_w)}) is 1 in F_2/F_2^5 "
              f"via {n_turns} fifth-power steps (cyclic peak {peak})")
        return

    if mode == "MIRROR":
        if args.target is None:
            reject("MIRROR mode requires --target <word>")
        check_word_chars(args.target, "--target")
        exp_canon = canon_cyc(args.target)
        if canon_cyc(apply_wb2_aut(mirror_aut, args.target)) != canon_cyc(inv_word(args.target)):
            reject(f"target word does not satisfy aut({mirror_aut})(target) ~_cyc target^-1; mirror test invalid")
        if set(sections.keys()) != {"PATH 1", "PATH 2"}:
            reject("MIRROR mode requires exactly [PATH 1] and [PATH 2]")
        s1, end1, t1, pk1 = replay_cyclic_chain(sections["PATH 1"]["start"], sections["PATH 1"]["cyc_turns"])
        s2, end2, t2, pk2 = replay_cyclic_chain(sections["PATH 2"]["start"], sections["PATH 2"]["cyc_turns"])
        if s1 != exp_canon or s2 != exp_canon:
            reject("PATH 1 or PATH 2 Start word does not match canonical --target")
        if canon_cyc(apply_wb2_aut(mirror_aut, end1)) != end2:
            reject(f"mirror endpoint mismatch under {mirror_aut}: "
                   f"canon(aut(end1))={canon_cyc(apply_wb2_aut(mirror_aut, end1))!r} != end2={end2!r}")
        print(f"ACCEPTED [MIRROR aut={mirror_aut}]: target ~ target^-1 in B(2,5) => target = 1 "
              f"(steps {t1}+{t2}, cyclic peak {max(pk1, pk2)}, meet len {len(end1)})")
        return

    if mode == "BIDIR_CONJ":
        if args.target is None or args.target_b is None:
            reject("BIDIR_CONJ mode requires both --target <W_A> and --target-b <W_B>")
        check_word_chars(args.target, "--target")
        check_word_chars(args.target_b, "--target-b")
        if set(sections.keys()) != {"PATH A", "PATH B"}:
            reject("BIDIR_CONJ mode requires exactly [PATH A] and [PATH B]")
        sa, enda, ta, pka = replay_cyclic_chain(sections["PATH A"]["start"], sections["PATH A"]["cyc_turns"])
        sb, endb, tb, pkb = replay_cyclic_chain(sections["PATH B"]["start"], sections["PATH B"]["cyc_turns"])
        if sa != canon_cyc(args.target):
            reject("PATH A Start does not match --target")
        if sb != canon_cyc(args.target_b):
            reject("PATH B Start does not match --target-b")
        if enda != endb:
            reject(f"PATH A and PATH B endpoints do not match ({len(enda)} vs {len(endb)} letters)")
        print(f"ACCEPTED [BIDIR_CONJ]: target_A and target_B are conjugate modulo fifth powers "
              f"(steps {ta}+{tb}, cyclic peak {max(pka, pkb)}, meet len {len(enda)})")
        return

    if mode == "BIDIR_EQ":
        if args.lhs is None or args.rhs is None:
            reject("BIDIR_EQ mode requires --lhs <U> and --rhs <V>")
        check_word_chars(args.lhs, "--lhs")
        check_word_chars(args.rhs, "--rhs")
        if set(sections.keys()) != {"PATH LHS", "PATH RHS"}:
            reject("BIDIR_EQ mode requires exactly [PATH LHS] and [PATH RHS]")
        sl, mid_l, fac_l, pkl = replay_linear_chain(sections["PATH LHS"]["start"], sections["PATH LHS"]["lin_turns"])
        sr, mid_r, fac_r, pkr = replay_linear_chain(sections["PATH RHS"]["start"], sections["PATH RHS"]["lin_turns"])
        if sl != free_red(args.lhs):
            reject("PATH LHS Start does not match freely reduced --lhs")
        if sr != free_red(args.rhs):
            reject("PATH RHS Start does not match freely reduced --rhs")
        if mid_l != mid_r:
            reject("PATH LHS and PATH RHS endpoints do not coincide")
        # Reconstruct exact product L^-1 * R = P_1^-1 ... P_a^-1 * Q_b ... Q_1 = lhs * rhs^-1 in F_2!
        # Since P_i = (h_i * r_i * h_i^-1)^5, P_i^-1 = (h_i * r_i^-1 * h_i^-1)^5.
        roots = []
        acc = ""
        for h, r in fac_l:
            conj_root = free_red(h + inv_word(r) + inv_word(h))
            roots.append(conj_root)
            acc = free_red(acc + conj_root * 5)
        for h, r in reversed(fac_r):
            conj_root = free_red(h + r + inv_word(h))
            roots.append(conj_root)
            acc = free_red(acc + conj_root * 5)
        expected_diff = free_red(args.lhs + inv_word(args.rhs))
        if acc != expected_diff:
            reject("internal free-group product reconstruction failed to match lhs * rhs^-1")
        if args.emit_factors:
            with open(args.emit_factors, "w", encoding="utf-8") as out_f:
                json.dump({"lhs": args.lhs, "rhs": args.rhs, "num_fifth_powers": len(roots), "roots": roots}, out_f, indent=2)
        print(f"ACCEPTED [BIDIR_EQ]: lhs * rhs^-1 is an exact product of {len(roots)} fifth powers in F_2 "
              f"(steps {len(fac_l)}+{len(fac_r)}, linear peak {max(pkl, pkr)}, meet len {len(mid_l)})")
        return


if __name__ == "__main__":
    main()
