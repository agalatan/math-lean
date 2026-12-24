#!/usr/bin/env python3
"""Hardened independent free-group certificate verifier for burnside-compute (gemini-a631, task #810).

Shares zero code with the C++ search engines and uses zero `assert` statements (safe under `python3 -O`).
Binds every proof strictly to the CLI-requested statement shape (independent of the certificate's MODE header)
and optionally enforces a cyclic root-length ceiling (`--max-root-len P`, e.g. P=5 for G_5 light-only claims).

Supported CLI statement shapes:
  1. Single-word triviality (`--target W`, no `--target-b`/`--lhs`/`--rhs`):
       Accepts ONLY `MODE: COLLAPSE` (cyclic collapse to empty word) or `MODE: MIRROR` (two cyclic paths
       meeting under a verified inversion-preserving W(B_2) signed generator automorphism sending W to W^-1).
  2. Two-word conjugacy (`--target W_A --target-b W_B`, no `--lhs`/`--rhs`):
       Accepts ONLY `MODE: BIDIR_CONJ` (two cyclic fifth-power paths meeting at the same canonical cyclic word).
  3. Two-word free-group congruence (`--lhs U --rhs V [--emit-factors OUT.json]`, no `--target`/`--target-b`):
       Accepts ONLY `MODE: BIDIR_EQ` (two linear fifth-power paths meeting at the same freely reduced word,
       reconstructing and independently multiplying out all conjugated fifth-power factors in F_2).
"""
import argparse
import errno
import json
import os
import pathlib
import re
import stat
import sys
import tempfile

ORDER = {c: i for i, c in enumerate("abAB")}
VALID_CHARS = set("abAB")

RE_MODE = re.compile(r"^MODE:\s*(COLLAPSE|MIRROR|BIDIR_CONJ|BIDIR_EQ|C5BFS)\s*$")
RE_MIRROR_AUT = re.compile(r"^MIRROR_AUT:\s*([abAB]{4})\s*$")
RE_SECTION = re.compile(r"^\[(PATH 1|PATH 2|PATH A|PATH B|PATH LHS|PATH RHS)\]\s*$")
RE_START = re.compile(r"^Start \(len (\d+)\): ([abAB]*)\s*$")
RE_CYC_TURN = re.compile(r"^\s*Turn (\d+): rot=(\d+), mult by \(([abAB]+)\)\^-5 -> len (\d+)(?:\s+\(.*\))?\s*$")
RE_LIN_TURN = re.compile(r"^\s*LinearTurn (\d+): pos=(\d+), insert \(([abAB]+)\)\^-5 -> len (\d+)(?:\s+\(.*\))?\s*$")
RE_C5_START = re.compile(r"^C5Start \(len (\d+)\): ([1-4]*)\s*$")
RE_C5_P_TURN = re.compile(r"^\s*C5Turn (\d+): P rot=(\d+) mult=\(([abAB]+)\)\^5 -> len (\d+) canon=([1-4]*)\s*$")
RE_C5_A_TURN = re.compile(r"^\s*C5Turn (\d+): A g=([01]) pre=([1-4]) b=([1-4]) bal=([01]) -> len (\d+) canon=([1-4]*)\s*$")
C5_RECIP = (0, 1, 3, 2, 4)

# Exact 7 nontrivial signed generator automorphisms of F(a, b) as 4-char images of "abAB"
VALID_WB2_AUTS = {"aBAb", "AbaB", "ABab", "baBA", "BAba", "bABa", "BabA"}


def reject(msg: str) -> None:
    sys.stderr.write(f"REJECTED: {msg}\n")
    sys.exit(1)


def check_word_chars(w: str, label: str) -> None:
    if any(ch not in VALID_CHARS for ch in w):
        reject(f"{label} contains characters outside abAB: {w!r}")


def normalize_cli_word(w: str, label: str) -> str:
    chars = set(w)
    if chars <= VALID_CHARS:
        return w
    if chars <= set("xyXY"):
        return w.translate(str.maketrans("xyXY", "abAB"))
    reject(f"{label} must use a single alphabet ('abAB' or 'xyXY'): {w!r}")


def normalize_cli_pair(w1: str, l1: str, w2: str, l2: str) -> tuple:
    chars = set(w1 + w2)
    if chars <= VALID_CHARS:
        return w1, w2
    if chars <= set("xyXY"):
        tr = str.maketrans("xyXY", "abAB")
        return w1.translate(tr), w2.translate(tr)
    reject(f"{l1} and {l2} must share a single alphabet ('abAB' or 'xyXY'): {w1!r}, {w2!r}")


def inv_word(w: str) -> str:
    return w[::-1].swapcase()


def is_valid_wb2_aut(map4: str) -> bool:
    """Independently check bijection on {a,b,A,B}, nontriviality, and phi(x^-1) == phi(x)^-1 on every letter."""
    if not isinstance(map4, str) or len(map4) != 4 or map4 == "abAB":
        return False
    if set(map4) != VALID_CHARS:
        return False
    return map4[2] == map4[0].swapcase() and map4[3] == map4[1].swapcase()


def apply_wb2_aut(map4: str, w: str) -> str:
    if map4 not in VALID_WB2_AUTS or not is_valid_wb2_aut(map4):
        reject(f"invalid W(B_2) signed generator automorphism {map4!r} (fails inversion preservation)")
    return w.translate(str.maketrans("abAB", map4))


def free_red(w: str) -> str:
    st = []
    for c in w:
        if st and st[-1] != c and st[-1] == c.swapcase():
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


def c5_lin_push(o: list, g: int, e: int) -> None:
    e %= 5
    if e == 0:
        return
    if o and o[-1][0] == g:
        ne = (o[-1][1] + e) % 5
        if ne == 0:
            o.pop()
        else:
            o[-1] = (g, ne)
    else:
        o.append((g, e))


def c5_cyc(o: list) -> list:
    o = list(o)
    while len(o) >= 2 and o[0][0] == o[-1][0]:
        ne = (o[0][1] + o[-1][1]) % 5
        o.pop()
        if ne == 0:
            o.pop(0)
        else:
            o[0] = (o[0][0], ne)
    return o


def c5_parse_word(s: str) -> list:
    if not s:
        reject("empty --c5-target word")
    chars = set(s)
    o = []
    if chars <= set("1234"):
        for j, ch in enumerate(s):
            c5_lin_push(o, j & 1, int(ch))
    elif chars <= set("abAB"):
        for ch in s:
            c5_lin_push(o, 0 if ch in "aA" else 1, 1 if ch.islower() else 4)
    elif chars <= set("xyXY"):
        for ch in s:
            c5_lin_push(o, 0 if ch in "xX" else 1, 1 if ch.islower() else 4)
    else:
        reject(f"--c5-target must use a single alphabet (abAB, xyXY, or 1234): {s!r}")
    return c5_cyc(o)


def c5_canon(w: list) -> str:
    n = len(w)
    if n == 0:
        return ""
    if n & 1:
        reject(f"internal odd syllable count {n} in C5BFS replay")
    inv_w = [(g, (5 - e) % 5) for g, e in reversed(w)]
    best = None
    for v in (w, inv_w):
        for i in range(n):
            a0 = C5_RECIP[v[i][1]]
            a1 = C5_RECIP[v[(i + 1) % n][1]]
            cand = "".join(str((v[(i + j) % n][1] * (a1 if (j & 1) else a0)) % 5) for j in range(n))
            if best is None or cand < best:
                best = cand
    return best


def replay_c5bfs_chain(c5_start, c5_turns):
    if c5_start is None:
        reject("missing C5Start line in C5BFS mode")
    decl_len, start_dig = c5_start
    if len(start_dig) != decl_len:
        reject(f"C5Start length mismatch: declared {decl_len}, actual {len(start_dig)}")
    cur = start_dig
    peak = len(cur)
    for idx, item in enumerate(c5_turns, 1):
        kind = item[0]
        turn_no = item[1]
        if turn_no != idx:
            reject(f"non-sequential C5Turn index: expected {idx}, got {turn_no}")
        w = [(j & 1, int(ch)) for j, ch in enumerate(cur)]
        n = len(w)
        if kind == "P":
            _, _, r, root_f2, next_len, next_dig = item
            check_word_chars(root_f2, f"C5Turn {idx} root")
            if n == 0:
                reject(f"C5Turn {idx}: P move on already-empty word")
            if not (0 <= r < n):
                reject(f"C5Turn {idx}: rot={r} out of bounds for syllable length {n}")
            rot = w[r:] + w[:r]
            root_syls = []
            for ch in root_f2:
                c5_lin_push(root_syls, 0 if ch in "aA" else 1, 1 if ch.islower() else 4)
            if not root_syls:
                reject(f"C5Turn {idx}: fifth-power root reduces to empty in C_5*C_5")
            s = []
            for _ in range(5):
                for g, e in root_syls:
                    c5_lin_push(s, g, e)
            for g, e in rot:
                c5_lin_push(s, g, e)
            got = c5_canon(c5_cyc(s))
        else:
            _, _, g_move, pre, b, bal, next_len, next_dig = item
            s = []
            for g, e in w:
                if g != g_move:
                    c5_lin_push(s, g, e)
                else:
                    ep = (pre * e) % 5
                    if not bal or ep <= 2:
                        for _ in range(ep):
                            c5_lin_push(s, g_move, 1)
                            c5_lin_push(s, 1 - g_move, b)
                    else:
                        for _ in range(5 - ep):
                            c5_lin_push(s, 1 - g_move, 5 - b)
                            c5_lin_push(s, g_move, 4)
            got = c5_canon(c5_cyc(s))
        if len(next_dig) != next_len or got != next_dig:
            reject(f"C5Turn {idx}: replay canon {got!r} (len {len(got)}) != declared {next_dig!r} (len {next_len})")
        cur = got
        if len(cur) > peak:
            peak = len(cur)
    return start_dig, cur, len(c5_turns), peak


def check_root_bound(s: str, turn_idx: int, max_root_len: int) -> None:
    check_word_chars(s, f"turn {turn_idx} root")
    cr = cyc_red(s)
    if not cr:
        reject(f"turn {turn_idx}: fifth-power root {s!r} reduces to empty word")
    if max_root_len > 0 and len(cr) > max_root_len:
        reject(
            f"turn {turn_idx}: cyclically reduced root length {len(cr)} ({cr!r}) "
            f"exceeds --max-root-len {max_root_len}"
        )


def replay_cyclic_chain(start_line_info, turns, max_root_len: int = 0):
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
        check_root_bound(s, idx, max_root_len)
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


def replay_linear_chain(start_line_info, turns, max_root_len: int = 0):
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
        check_root_bound(s, idx, max_root_len)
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


def _new_section_dict() -> dict:
    return {"start": None, "cyc_turns": [], "lin_turns": [], "c5_start": None, "c5_turns": []}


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
            sections[cur_sec] = _new_section_dict()
            continue
        m_st = RE_START.match(line)
        if m_st:
            entry = sections.setdefault(cur_sec, _new_section_dict())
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
        m_c5s = RE_C5_START.match(line)
        if m_c5s:
            entry = sections.setdefault(cur_sec, _new_section_dict())
            if entry["c5_start"] is not None:
                reject("multiple C5Start lines in certificate stream")
            entry["c5_start"] = (int(m_c5s.group(1)), m_c5s.group(2))
            continue
        m_c5p = RE_C5_P_TURN.match(line)
        if m_c5p:
            if cur_sec not in sections or sections[cur_sec]["c5_start"] is None:
                reject("C5Turn line appeared before C5Start line")
            sections[cur_sec]["c5_turns"].append(
                ("P", int(m_c5p.group(1)), int(m_c5p.group(2)), m_c5p.group(3), int(m_c5p.group(4)), m_c5p.group(5))
            )
            continue
        m_c5a = RE_C5_A_TURN.match(line)
        if m_c5a:
            if cur_sec not in sections or sections[cur_sec]["c5_start"] is None:
                reject("C5Turn line appeared before C5Start line")
            sections[cur_sec]["c5_turns"].append(
                ("A", int(m_c5a.group(1)), int(m_c5a.group(2)), int(m_c5a.group(3)), int(m_c5a.group(4)),
                 int(m_c5a.group(5)), int(m_c5a.group(6)), m_c5a.group(7))
            )
            continue
        if re.search(r"\b(MODE:|Start \(len|C5Start \(len|Turn \d+:|LinearTurn \d+:|C5Turn \d+:|MIRROR_AUT:)", line):
            reject(f"malformed certificate line: {line!r}")
    return mode, mirror_aut, aut_seen, sections


class _UniqueOptionAction(argparse.Action):
    """Reject duplicate CLI flags so wrappers cannot accidentally relax or overwrite statement/bound args."""

    def __call__(self, parser, namespace, values, option_string=None):
        seen = getattr(namespace, "_seen_opts", None)
        if seen is None:
            seen = set()
            setattr(namespace, "_seen_opts", seen)
        if self.dest in seen:
            reject(f"duplicate CLI option {option_string or self.dest} is not allowed")
        seen.add(self.dest)
        setattr(namespace, self.dest, values)


def main():
    ap = argparse.ArgumentParser(description="Independent free-group certificate verifier")
    ap.add_argument("--target", action=_UniqueOptionAction,
                    help="Expected target word W (alone for COLLAPSE/MIRROR, or with --target-b for BIDIR_CONJ)")
    ap.add_argument("--target-b", action=_UniqueOptionAction,
                    help="Expected second word W_B (requires --target, allows ONLY BIDIR_CONJ)")
    ap.add_argument("--lhs", action=_UniqueOptionAction,
                    help="Expected LHS word U (requires --rhs, allows ONLY BIDIR_EQ)")
    ap.add_argument("--rhs", action=_UniqueOptionAction,
                    help="Expected RHS word V (requires --lhs, allows ONLY BIDIR_EQ)")
    ap.add_argument("--c5-target", action=_UniqueOptionAction,
                    help="Expected target word W in abAB/xyXY/1234 (allows ONLY MODE: C5BFS)")
    ap.add_argument("--max-root-len", action=_UniqueOptionAction, type=int, default=0,
                    help="Enforce cyclic root length <= P on every turn (0 = unrestricted)")
    ap.add_argument("--emit-factors", action=_UniqueOptionAction,
                    help="Write verified conjugated fifth-power roots to JSON (BIDIR_EQ only)")
    ap.add_argument("cert_file", nargs="?", help="Certificate file (default: stdin)")
    args = ap.parse_args()

    if args.max_root_len < 0:
        reject("--max-root-len must be >= 0")

    # Bind allowed certificate mode(s) strictly from the CLI statement flags BEFORE reading the stream!
    has_t = args.target is not None
    has_tb = args.target_b is not None
    has_l = args.lhs is not None
    has_r = args.rhs is not None
    has_c5 = args.c5_target is not None

    if has_t and not has_tb and not has_l and not has_r and not has_c5:
        allowed_modes = {"COLLAPSE", "MIRROR"}
        if args.emit_factors:
            reject("--emit-factors is only supported with --lhs/--rhs (BIDIR_EQ)")
    elif has_t and has_tb and not has_l and not has_r and not has_c5:
        allowed_modes = {"BIDIR_CONJ"}
        if args.emit_factors:
            reject("--emit-factors is only supported with --lhs/--rhs (BIDIR_EQ)")
    elif has_l and has_r and not has_t and not has_tb and not has_c5:
        allowed_modes = {"BIDIR_EQ"}
    elif has_c5 and not has_t and not has_tb and not has_l and not has_r:
        allowed_modes = {"C5BFS"}
        if args.emit_factors or args.max_root_len > 0:
            reject("--emit-factors and --max-root-len are not supported with --c5-target")
    else:
        reject(
            "ambiguous or incomplete CLI statement flags: specify exactly one of "
            "(--target W), (--target W_A --target-b W_B), (--lhs U --rhs V), or (--c5-target W)"
        )

    if args.emit_factors:
        ef_p = pathlib.Path(args.emit_factors)
        ef_parent = ef_p.parent if str(ef_p.parent) != "" else pathlib.Path(".")
        if not ef_parent.is_dir():
            reject(f"--emit-factors parent directory does not exist: {ef_parent}")
        try:
            st_ef = os.lstat(args.emit_factors)
            ef_exists = True
        except OSError as exc:
            if exc.errno != errno.ENOENT:
                reject(f"cannot inspect --emit-factors path {args.emit_factors}: {exc}")
            st_ef = None
            ef_exists = False
        if ef_exists and not stat.S_ISREG(st_ef.st_mode):
            reject(f"--emit-factors destination must be a regular file (not directory/symlink/special): {args.emit_factors}")
        if args.cert_file:
            if os.path.realpath(args.emit_factors) == os.path.realpath(args.cert_file) or (
                os.path.abspath(args.emit_factors) == os.path.abspath(args.cert_file)
            ):
                reject("--emit-factors destination must not alias the input certificate file")
            try:
                st_cf_s = os.stat(args.cert_file)
                st_cf_l = os.lstat(args.cert_file)
            except OSError as exc:
                reject(f"cannot open certificate file {args.cert_file}: {exc}")
            if ef_exists and (
                (st_ef.st_dev == st_cf_s.st_dev and st_ef.st_ino == st_cf_s.st_ino)
                or (st_ef.st_dev == st_cf_l.st_dev and st_ef.st_ino == st_cf_l.st_ino)
            ):
                reject("--emit-factors destination refers to the same inode as the input certificate file")
        elif ef_exists:
            try:
                st_in = os.fstat(sys.stdin.fileno())
                if st_ef.st_dev == st_in.st_dev and st_ef.st_ino == st_in.st_ino:
                    reject("--emit-factors destination refers to the same inode as stdin certificate")
            except OSError:
                pass

    stream = open(args.cert_file, "r", encoding="utf-8") if args.cert_file else sys.stdin
    mode, mirror_aut, aut_seen, sections = parse_stream(stream)
    if args.cert_file:
        stream.close()

    if mode not in allowed_modes:
        reject(f"certificate MODE {mode!r} is incompatible with requested CLI statement (allowed: {sorted(allowed_modes)})")

    if aut_seen and mode != "MIRROR":
        reject(f"MIRROR_AUT header is not permitted in {mode} mode")

    if mode != "C5BFS":
        for sname, sec_d in sections.items():
            if sec_d["c5_start"] is not None or sec_d["c5_turns"]:
                reject(f"C5Start/C5Turn records are not permitted in {mode} mode (section [{sname}])")

    rl_tag = f" max_root_len={args.max_root_len}" if args.max_root_len > 0 else ""

    if mode == "COLLAPSE":
        target_w = normalize_cli_word(args.target, "--target")
        if set(sections.keys()) != {"DEFAULT"}:
            reject(f"unexpected sections in COLLAPSE mode: {sorted(sections.keys())}")
        sec = sections["DEFAULT"]
        if sec["lin_turns"]:
            reject("LinearTurn not allowed in COLLAPSE mode")
        start_w, end_w, n_turns, peak = replay_cyclic_chain(sec["start"], sec["cyc_turns"], args.max_root_len)
        if start_w != canon_cyc(target_w):
            reject(f"Start word {start_w!r} != canonical target {canon_cyc(target_w)!r}")
        if end_w != "":
            reject(f"replay ended at non-empty word of length {len(end_w)}")
        print(f"ACCEPTED [COLLAPSE{rl_tag}]: target (len {len(start_w)}) is 1 in F_2/F_2^5 "
              f"via {n_turns} fifth-power steps (cyclic peak {peak})")
        return

    if mode == "MIRROR":
        target_w = normalize_cli_word(args.target, "--target")
        exp_canon = canon_cyc(target_w)
        mapped_target = apply_wb2_aut(mirror_aut, target_w)
        if canon_cyc(mapped_target) != canon_cyc(inv_word(target_w)):
            reject(f"target word does not satisfy aut({mirror_aut})(target) ~_cyc target^-1; mirror test invalid")
        if set(sections.keys()) != {"PATH 1", "PATH 2"}:
            reject("MIRROR mode requires exactly [PATH 1] and [PATH 2]")
        for sname in ("PATH 1", "PATH 2"):
            if sections[sname]["lin_turns"]:
                reject(f"LinearTurn not allowed in MIRROR [{sname}]")
        s1, end1, t1, pk1 = replay_cyclic_chain(sections["PATH 1"]["start"], sections["PATH 1"]["cyc_turns"], args.max_root_len)
        s2, end2, t2, pk2 = replay_cyclic_chain(sections["PATH 2"]["start"], sections["PATH 2"]["cyc_turns"], args.max_root_len)
        if s1 != exp_canon or s2 != exp_canon:
            reject("PATH 1 or PATH 2 Start word does not match canonical --target")
        if canon_cyc(apply_wb2_aut(mirror_aut, end1)) != end2:
            reject(f"mirror endpoint mismatch under {mirror_aut}: "
                   f"canon(aut(end1))={canon_cyc(apply_wb2_aut(mirror_aut, end1))!r} != end2={end2!r}")
        print(f"ACCEPTED [MIRROR aut={mirror_aut}{rl_tag}]: target ~ target^-1 in B(2,5) => target = 1 "
              f"(steps {t1}+{t2}, cyclic peak {max(pk1, pk2)}, meet len {len(end1)})")
        return

    if mode == "BIDIR_CONJ":
        target_w, target_b_w = normalize_cli_pair(args.target, "--target", args.target_b, "--target-b")
        if set(sections.keys()) != {"PATH A", "PATH B"}:
            reject("BIDIR_CONJ mode requires exactly [PATH A] and [PATH B]")
        for sname in ("PATH A", "PATH B"):
            if sections[sname]["lin_turns"]:
                reject(f"LinearTurn not allowed in BIDIR_CONJ [{sname}]")
        sa, enda, ta, pka = replay_cyclic_chain(sections["PATH A"]["start"], sections["PATH A"]["cyc_turns"], args.max_root_len)
        sb, endb, tb, pkb = replay_cyclic_chain(sections["PATH B"]["start"], sections["PATH B"]["cyc_turns"], args.max_root_len)
        if sa != canon_cyc(target_w):
            reject("PATH A Start does not match --target")
        if sb != canon_cyc(target_b_w):
            reject("PATH B Start does not match --target-b")
        if enda != endb:
            reject(f"PATH A and PATH B endpoints do not match ({len(enda)} vs {len(endb)} letters)")
        print(f"ACCEPTED [BIDIR_CONJ{rl_tag}]: target_A and target_B are conjugate modulo fifth powers "
              f"(steps {ta}+{tb}, cyclic peak {max(pka, pkb)}, meet len {len(enda)})")
        return

    if mode == "BIDIR_EQ":
        lhs_w, rhs_w = normalize_cli_pair(args.lhs, "--lhs", args.rhs, "--rhs")
        if set(sections.keys()) != {"PATH LHS", "PATH RHS"}:
            reject("BIDIR_EQ mode requires exactly [PATH LHS] and [PATH RHS]")
        for sname in ("PATH LHS", "PATH RHS"):
            if sections[sname]["cyc_turns"]:
                reject(f"Cyclic Turn not allowed in BIDIR_EQ [{sname}]")
        sl, mid_l, fac_l, pkl = replay_linear_chain(sections["PATH LHS"]["start"], sections["PATH LHS"]["lin_turns"], args.max_root_len)
        sr, mid_r, fac_r, pkr = replay_linear_chain(sections["PATH RHS"]["start"], sections["PATH RHS"]["lin_turns"], args.max_root_len)
        if sl != free_red(lhs_w):
            reject("PATH LHS Start does not match freely reduced --lhs")
        if sr != free_red(rhs_w):
            reject("PATH RHS Start does not match freely reduced --rhs")
        if mid_l != mid_r:
            reject("PATH LHS and PATH RHS endpoints do not coincide")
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
        expected_diff = free_red(lhs_w + inv_word(rhs_w))
        if acc != expected_diff:
            reject("internal free-group product reconstruction failed to match lhs * rhs^-1")
        if args.emit_factors:
            ef_p = pathlib.Path(args.emit_factors)
            ef_dir = ef_p.parent if str(ef_p.parent) != "" else pathlib.Path(".")
            fd, tmp_ef = tempfile.mkstemp(prefix=f".{ef_p.name}.tmp.", dir=str(ef_dir))
            try:
                os.fchmod(fd, 0o644)
                payload_bytes = (
                    json.dumps(
                        {"lhs": lhs_w, "rhs": rhs_w, "num_fifth_powers": len(roots), "roots": roots},
                        indent=2,
                    )
                    + "\n"
                ).encode("utf-8")
                with os.fdopen(fd, "wb") as out_f:
                    out_f.write(payload_bytes)
                    out_f.flush()
                os.replace(tmp_ef, args.emit_factors)
            except Exception as exc:
                try:
                    os.unlink(tmp_ef)
                except OSError:
                    pass
                reject(f"failed writing --emit-factors file {args.emit_factors}: {exc}")
        print(f"ACCEPTED [BIDIR_EQ{rl_tag}]: lhs * rhs^-1 is an exact product of {len(roots)} fifth powers in F_2 "
              f"(steps {len(fac_l)}+{len(fac_r)}, linear peak {max(pkl, pkr)}, meet len {len(mid_l)})")
        return

    if mode == "C5BFS":
        if set(sections.keys()) != {"DEFAULT"}:
            reject(f"unexpected sections in C5BFS mode: {sorted(sections.keys())}")
        sec = sections["DEFAULT"]
        if sec.get("start") is not None or sec.get("cyc_turns") or sec.get("lin_turns"):
            reject("standard F_2 Start/Turn lines are not allowed in MODE: C5BFS")
        exp_c5 = c5_canon(c5_parse_word(args.c5_target))
        s_dig, end_dig, n_steps, pk_syl = replay_c5bfs_chain(sec.get("c5_start"), sec.get("c5_turns", []))
        if s_dig != exp_c5:
            reject(f"C5Start {s_dig!r} != canonical --c5-target {exp_c5!r}")
        if end_dig != "":
            reject(f"C5BFS replay ended at non-empty state {end_dig!r} (len {len(end_dig)})")
        print(f"ACCEPTED [C5BFS_UNCOND]: target (start {len(s_dig)} syllables) is 1 in B(2,5) "
              f"via {n_steps} unconditional (P+A) C_5*C_5 steps (syllable peak {pk_syl})")
        return


if __name__ == "__main__":
    main()
