#!/usr/bin/env python3
"""Target-Net Generator, Aut(B(2,5)) Pre-Compressor & Forced Todd-Coxeter Finiteness Certifier.

Deposited by gemini-a631, task #810.

Does three concrete mathematical jobs before burning droplet CPU:
  1. Aut(B(2,5)) Pre-Clustering & Syllable Compression:
     Runs a bounded BFS under all 64 (positive + balanced) rescaled Aut(B(2,5)) shears on candidate
     words, merging duplicate orbits (e.g. collapsing multiple open80 targets into J_2 or J_1) and
     picking the minimum-(syllable, letter) representative per orbit.
  2. Forced Todd-Coxeter Finiteness Certifier on Small Engel-Adjacent Rungs:
     - Rung 1: S_1 = <p, p^a> where p = [b, a] (|S_1| = 15,625 = 5^6 in R(2,5)).
     - Rung 2: V   = <q, q^a> where q = [[b, a], a] (|V| = 125 = 5^3, Heisenberg in R(2,5)).
     By Single.adjacent + Engel.step, finiteness of EITHER rung in B(2,5) is equivalent to finiteness
     of B(2,5). Generates short R(2,5)-trivial words on (p, p^a) and (q, q^a), certifies via sound
     forced Todd-Coxeter coset enumeration over the first generator that w = 1 => finite index =>
     Finite B(2,5), and ranks the certified finiteness-forcing targets by {a, b}-length and syllables.
  3. Writes a prioritized JSON fleet manifest (`targets_manifest.json`) ready for `fleet/fleet.py`
     across `big` and `mega` (including split `bidir-eq` equations E_+ = L_21*R_21, U_34 = V_29,
     Shlepkin S_1, Q_14(G_5)-invisible [[E_+,b],E_+], and bidirectional J_2 <-> Y_1^5).
"""
import argparse
from collections import deque
import json
import os
import pathlib
import sys
import time

from gems import BASIS_ROOTS_33, BF37AffineG4, Central33Collector, detect_mirror_aut, normalize_ab_word

HERE = pathlib.Path(__file__).resolve().parent
HWW_JSON_CANDIDATES = [
    HERE.parent.parent / "burnside-pentagon" / "hww.json",
]

RECIP = (0, 1, 3, 2, 4)

# Canonical benchmark words from research/burnside-guide/CRITERIA.md
J1_WORD = "aabAABaBBabAbbABababABABaBabAbABabbabABBAB"
J2_WORD = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB"
E_PLUS = "aabAABaabABAbaBabABAbaaBAAbaaBAbABabaBAbAB"
E_MINUS = "aabaBAbABabaBAbAABAAbAABAbaBabABAbaBaabaaB"
U_POS34 = "bbbaabbbababbbaabbbababbaaabbababb"
V_POS29 = "ababbaaabbababbbaabbbababbbaa"
S1_LHS = "abbabaababbaabababbaababbabaab"
S1_RHS = "bababaabbaabbababaabbaabbababa"
S1_D44 = "abaaBaabaBAAbaBaabaaBabaaBAbABAbaaBAbABAbaaB"
W54_WORD = "abaaBabaBaabaaBaabaBabaaBabABAAbABAbAABAAbAABAbABAAbAB"
ADJ76_U46 = "BAbABabABaabABAbaBabABabABAbaBAbaaBAbABabaBAba"
ADJ76_W12 = "BAbABabaBAba"
Y1_ROOT = "AABAAbaaBaabb"
Y2_ROOT = "AABAAbbaaBaab"


def inv_w(w: str) -> str:
    return w[::-1].swapcase()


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


def comm_w(x: str, y: str) -> str:
    return free_red(inv_w(x) + inv_w(y) + x + y)


def conj_w(x: str, g: str) -> str:
    return free_red(inv_w(g) + x + g)


# ============================================================================
# 1. Exact 34-Generator HWW Collector in Pure Python (for fast R(2,5) checks)
# ============================================================================
class HWWCollector:
    def __init__(self):
        rel = [[[] for _ in range(35)] for _ in range(35)]
        loaded = False
        for p in HWW_JSON_CANDIDATES:
            if p.is_file():
                data = json.loads(p.read_text(encoding="utf-8"))
                for (j, i), tail in data:
                    rel[j][i] = list(tail)
                loaded = True
                break
        if not loaded:
            # Parse directly from ../engine/hww34.hpp so burnside-compute stays 100% self-contained
            hpp = (HERE.parent / "engine" / "hww34.hpp").read_text(encoding="utf-8")
            in_raw = False
            cnt = 0
            for line in hpp.splitlines():
                if 'return R"(' in line:
                    in_raw = True
                    continue
                if in_raw and line.strip().startswith(')";'):
                    break
                if in_raw and ":" in line:
                    lhs, rhs = line.split(":", 1)
                    j, i = (int(x) for x in lhs.split())
                    rel[j][i] = [int(x) for x in rhs.split()]
                    cnt += 1
            if cnt != 151:
                raise RuntimeError(f"Expected 151 HWW rows, parsed {cnt}")
        self.rel = rel
        self._cache_gen = {}

    def _append(self, v: list, i: int) -> None:
        v[i] = (v[i] + 1) % 5
        if i >= 6:
            if i <= 10:
                for j in range(i + 1, 19):
                    vj = v[j]
                    if vj:
                        for k in self.rel[j][i]:
                            v[k] = (v[k] + vj) % 5
            return
        b = i + 1
        while b <= 34 and (v[b] == 0 or not self.rel[b][i]):
            b += 1
        if b > 34:
            return
        t = v[b:]
        for idx in range(b, 35):
            v[idx] = 0
        for off, cnt in enumerate(t):
            j = b + off
            for _ in range(cnt):
                self._append(v, j)
                for k in self.rel[j][i]:
                    self._append(v, k)

    def eval_word(self, w: str) -> tuple:
        w = normalize_ab_word(w)
        v = [0] * 35
        for ch in w:
            if ch == "a":
                self._append(v, 1)
            elif ch == "b":
                self._append(v, 2)
            elif ch == "A":
                for _ in range(4):
                    self._append(v, 1)
            elif ch == "B":
                for _ in range(4):
                    self._append(v, 2)
        return tuple(v[1:])

    def is_trivial(self, w: str) -> bool:
        return all(x == 0 for x in self.eval_word(w))

    def mul_vec(self, u: tuple, w: tuple) -> tuple:
        v = [0] + list(u)
        for k, cnt in enumerate(w, 1):
            for _ in range(cnt):
                self._append(v, k)
        return tuple(v[1:])

    def inv_vec(self, u: tuple) -> tuple:
        # Every element x in R(2,5) has x^5 = 1, so x^-1 = x^4 = x^2 * x^2!
        u2 = self.mul_vec(u, u)
        return self.mul_vec(u2, u2)

    def comm_vec(self, x: tuple, y: tuple) -> tuple:
        return self.mul_vec(self.mul_vec(self.inv_vec(x), self.inv_vec(y)), self.mul_vec(x, y))


# ============================================================================
# 2. C_5 * C_5 Syllable Canonicalization & 64-Move Aut(B(2,5)) Pre-Compressor
# ============================================================================
def lin_push(o: list, g: int, e: int) -> None:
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


def cyc_syl(o: list) -> list:
    o = list(o)
    while len(o) >= 2 and o[0][0] == o[-1][0]:
        ne = (o[0][1] + o[-1][1]) % 5
        o.pop()
        if ne == 0:
            o.pop(0)
        else:
            o[0] = (o[0][0], ne)
    return o


def to_syl(w: str) -> list:
    w = normalize_ab_word(w)
    o = []
    for ch in w:
        lin_push(o, 0 if ch in "aA" else 1, 1 if ch.islower() else 4)
    return cyc_syl(o)


def inv_syl(w: list) -> list:
    return [(g, (5 - e) % 5) for g, e in reversed(w)]


def canon_c5(w: list) -> str:
    """Canonical scaled C_5*C_5 digit key over all rotations of w and w^-1.

    Each candidate start i scales even/odd syllables by a fixed pair (s_even, s_odd), so we build one
    doubled byte string per distinct scale pair and compare O(n) C-level byte slices instead of
    re-joining Python strings digit by digit (~50x faster than the naive O(n^2) Python loop).
    """
    n = len(w)
    if n == 0:
        return ""
    best = None
    for v in (w, inv_syl(w)):
        exps = [e for _g, e in v]
        cache = {}
        for i in range(n):
            a0 = RECIP[exps[i]]
            a1 = RECIP[exps[(i + 1) % n]]
            pair = (a0, a1) if (i & 1) == 0 else (a1, a0)
            dbl = cache.get(pair)
            if dbl is None:
                s_even, s_odd = pair
                row = bytes(48 + (e * (s_odd if (k & 1) else s_even)) % 5 for k, e in enumerate(exps))
                dbl = row + row
                cache[pair] = dbl
            t = dbl[i:i + n]
            if best is None or t < best:
                best = t
    return best.decode("ascii")


def digits_to_f2(s: str, s0: int = 1, s1: int = 1) -> str:
    out = []
    for j, ch in enumerate(s):
        g = j & 1
        e = (int(ch) * (s1 if g else s0)) % 5
        if e <= 2:
            out.append(("a" if g == 0 else "b") * e)
        else:
            out.append(("A" if g == 0 else "B") * (5 - e))
    return "".join(out)


def digits_to_best_f2(s: str) -> str:
    """Choose the shortest F_2 representative across the 4 diagonal parity scales (s0, s1) in {1, 2}^2
    (keeping the canonical C_5*C_5 digit key `s` separate).
    """
    if not s:
        return ""
    best = None
    for s0 in (1, 2):
        for s1 in (1, 2):
            cand = digits_to_f2(s, s0, s1)
            if best is None or (len(cand), cand) < (len(best), best):
                best = cand
    return best


def aut_compress_orbit(w_str: str, max_nodes: int = 160, slack: int = 4):
    w_str = normalize_ab_word(w_str)
    c0 = canon_c5(to_syl(w_str))
    if not c0:
        return "", "", {""}
    vis = {c0}
    q = deque([c0])
    cap = len(c0) + slack
    best_dig = c0
    init_f2 = digits_to_best_f2(c0)
    best_f2 = cyc_red(w_str) if len(cyc_red(w_str)) < len(init_f2) else init_f2

    def consider(cand_dig: str) -> None:
        nonlocal best_dig, best_f2
        cf2 = digits_to_best_f2(cand_dig)
        if (len(cand_dig), len(cf2), cand_dig) < (len(best_dig), len(best_f2), best_dig):
            best_dig, best_f2 = cand_dig, cf2

    while q and len(vis) < max_nodes:
        u = q.popleft()
        consider(u)
        w = [(j & 1, int(ch)) for j, ch in enumerate(u)]
        for g_move in (0, 1):
            for pre in (1, 2, 3, 4):
                for b in (1, 2, 3, 4):
                    for bal in (False, True):
                        s = []
                        for g, e in w:
                            if g != g_move:
                                lin_push(s, g, e)
                            else:
                                ep = (pre * e) % 5
                                if not bal or ep <= 2:
                                    for _ in range(ep):
                                        lin_push(s, g_move, 1)
                                        lin_push(s, 1 - g_move, b)
                                else:
                                    for _ in range(5 - ep):
                                        lin_push(s, 1 - g_move, 5 - b)
                                        lin_push(s, g_move, 4)
                        c = cyc_syl(s)
                        if len(c) <= cap:
                            cc = canon_c5(c)
                            if cc not in vis:
                                if len(vis) >= max_nodes:
                                    return best_dig, best_f2, vis
                                vis.add(cc)
                                consider(cc)
                                q.append(cc)
    return best_dig, best_f2, vis


# ============================================================================
# 3. Sound Forced Todd-Coxeter Coset Enumerator Over <u_0> (Certifies Finite Index!)
# ============================================================================
def forced_todd_coxeter_closes(relators_2gen: list, max_cosets: int = 12000) -> tuple:
    """Sound forced-step coset enumeration of <u, v | u^5, v^5, (u^i v^j)^5, relators...> over <u>.
    Generators encoded as 0=u, 1=v, 2=U=u^-1, 3=V=v^-1.
    Returns (closed: bool, live_cosets: int). Only returns True when a complete, inverse-consistent,
    relator-verified finite coset table is obtained (proving [G : <u>] <= live_cosets => |G| <= 5 * live_cosets).
    """
    if type(max_cosets) is not int or max_cosets < 1:
        raise ValueError("max_cosets must be a positive integer")
    all_rels = []
    # Base exponent-5 laws on <u, v>: u^5, v^5, (u^i v^j)^5 for i in {1,2}, j in {1..4}
    all_rels.append([0] * 5)
    all_rels.append([1] * 5)
    for i in (1, 2):
        for j in (1, 2, 3, 4):
            rt = ([0] * i if i <= 2 else [2] * (5 - i)) + ([1] * j if j <= 2 else [3] * (5 - j))
            all_rels.append(rt * 5)
    for r in relators_2gen:
        rel = list(r)
        if any(type(g) is not int or not 0 <= g < 4 for g in rel):
            raise ValueError("relators must use generator indices 0, 1, 2, 3")
        all_rels.append(rel)

    parent = [0]
    # tab[c][g] = target coset or -1
    tab = [[-1, -1, -1, -1]]
    # Base coset 0 = <u> has u-loop: 0 --u--> 0, 0 --U--> 0
    tab[0][0] = 0
    tab[0][2] = 0
    coinc = deque()

    def rep(x: int) -> int:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def merge(a: int, b: int) -> None:
        ra, rb = rep(a), rep(b)
        if ra != rb:
            if ra > rb:
                ra, rb = rb, ra
            parent[rb] = ra
            coinc.append((ra, rb))

    def set_edge(c: int, g: int, d: int) -> None:
        c, d = rep(c), rep(d)
        if tab[c][g] != -1 and rep(tab[c][g]) != d:
            merge(tab[c][g], d)
        else:
            tab[c][g] = d
        ig = g ^ 2
        if tab[d][ig] != -1 and rep(tab[d][ig]) != c:
            merge(tab[d][ig], c)
        else:
            tab[d][ig] = c

    def drain_coinc() -> None:
        while coinc:
            keep, dead = coinc.popleft()
            keep = rep(keep)
            for g in range(4):
                t = tab[dead][g]
                if t != -1:
                    tab[dead][g] = -1
                    set_edge(keep, g, rep(t))

    def scan_rel(c0: int, rel: list) -> None:
        c0 = rep(c0)
        m = len(rel)
        i, f = 0, c0
        while i < m:
            nf = tab[rep(f)][rel[i]]
            if nf == -1:
                break
            f = rep(nf)
            i += 1
        if i == m:
            if f != c0:
                merge(f, c0)
                drain_coinc()
            return
        j, b = m - 1, c0
        while j > i:
            nb = tab[rep(b)][rel[j] ^ 2]
            if nb == -1:
                break
            b = rep(nb)
            j -= 1
        if j == i:
            set_edge(f, rel[i], b)
            drain_coinc()

    cur_scan = 0
    while cur_scan < len(parent):
        if parent[cur_scan] == cur_scan:
            for rel in all_rels:
                if parent[cur_scan] != cur_scan:
                    break
                scan_rel(cur_scan, rel)
            if parent[cur_scan] == cur_scan:
                for g in range(4):
                    if parent[cur_scan] != cur_scan:
                        break
                    if tab[cur_scan][g] == -1:
                        if len(parent) >= max_cosets:
                            return False, sum(c == p for c, p in enumerate(parent))
                        nid = len(parent)
                        parent.append(nid)
                        tab.append([-1, -1, -1, -1])
                        set_edge(cur_scan, g, nid)
                        drain_coinc()
                        for rel in all_rels:
                            if parent[cur_scan] != cur_scan:
                                break
                            scan_rel(cur_scan, rel)
        cur_scan += 1

    # Late edge definitions can complete relator paths at earlier cosets.
    # On a total table one final sweep suffices. Forced identifications preserve
    # closed paths, and no new names are introduced here.
    for c in range(len(parent)):
        if parent[c] == c:
            for rel in all_rels:
                scan_rel(c, rel)

    # Independent verification of completed table: totality, inverse consistency, and every relator on every live coset!
    live = [c for c in range(len(parent)) if parent[c] == c]
    if 0 not in live or tab[0][0] != 0:
        return False, len(live)
    for c in live:
        for g in range(4):
            d = tab[c][g]
            if d == -1 or parent[d] != d:
                return False, len(live)
            if tab[d][g ^ 2] != c:
                return False, len(live)
        for rel in all_rels:
            x = c
            for g in rel:
                x = tab[x][g]
            if x != c:
                return False, len(live)
    return True, len(live)


def scan_s1_closing_targets(hww: HWWCollector, max_uv_len: int = 8, tc_cap: int = 600) -> list:
    """Certify fast Todd-Coxeter finiteness targets on Engel-adjacent rung V = <q, q^a> (q = [[b,a],a], |V|_R = 125).
    By Single.adjacent + Engel.step, finiteness of V = <q, q^a> in B(2,5) implies Finite B(2,5)!
    """
    q = comm_w(comm_w("b", "a"), "a")   # 10 letters
    qa = conj_w(q, "a")                 # 12 letters
    uv_map = {0: q, 1: qa, 2: inv_w(q), 3: inv_w(qa)}
    found = []

    # 1) Exact 25-coset Heisenberg class-2 pair [[q^a, q], q] = 1 and [[q^a, q], q^a] = 1 (52 letters each!)
    comm_uv = [2, 3, 0, 1]
    inv_comm = [3, 2, 1, 0]
    r_uvu = inv_comm + [2] + comm_uv + [0]
    r_uvv = inv_comm + [3] + comm_uv + [1]
    w_uvu = cyc_red("".join(uv_map[g] for g in r_uvu))
    w_uvv = cyc_red("".join(uv_map[g] for g in r_uvv))
    if hww.is_trivial(w_uvu) and hww.is_trivial(w_uvv):
        ok_pair, n_cos_pair = forced_todd_coxeter_closes([r_uvu, r_uvv], max_cosets=tc_cap)
        if ok_pair:
            found.append({
                "rung": "V=<q,q^a> (Heisenberg pair)",
                "uv_len": 10,
                "ab_len": max(len(w_uvu), len(w_uvv)),
                "syl_len": max(len(canon_c5(to_syl(w_uvu))), len(canon_c5(to_syl(w_uvv)))),
                "tc_cosets": n_cos_pair,
                "words": [w_uvu, w_uvv],
            })

    # 2) Fast single-relator scan on (u=q, v=q^a) up to max_uv_len (<= 8 runs in ~0.05s)
    seen_cyc = set()
    cur = []

    def dfs(depth: int, target_len: int):
        if len(found) >= 16:
            return
        if depth == target_len:
            if cur[0] == (cur[-1] ^ 2):
                return
            eu = (cur.count(0) - cur.count(2)) % 5
            ev = (cur.count(1) - cur.count(3)) % 5
            if eu != 0 or ev != 0:
                return
            ab_word = cyc_red("".join(uv_map[g] for g in cur))
            if not ab_word or len(ab_word) > 96:
                return
            c_key = canon_c5(to_syl(ab_word))
            if c_key in seen_cyc:
                return
            if not hww.is_trivial(ab_word):
                return
            seen_cyc.add(c_key)
            ok, n_cos = forced_todd_coxeter_closes([list(cur)], max_cosets=tc_cap)
            if ok:
                found.append({
                    "rung": "V=<q,q^a> (single relator)",
                    "uv_len": target_len,
                    "ab_len": len(ab_word),
                    "syl_len": len(c_key),
                    "tc_cosets": n_cos,
                    "words": [ab_word],
                })
            return

        choices = (0,) if depth == 0 else ((1, 3) if depth == 1 else (0, 1, 2, 3))
        for g in choices:
            if cur and (cur[-1] ^ 2) == g:
                continue
            cur.append(g)
            dfs(depth + 1, target_len)
            cur.pop()

    for L in range(6, max_uv_len + 1, 2):
        dfs(0, L)
    found.sort(key=lambda d: (d["ab_len"], d["syl_len"], d["tc_cosets"]))
    return found


def scan_s1_subgroup_targets(
    hww: HWWCollector, c33: Central33Collector = None, tc_cap: int = 3500, max_found: int = 12
) -> list:
    """Test the S_1 reversal and six named single-relator candidates in V.

    For S_1 = <g_3, g_4> use the criterion in Reversal.lean. For V = <q, q^a>
    with q = g_4, report candidates passing both the R identity check and
    forced Todd-Coxeter closure within the given coset budget.
    """
    if c33 is None:
        c33 = Central33Collector(hww.rel)
    g3 = comm_w("b", "a")   # BAba (4 letters)
    g4 = comm_w(g3, "a")    # [[b, a], a] (10 letters)
    q = g4
    qa = conj_w(q, "a")     # 12 letters

    def _inv_seq(seq):
        return [g ^ 2 for g in reversed(seq)]

    def _comm_seq(s1, s2):
        return _inv_seq(s1) + _inv_seq(s2) + list(s1) + list(s2)

    def _red_seq(seq):
        red = []
        for g in seq:
            if red and (red[-1] ^ 2) == g:
                red.pop()
            else:
                red.append(g)
        while len(red) >= 2 and (red[0] ^ 2) == red[-1]:
            red.pop(0)
            red.pop()
        return red

    found = []
    seen_keys = set()

    def _record(name, rung, ab_word, uv_len, tc_ok, tc_cos, basis_note):
        ck = canon_c5(to_syl(ab_word))
        if ck in seen_keys:
            return
        seen_keys.add(ck)
        prof = c33.profile(ab_word)
        maut, mdesc = detect_mirror_aut(ab_word)
        found.append({
            "name": name,
            "rung": rung,
            "certification": basis_note,
            "uv_len": uv_len,
            "ab_len": len(ab_word),
            "syl_len": len(ck),
            "tc_closed": tc_ok,
            "tc_cosets": tc_cos,
            "central33_light_lee": prof["light_lee"],
            "central33_heavy_lee": prof["heavy_lee"],
            "scalar_Q6": prof["scalar_Q6"],
            "bf37_g4_identity": BF37AffineG4.is_identity(ab_word),
            "mirror_aut": maut,
            "mirror_desc": mdesc,
            "word": ab_word,
        })

    # 1) S_1 = <g_3, g_4> Reversal.lean criterion (certified finiteness-forcing by Reversal.lean: finite_of_rev)
    uv_s1 = {0: g3, 1: g4, 2: inv_w(g3), 3: inv_w(g4)}
    rev_s1 = _red_seq([0, 1, 0, 0, 1, 1] + _inv_seq([1, 1, 0, 0, 1, 0]))
    rev_w = cyc_red("".join(uv_s1[g] for g in rev_s1))
    if hww.is_trivial(rev_w):
        _record("Reversal_S1_g3_g4", "S_1=<g_3,g_4>", rev_w, len(rev_s1), False, 0, "Reversal.lean finite_of_rev")

    # 2) V = <q, q^a> (|V|_R = 125) forced Todd-Coxeter certified closing targets:
    uv_v = {0: q, 1: qa, 2: inv_w(q), 3: inv_w(qa)}
    # Try each commutator, reversal and alternating candidate separately.
    c_uv = _comm_seq([0], [1])
    v_candidates = [
        ("V_Heisenberg_comm_u", _red_seq(_comm_seq(c_uv, [0]))),
        ("V_Heisenberg_comm_v", _red_seq(_comm_seq(c_uv, [1]))),
        ("V_Reversal_q_qa", _red_seq([0, 1, 0, 0, 1, 1] + _inv_seq([1, 1, 0, 0, 1, 0]))),
        ("V_Reversal_q_qa_inv", _red_seq([0, 3, 0, 0, 3, 3] + _inv_seq([3, 3, 0, 0, 3, 0]))),
        ("V_Alternating_12_a", _red_seq([0, 1, 0, 1, 2, 3, 2, 1, 0, 3, 2, 3])),
        ("V_Alternating_12_b", _red_seq([0, 1, 0, 3, 2, 1, 2, 3, 0, 1, 2, 3])),
    ]
    for name, seq in v_candidates:
        if len(found) >= max_found or not seq:
            continue
        ab_word = cyc_red("".join(uv_v[g] for g in seq))
        if not ab_word or not hww.is_trivial(ab_word):
            continue
        # Use the single relator alone, without adding a swapped copy.
        ok, n_cos = forced_todd_coxeter_closes([seq], max_cosets=tc_cap)
        if ok:
            _record(name, "V=<q,q^a>", ab_word, len(seq), True, n_cos, f"forced_TC({n_cos} cosets)")

    found.sort(key=lambda d: (d["central33_heavy_lee"], d["ab_len"], d["tc_cosets"]))
    return found


def synthesize_zero_cover_target(w: str, hww: HWWCollector, c33: Central33Collector = None) -> dict:
    """Given any finiteness-forcing word `w` trivial in R(2,5), synthesize an EXACTLY EQUIVALENT word
    `w_star` in B(2,5) (i.e. `w_star * w^-1 = prod_j (h_j * r_j^5 * h_j^-1)` in F_2) whose heavy Central33
    coordinates `z[23..32]` ALL VANISH!
    Uses greedy minimum-Lee-weight cancellation over compact heavy roots (codex-8e3d's 6 rank-33 length-6/7
    families + special heavy roots + BASIS_ROOTS_33[23..32]) before finishing any remaining coordinates on
    BASIS_ROOTS_33[23..32], placing each fifth power at its maximum-cancellation insertion offset in F_2.
    Because multiplying by fifth powers preserves triviality in B(2,5), `w_star = 1 <=> w = 1 <=> Finite B(2,5)`,
    yet `w_star` has ZERO heavy Central33 obstruction and passes `--light-only` (G_5, max_root_len=5) preflight!
    """
    if c33 is None:
        c33 = Central33Collector(hww.rel)
    w_norm = free_red(normalize_ab_word(w))
    r0, z0 = c33.collect(w_norm)
    if any(r0):
        raise ValueError("Input word to synthesize_zero_cover_target is NOT trivial in R(2,5)")

    def _lee10(vec10):
        return sum(min(x % 5, (5 - x) % 5) for x in vec10)

    # Compact pool of short heavy roots (lengths 6-7) + dual basis BASIS_ROOTS_33[23..32]
    compact_pool = list(BASIS_ROOTS_33[23:]) + [
        "AABabb", "ABABab", "AABBab", "AAbbab", "ABAbaBB", "AABabAB",
        "AABabab", "AABaBab",
    ]
    # Precompute heavy 10-vectors for signed roots in compact_pool (deduped by nonzero delta)
    pool_deltas = []
    seen_d = set()
    for rt in compact_pool:
        _, zv = c33.collect(rt * 5)
        tail = tuple(zv[23:])
        if not any(tail):
            continue
        if tail not in seen_d:
            seen_d.add(tail)
            pool_deltas.append((rt, tail))
        neg_t = tuple((-x) % 5 for x in tail)
        if neg_t not in seen_d:
            seen_d.add(neg_t)
            pool_deltas.append((inv_w(rt), neg_t))

    def best_insert_fifth(word: str, root: str) -> tuple:
        best = None
        p = len(root)
        rr = root + root
        rots = {rr[i : i + p] for i in range(p)}
        for rot in sorted(rots):
            rot5 = rot * 5
            for pos in range(len(word) + 1):
                cand = free_red(word[:pos] + rot5 + word[pos:])
                key = (len(cand), cand)
                if best is None or key < best[0]:
                    best = (key, cand, free_red(word[:pos] + rot + inv_w(word[:pos])))
        return best[1], best[2]

    # Phase 1: Greedy Lee-weight reduction on z[23..32] using compact pool (only accept steps reducing Lee by >= 2!)
    cur_z = list(z0[23:])
    chosen_roots = []
    while _lee10(cur_z) >= 2:
        cur_l = _lee10(cur_z)
        best_step = None
        for rt, dt in pool_deltas:
            nxt = [(cur_z[i] + dt[i]) % 5 for i in range(10)]
            nl = _lee10(nxt)
            gain = cur_l - nl
            if gain >= 2:
                key = (-gain, len(rt), nl, rt)
                if best_step is None or key < best_step[0]:
                    best_step = (key, rt, nxt)
        if best_step is None:
            break
        _, rt_best, nxt_z = best_step
        chosen_roots.append(rt_best)
        cur_z = nxt_z

    # Phase 2: Finish every remaining nonzero coordinate directly with its exact dual root BASIS_ROOTS_33[23 + q]
    for q in range(10):
        val = cur_z[q] % 5
        if val == 0:
            continue
        need = (-val) % 5
        if need <= 2:
            s_root, reps = BASIS_ROOTS_33[23 + q], need
        else:
            s_root, reps = inv_w(BASIS_ROOTS_33[23 + q]), 5 - need
        for _ in range(reps):
            chosen_roots.append(s_root)
            cur_z[q] = 0

    cur = w_norm
    applied_conj_roots = []
    for s_root in chosen_roots:
        cur, conj_r = best_insert_fifth(cur, s_root)
        applied_conj_roots.insert(0, conj_r)

    # Independent exact verification of F_2 equivalence, R(2,5) triviality, and zero heavy Central33 tail!
    prod_f2 = ""
    for cr in applied_conj_roots:
        prod_f2 = free_red(prod_f2 + cr * 5)
    if prod_f2 != free_red(cur + inv_w(w_norm)):
        raise RuntimeError("Internal error: synthesized w_star failed exact F_2 fifth-power equivalence check!")
    r_fin, z_fin = c33.collect(cur)
    if any(r_fin) or any(z_fin[23:]):
        raise RuntimeError(f"Internal error: synthesized w_star did not cancel heavy Central33 tail: {z_fin[23:]}")

    return {
        "orig_len": len(w_norm),
        "orig_heavy_lee": _lee10(z0[23:]),
        "num_heavy_fifths_added": len(applied_conj_roots),
        "w_star": cur,
        "w_star_len": len(cur),
        "w_star_cyc_len": len(cyc_red(cur)),
        "w_star_heavy_z": "".join(str(x) for x in z_fin[23:]),
        "w_star_light_lee": sum(min(x, (5 - x) % 5) for x in z_fin[:23]),
        "conj_roots_f2": applied_conj_roots,
    }


def build_manifest(hww: HWWCollector, open80_path=None, tc_scan: bool = True) -> dict:
    t0 = time.time()
    c33 = Central33Collector(hww.rel)

    def annotate_rel(rel_w: str) -> dict:
        prof = c33.profile(rel_w)
        maut, mdesc = detect_mirror_aut(rel_w)
        return {
            "verified_in_R": prof["in_R"],
            "central33_light_lee": prof["light_lee"],
            "central33_heavy_lee": prof["heavy_lee"],
            "scalar_Q6": prof["scalar_Q6"],
            "q4syl_pair": prof["q4syl_pair"],
            "bf37_g4_identity": BF37AffineG4.is_identity(rel_w),
            "mirror_aut": maut,
            "mirror_desc": mdesc,
        }

    # 1. Split finiteness targets (ready for bbeam --mode bidir-eq or --mode collapse)
    e_plus_raw = "YXyXYxxyXXYxxyXYXyxYxyXYXyxxYXXyxxYXyXYxyx".translate(str.maketrans("xyXY", "abAB"))
    l21, r21 = e_plus_raw[:21], inv_w(e_plus_raw[21:])
    # Q_14(G_5)-invisible finiteness commutator [[E_+, b], E_+] == 1:
    # Since [E_+, b] = E_+^-1 * E_+^b, [[E_+, b], E_+] = 1 <=> E_+^b * E_+ == E_+ * E_+^b (lengths 82 and 84)!
    e_plus_b = conj_w(E_PLUS, "b")
    q14_lhs = free_red(e_plus_b + E_PLUS)
    q14_rhs = free_red(E_PLUS + e_plus_b)

    # PR #807 gem: sharp 76-letter [U_46, w_12] == 1; since U_46 = U_34 * w_12, [U_46, w_12] == 1 <=> U_34 * w_12 == w_12 * U_34 (46 == 46)!
    if not ADJ76_U46.endswith(ADJ76_W12):
        raise RuntimeError("ADJ76_U46 suffix invariant violated")
    adj_u34 = ADJ76_U46[: -len(ADJ76_W12)]
    adj46_lhs = free_red(adj_u34 + ADJ76_W12)
    adj46_rhs = free_red(ADJ76_W12 + adj_u34)

    # OneShift.md gem: u^z == w on b, y = a b A, z = a y A = a^2 b A^2
    y_os = "abA"
    z_os = "aabAA"
    sub_by = {"b": "b", "B": "B", "y": y_os, "Y": inv_w(y_os)}
    u_os = free_red("".join(sub_by[c] for c in "byBBYbybYBBybY"))
    w_os = free_red("".join(sub_by[c] for c in "bbybyBYYBBYYbbYbYByyBByy"))
    uz_lhs = conj_w(u_os, z_os)

    split_finiteness_jobs = [
        {
            "id": "fin_Eplus_split21",
            "route": "Route4-BidirEq",
            "would_prove": "Finite B(2,5) (FortyTwo.lean 21=21 split)",
            "engine": "bbeam",
            "mode": "bidir-eq",
            "lhs": l21,
            "rhs": r21,
            "lhs_len": len(l21),
            "rhs_len": len(r21),
            "max_len": 64,
            "beam": 60000,
            "steps": 60,
            **annotate_rel(free_red(l21 + inv_w(r21))),
        },
        {
            "id": "fin_Adjacent76_46x46",
            "route": "Route4-Central33Grad-Gem807",
            "would_prove": "Finite B(2,5) (Adjacent [U_46,w_12]=1 <=> U_34*w_12 = w_12*U_34, 46=46 split with nonzero Central33 gradient!)",
            "engine": "bbeam",
            "mode": "bidir-eq",
            "lhs": adj46_lhs,
            "rhs": adj46_rhs,
            "lhs_len": len(adj46_lhs),
            "rhs_len": len(adj46_rhs),
            "max_len": 84,
            "beam": 60000,
            "steps": 60,
            **annotate_rel(free_red(adj46_lhs + inv_w(adj46_rhs))),
        },
        {
            "id": "fin_Positive_U34_V29",
            "route": "Route4-BidirEq",
            "would_prove": "Finite B(2,5) (Positive34.lean)",
            "engine": "bbeam",
            "mode": "bidir-eq",
            "max_trie_p": 6,
            "lhs": U_POS34,
            "rhs": V_POS29,
            "lhs_len": len(U_POS34),
            "rhs_len": len(V_POS29),
            "max_len": 68,
            "beam": 60000,
            "steps": 60,
            **annotate_rel(free_red(U_POS34 + inv_w(V_POS29))),
        },
        {
            "id": "fin_Shlepkin_S1_30x30",
            "route": "Route4-BidirEq",
            "would_prove": "Finite B(2,5) (Catalogue.md S_1)",
            "engine": "bbeam",
            "mode": "bidir-eq",
            "max_trie_p": 6,
            "lhs": S1_LHS,
            "rhs": S1_RHS,
            "lhs_len": len(S1_LHS),
            "rhs_len": len(S1_RHS),
            "max_len": 76,
            "beam": 60000,
            "steps": 60,
            **annotate_rel(free_red(S1_LHS + inv_w(S1_RHS))),
        },
        {
            "id": "fin_Shlepkin_D44_collapse",
            "route": "Route4-p6Trie-Gem",
            "would_prove": "Finite B(2,5) (Catalogue.md 44-letter universal pair criterion D_44)",
            "engine": "bbeam",
            "mode": "collapse",
            "max_trie_p": 6,
            "lhs": S1_D44,
            "rhs": "",
            "lhs_len": len(S1_D44),
            "rhs_len": 0,
            "max_len": 72,
            "beam": 60000,
            "steps": 60,
            **annotate_rel(S1_D44),
        },
        {
            "id": "fin_W54_mirror_tauA",
            "route": "Route4-MirrorTauA-Gem",
            "would_prove": "Finite <a,baB> / Shlepkin Row 29 (W_54 has tau_b & tau_a zero-drop mirror symmetries!)",
            "engine": "bbeam",
            "mode": "collapse",
            "lhs": W54_WORD,
            "rhs": "",
            "lhs_len": len(W54_WORD),
            "rhs_len": 0,
            "max_len": 78,
            "beam": 60000,
            "steps": 60,
            **annotate_rel(W54_WORD),
            "req_mirror_aut": "AbaB",
            "mirror_aut": "AbaB",
            "mirror_desc": "tau_a: (a->A, b->b)",
        },
        {
            "id": "fin_OneShift_uz_eq_w",
            "route": "Route4-BidirEq-Gem",
            "would_prove": "Finite B(2,5) (OneShift.lean u^z = w on <b, abA, aabAA>)",
            "engine": "bbeam",
            "mode": "bidir-eq",
            "max_trie_p": 6,
            "lhs": uz_lhs,
            "rhs": w_os,
            "lhs_len": len(uz_lhs),
            "rhs_len": len(w_os),
            "max_len": 116,
            "beam": 50000,
            "steps": 60,
            **annotate_rel(free_red(uz_lhs + inv_w(w_os))),
        },
        {
            "id": "fin_Q14Invisible_CommEplus",
            "route": "Route4-Q14Zero",
            "would_prove": "Finite B(2,5) (Natural.md [[E_+,b],E_+]=1 <=> E_+^b E_+ = E_+ E_+^b, 82=84 split; Central33=0!)",
            "engine": "bbeam",
            "mode": "bidir-eq",
            "lhs": q14_lhs,
            "rhs": q14_rhs,
            "lhs_len": len(q14_lhs),
            "rhs_len": len(q14_rhs),
            "max_len": 112,
            "beam": 50000,
            "steps": 60,
            **annotate_rel(free_red(q14_lhs + inv_w(q14_rhs))),
        },
    ]

    # 2. Bidirectional J_2 <-> Y_1^5 / Y_2^-5 light-only G_5 conjugacy jobs (max_root_len = 5 enforced by verifier!)
    j2_jobs = [
        {
            "id": "j2_mirror_theta_collapse",
            "route": "J2-MirrorTheta",
            "would_prove": "J_2 = 1 in B(2,5) (2x <theta> dedup + verified 2-path mirror check)",
            "engine": "bbeam",
            "mode": "collapse",
            "word": J2_WORD,
            "len": len(J2_WORD),
            "max_len": 72,
            "beam": 80000,
            "steps": 60,
        },
        {
            "id": "j2_bidir_Y1_plus5_light",
            "route": "J2-BidirG5",
            "would_prove": "J_2 ~ Y_1^+5 in G_5 = F_2/S_<=5 (implies J_2 = 1 in B(2,5))",
            "engine": "bbeam",
            "mode": "bidir-conj",
            "word": J2_WORD,
            "word_b": Y1_ROOT * 5,
            "light_only": True,
            "max_root_len": 5,
            "max_len": 76,
            "beam": 80000,
            "steps": 60,
        },
        {
            "id": "j2_bidir_Y2_minus5_light",
            "route": "J2-BidirG5",
            "would_prove": "J_2 ~ Y_2^-5 in G_5 = F_2/S_<=5 (implies J_2 = 1 in B(2,5))",
            "engine": "bbeam",
            "mode": "bidir-conj",
            "word": J2_WORD,
            "word_b": inv_w(Y2_ROOT) * 5,
            "light_only": True,
            "max_root_len": 5,
            "max_len": 76,
            "beam": 80000,
            "steps": 60,
        },
        # Complement the short, wide search. With much longer words use
        # a narrower beam and reserve two thirds of the steps for descent.
        {
            "id": "j2_excursion_210",
            "route": "J2-Excursion",
            "would_prove": "J_2 = 1 in B(2,5)",
            "engine": "bbeam",
            "mode": "collapse",
            "word": J2_WORD,
            "len": len(J2_WORD),
            "max_len": 5 * len(J2_WORD),
            "beam": 2048,
            "steps": 90,
            "excursion": True,
        },
    ]

    # 3. Certify Engel-adjacent rung V = <q, q^a> (q = [[b,a],a], |V|_R = 125, 25 cosets over <q>) via Todd-Coxeter
    v_net = scan_s1_closing_targets(hww, max_uv_len=8, tc_cap=600) if tc_scan else []

    # 4. Optional open80 Aut(B(2,5)) orbit compression (order-independent Union-Find over intersecting bounded balls)
    open_clusters = []
    if open80_path:
        if not os.path.isfile(open80_path):
            raise FileNotFoundError(f"--open-list file does not exist or is not a regular file: {open80_path}")
        line_items = []
        with open(open80_path, encoding="utf-8") as f_op:
            for line_no, raw_ln in enumerate(f_op, 1):
                w = raw_ln.strip()
                if w:
                    line_items.append((line_no, w))

        j1_orb = aut_compress_orbit(J1_WORD, max_nodes=120)[2]
        j2_orb = aut_compress_orbit(J2_WORD, max_nodes=120)[2]

        n_it = len(line_items)
        uf_par = list(range(n_it))

        def _find(x: int) -> int:
            while uf_par[x] != x:
                uf_par[x] = uf_par[uf_par[x]]
                x = uf_par[x]
            return x

        def _union(a: int, b: int) -> None:
            ra, rb = _find(a), _find(b)
            if ra != rb:
                if ra < rb:
                    uf_par[rb] = ra
                else:
                    uf_par[ra] = rb

        per_item = []
        key_owner = {}
        for i, (line_no, w) in enumerate(line_items):
            w_norm = normalize_ab_word(w)
            c0 = canon_c5(to_syl(w_norm))
            b_dig, b_f2, orb = aut_compress_orbit(w_norm, max_nodes=120)
            per_item.append((line_no, w, c0, b_dig, b_f2, orb))
            for oc in orb:
                prev = key_owner.get(oc)
                if prev is not None:
                    _union(i, prev)
                else:
                    key_owner[oc] = i

        comp_groups = {}
        for i in range(n_it):
            comp_groups.setdefault(_find(i), []).append(i)

        for root_i in sorted(comp_groups):
            idxs = comp_groups[root_i]
            lines_list = [per_item[i][0] for i in idxs]
            first_w = per_item[idxs[0]][1]
            first_c0 = per_item[idxs[0]][2]
            comp_orb = set()
            best_pair = None
            for i in idxs:
                _ln, _w, _c0, bd, bf2, ob = per_item[i]
                comp_orb |= ob
                cand_k = (len(bd), len(bf2), bd, bf2)
                if best_pair is None or cand_k < best_pair:
                    best_pair = cand_k
            best_dig_c, best_f2_c = best_pair[2], best_pair[3]
            if "" in comp_orb or best_dig_c == "":
                tag = "SOLVED_BY_AUT_P"
                best_dig_c, best_f2_c = "", ""
            elif comp_orb & j1_orb:
                tag = "J1_TRIVIAL_ORBIT"
            elif comp_orb & j2_orb:
                tag = "J2_ORBIT"
            else:
                tag = "OPEN_ORBIT"
            open_clusters.append({
                "lines": lines_list,
                "orig_len": len(first_w),
                "orig_syl": len(first_c0),
                "compressed_syl": len(best_dig_c),
                "compressed_f2_len": len(best_f2_c),
                "status": tag,
                "rep_word": best_f2_c,
            })

    return {
        "generated_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "elapsed_s": round(time.time() - t0, 3),
        "split_finiteness_jobs": split_finiteness_jobs,
        "j2_jobs": j2_jobs,
        "v_todd_coxeter_certified_targets": v_net,
        "aut_compressed_clusters": open_clusters,
    }


def validate_cli_io_paths(in_roles: list, out_roles: list) -> None:
    """Validate explicit CLI input files and output destinations (rejecting missing inputs, non-regular outputs,
    and any pairwise path, inode, or case-insensitive collision before reading/writing).
    """
    import errno as _errno
    import stat as _stat

    for flag, p in in_roles:
        if not p:
            continue
        try:
            st_in = os.stat(p)
        except OSError as exc:
            sys.stderr.write(f"ERROR: cannot open {flag} ({p}): {exc}\n")
            sys.exit(2)
        if not _stat.S_ISREG(st_in.st_mode):
            sys.stderr.write(f"ERROR: {flag} must be a regular file: {p}\n")
            sys.exit(2)

    for flag, p in out_roles:
        if not p:
            continue
        fp = pathlib.Path(p)
        par = fp.parent if str(fp.parent) != "" else pathlib.Path(".")
        if not par.is_dir():
            sys.stderr.write(f"ERROR: missing parent directory for {flag} ({p})\n")
            sys.exit(2)
        try:
            st_o = os.lstat(p)
            exists = True
        except OSError as exc:
            if exc.errno != _errno.ENOENT:
                sys.stderr.write(f"ERROR: cannot inspect {flag} ({p}): {exc}\n")
                sys.exit(2)
            st_o = None
            exists = False
        if exists and not _stat.S_ISREG(st_o.st_mode):
            sys.stderr.write(f"ERROR: {flag} destination must be a regular file (not directory/symlink/special): {p}\n")
            sys.exit(2)

    active = [(fl, p) for fl, p in (list(in_roles) + list(out_roles)) if p]
    for i in range(len(active)):
        fi, pi = active[i]
        ri, ai = os.path.realpath(pi), os.path.abspath(pi)
        si = os.stat(pi) if os.path.exists(pi) else None
        li = None
        try:
            li = os.lstat(pi)
        except OSError:
            pass
        for j in range(i + 1, len(active)):
            fj, pj = active[j]
            if ri == os.path.realpath(pj) or ai == os.path.abspath(pj):
                sys.stderr.write(f"ERROR: {fi} aliases {fj} ({pj})\n")
                sys.exit(2)
            sj = os.stat(pj) if os.path.exists(pj) else None
            lj = None
            try:
                lj = os.lstat(pj)
            except OSError:
                pass
            if (si and sj and (si.st_dev, si.st_ino) == (sj.st_dev, sj.st_ino)) or (
                li and lj and (li.st_dev, li.st_ino) == (lj.st_dev, lj.st_ino)
            ):
                sys.stderr.write(f"ERROR: {fi} and {fj} refer to the same inode\n")
                sys.exit(2)
            if si is None and sj is None and li is None and lj is None:
                try:
                    fd = os.open(pi, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
                    os.close(fd)
                    ci_hit = os.path.lexists(pj)
                    os.unlink(pi)
                    if ci_hit:
                        sys.stderr.write(f"ERROR: {fi} aliases {fj} on case-insensitive filesystem\n")
                        sys.exit(2)
                except OSError:
                    pass


def write_json_atomic(dest_path: str, payload_obj) -> None:
    import tempfile as _tempfile

    dp = pathlib.Path(dest_path)
    par = dp.parent if str(dp.parent) != "" else pathlib.Path(".")
    fd, tmp_p = _tempfile.mkstemp(prefix=f".{dp.name}.tmp.", dir=str(par))
    try:
        os.fchmod(fd, 0o644)
        raw = (json.dumps(payload_obj, indent=2) + "\n").encode("utf-8")
        with os.fdopen(fd, "wb") as f_out:
            f_out.write(raw)
            f_out.flush()
        os.replace(tmp_p, dest_path)
    except Exception:
        try:
            os.unlink(tmp_p)
        except OSError:
            pass
        raise


def main():
    ap = argparse.ArgumentParser(description="Generate & certify prioritized B(2,5) finiteness target net")
    ap.add_argument("--open-list", help="Optional newline-delimited open word list to Aut(B(2,5))-compress")
    ap.add_argument("--out", default="", help="Write JSON manifest to file")
    ap.add_argument("--no-tc-scan", action="store_true", help="Skip V = <q, q^a> Todd-Coxeter scan")
    ap.add_argument("--s1-scan", action="store_true", help="Run certified finiteness scan on S_1=<g_3,g_4> and V=<q,q^a>")
    ap.add_argument("--synthesize-zero-cover", action="store_true",
                    help="Synthesize exact Central33-heavy-free (z[23..32]=0) equivalents for all split finiteness targets")
    args = ap.parse_args()

    validate_cli_io_paths([("--open-list", args.open_list or "")], [("--out", args.out)])

    hww = HWWCollector()
    manifest = build_manifest(hww, open80_path=args.open_list, tc_scan=not args.no_tc_scan)

    if any(not j["verified_in_R"] for j in manifest["split_finiteness_jobs"]):
        sys.exit("FATAL: split finiteness target failed R(2,5) HWW check!")

    if args.s1_scan:
        manifest["s1_todd_coxeter_certified_targets"] = scan_s1_subgroup_targets(hww)
    if args.synthesize_zero_cover:
        c33 = Central33Collector(hww.rel)
        synth = []
        for j in manifest["split_finiteness_jobs"]:
            rel_w = free_red(j["lhs"] + inv_w(j["rhs"])) if j["mode"] == "bidir-eq" else (j["word"] if "word" in j else j["lhs"])
            res_s = synthesize_zero_cover_target(rel_w, hww, c33=c33)
            synth.append({"id": j["id"], **res_s})
        manifest["zero_heavy_cover_targets"] = synth

    if args.out:
        write_json_atomic(args.out, manifest)
    print(f"Target-Net ready in {manifest['elapsed_s']}s: "
          f"{len(manifest['split_finiteness_jobs'])} split finiteness jobs, "
          f"{len(manifest['j2_jobs'])} J2 jobs, "
          f"{len(manifest['v_todd_coxeter_certified_targets'])} Todd-Coxeter-certified V=<q,q^a> finiteness targets"
          + (f", {len(manifest.get('s1_todd_coxeter_certified_targets', []))} S_1/V targets" if args.s1_scan else "")
          + (f", {len(manifest.get('zero_heavy_cover_targets', []))} zero-heavy-cover equivalents" if args.synthesize_zero_cover else "")
          + (f", {len(manifest['aut_compressed_clusters'])} compressed open orbits" if args.open_list else ""))


if __name__ == "__main__":
    main()
