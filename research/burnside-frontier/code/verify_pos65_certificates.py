#!/usr/bin/env python3
"""Verify all 630 length-65 positive R(2,5)-identity certificates, orbit/residual classes, and Lean sync."""
from pathlib import Path
import re


def free_red(s: str) -> str:
    st = []
    for c in s:
        sc = c.swapcase()
        if st and st[-1] == sc:
            st.pop()
        else:
            st.append(c)
    return "".join(st)


def inv(s: str) -> str:
    return s[::-1].swapcase()


def swap_ab(s: str) -> str:
    return s.translate(str.maketrans("abAB", "baBA"))


def is_min_necklace(w: str) -> bool:
    n = len(w)
    for i in range(1, n):
        if w[i:] + w[:i] < w:
            return False
    return True


def canon_pos_orbit(w: str) -> str:
    n = len(w)
    return min(
        base[i:] + base[:i]
        for base in (w, w[::-1], swap_ab(w), swap_ab(w[::-1]))
        for i in range(n)
    )


def simplify_c5c5(s: str) -> str:
    while True:
        t = []
        for c in s:
            sc = c.swapcase()
            if t and t[-1] == sc:
                t.pop()
            elif len(t) >= 2 and t[-1] == c and t[-2] == c:
                t[-1] = sc
                t[-2] = sc
            else:
                t.append(c)
        t_str = "".join(t)
        L, R = 0, len(t_str)
        restarted = False
        while R - L > 1 and t_str[L].lower() == t_str[R - 1].lower():
            if t_str[L] != t_str[R - 1]:
                L += 1
                R -= 1
            else:
                n = 1
                while L + n < R and t_str[L + n] == t_str[L]:
                    n += 1
                if L + n == R:
                    break
                s = t_str[L + n : R] + t_str[L : L + n]
                restarted = True
                break
        if not restarted:
            return t_str[L:R]


def greedy_c5c5(s: str) -> str:
    while s:
        best = None
        n = len(s)
        max_k = (n * 2) // 5 + 1
        for i in range(n):
            t = s[i:] + s[:i]
            for k in range(2, max_k + 1):
                l = (5 * k + 1) // 2
                if l > n:
                    continue
                rt = t[:k]
                p = rt * 5
                if t[:l] != p[:l]:
                    continue
                lim = min(len(p), n)
                while l < lim and t[l] == p[l]:
                    l += 1
                u = simplify_c5c5(inv(p[l:]) + t[l:])
                if len(u) < n and (best is None or len(u) < len(best)):
                    best = u
        if best is None:
            break
        s = best
    return s


def canon_signed_residual(s: str) -> str:
    n = len(s)
    return min(
        base[i:] + base[:i]
        for base in (s, inv(s), swap_ab(s), swap_ab(inv(s)))
        for i in range(n)
    )


def verify_f2_trace(w: str, enc_trace: str) -> tuple[int, int]:
    cur = free_red(w)
    pow5_cnt = 0
    max_root = 0
    for item in enc_trace.split(";"):
        if not item:
            continue
        parts = item.split(":")
        if parts[0] == "rot":
            k = int(parts[1])
            if cur:
                k %= len(cur)
                cur = free_red(cur[k:] + cur[:k])
        elif parts[0] == "p5":
            k, root = int(parts[1]), parts[2]
            assert root and set(root) <= {"a", "A", "b", "B"}, f"bad root {root}"
            pow5_cnt += 1
            max_root = max(max_root, len(root))
            if cur:
                k %= len(cur)
                cur = cur[k:] + cur[:k]
            cur = free_red((inv(root) * 5) + cur)
        else:
            raise ValueError(f"unknown step {item}")
    assert cur == "", f"trace left non-empty residual {cur!r} for {w}"
    return pow5_cnt, max_root


def parse_lean_word(lean_text: str, name: str) -> str:
    m = re.search(rf"def {re.escape(name)} : List SignLetter :=\s*\[([^\]]+)\]", lean_text)
    assert m is not None, f"missing {name} in Lean file"
    letters = [tok.strip().lstrip(".") for tok in m.group(1).split(",")]
    return "".join(letters)


def main() -> None:
    here = Path(__file__).resolve().parent
    cert_path = here.parent / "data/pos65_certificates.tsv"
    lean_path = here.parent / "lean/PositiveGapAndCentralizerFrontier.lean"
    pos_root = here.parents[1] / "burnside-infinity/positive"
    cut_path = pos_root / "Checks/cut.txt"
    omit_path = pos_root / "Checks55/omitted.txt"

    omitted = set(omit_path.read_text().split())
    assert len(omitted) == 216
    rules = []
    for line in cut_path.read_text().splitlines():
        if not line.strip():
            continue
        u, _ = line.split()
        if u not in omitted:
            rules.append(u)
    assert len(rules) == 5548

    # Build Aho-Corasick automaton for the 5,548 proved positive shortenings
    from collections import deque

    nxt = [[-1, -1]]
    dead = [False]
    fail = [0]
    for pat in rules:
        u = 0
        for ch in pat:
            c = ord(ch) - ord("a")
            if nxt[u][c] < 0:
                nxt[u][c] = len(nxt)
                nxt.append([-1, -1])
                dead.append(False)
                fail.append(0)
            u = nxt[u][c]
        dead[u] = True

    q = deque([0])
    while q:
        u = q.popleft()
        if dead[fail[u]]:
            dead[u] = True
        for c in (0, 1):
            z = nxt[fail[u]][c] if u else 0
            t = nxt[u][c]
            if t < 0:
                nxt[u][c] = z
            else:
                fail[t] = z
                q.append(t)

    def avoids_rules_on_circle(w: str) -> bool:
        u = 0
        for ch in w + w:
            u = nxt[u][ord(ch) - ord("a")]
            if dead[u]:
                return False
        return True

    lines = [ln for ln in cert_path.read_text().splitlines() if ln.strip()]
    assert len(lines) == 630, f"expected 630 rows, got {len(lines)}"

    seen = set()
    prev_w = ""
    greedy_cnt = 0
    tie_cnt = 0
    nz_witness = 0
    max_p5 = 0
    max_rl = 0
    tie_words = []

    for ln in lines:
        w, lbl, kind, enc = ln.split("\t")
        assert len(w) == 65 and set(w) <= {"a", "b"}
        assert w.count("a") % 5 == 0 and w.count("b") % 5 == 0
        assert w > prev_w, f"TSV not strictly sorted at {w}"
        prev_w = w
        assert w not in seen and is_min_necklace(w)
        assert avoids_rules_on_circle(w), f"word hits shortening rule on circle: {w}"
        seen.add(w)
        if lbl != "000000":
            nz_witness += 1
        if kind == "greedy":
            greedy_cnt += 1
        elif kind == "tie_bfs":
            tie_cnt += 1
            tie_words.append(w)
        else:
            raise ValueError(kind)
        p5, rl = verify_f2_trace(w, enc)
        max_p5 = max(max_p5, p5)
        max_rl = max(max_rl, rl)

    assert greedy_cnt == 562 and tie_cnt == 68 and nz_witness == 576
    assert max_p5 == 26 and max_rl == 16

    # Verify the 17 input-necklace orbits of size 4 and exact match with Lean pos65Orbit1..17
    orbits: dict[str, list[str]] = {}
    res_classes: dict[tuple[int, str], list[str]] = {}
    for w in tie_words:
        orbits.setdefault(canon_pos_orbit(w), []).append(w)
        res = greedy_c5c5(simplify_c5c5(w))
        assert res != "", f"tie_bfs word unexpectedly collapsed under greedy_c5c5: {w}"
        res_classes.setdefault((len(res), canon_signed_residual(res)), []).append(w)

    assert len(orbits) == 17, f"expected 17 input-necklace orbits, got {len(orbits)}"
    assert all(len(v) == 4 for v in orbits.values()), "expected every input orbit to have size 4"

    lean_text = lean_path.read_text()
    lean_orbits = [parse_lean_word(lean_text, f"pos65Orbit{i}") for i in range(1, 18)]
    assert lean_orbits == sorted(orbits.keys()), "Lean pos65Orbit1..17 mismatch with TSV orbits"

    # Verify the 8 signed-residual classes (4 at length 35: 7,9,16,16; 4 at length 44: 2,2,8,8)
    sizes_35 = sorted(len(v) for (rlen, _), v in res_classes.items() if rlen == 35)
    sizes_44 = sorted(len(v) for (rlen, _), v in res_classes.items() if rlen == 44)
    assert len(res_classes) == 8 and sizes_35 == [7, 9, 16, 16] and sizes_44 == [2, 2, 8, 8]

    # Verify the 70-letter Shlepkin #1981 completion z70Word in Lean
    l1981 = parse_lean_word(lean_text, "shlepkin1981L")
    r1981 = parse_lean_word(lean_text, "shlepkin1981R")
    t1981 = parse_lean_word(lean_text, "shlepkin1981T")
    u6 = parse_lean_word(lean_text, "shlepkin1981U6")
    u8 = parse_lean_word(lean_text, "shlepkin1981U8")
    lt = l1981 + t1981
    z70 = r1981 + t1981
    assert len(l1981) == 36 and len(r1981) == 36 and len(t1981) == 34 and len(z70) == 70
    assert lt[22:] + lt[:22] == (u6 * 5) + (u8 * 5)

    print(
        f"VERIFIED all 630 length-65 positive R(2,5)-identity necklaces in exact F_2 "
        f"(greedy={greedy_cnt}, tie_bfs={tie_cnt} [17 input orbits x 4 synced with Lean; "
        f"8 signed-residual classes 35:{sizes_35}, 44:{sizes_44}], "
        f"witness_nz={nz_witness}, max_pow5={max_p5}, max_root_len={max_rl}, z70Word=70)."
    )


if __name__ == "__main__":
    main()
