#!/usr/bin/env python3
"""Verify all 630 length-65 positive R(2,5)-identity certificates in exact F_2 arithmetic."""
from pathlib import Path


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


def is_min_necklace(w: str) -> bool:
    n = len(w)
    for i in range(1, n):
        if w[i:] + w[:i] < w:
            return False
    return True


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


def main() -> None:
    here = Path(__file__).resolve().parent
    cert_path = here.parent / "data/pos65_certificates.tsv"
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
    greedy_cnt = 0
    tie_cnt = 0
    nz_witness = 0
    max_p5 = 0
    max_rl = 0

    for ln in lines:
        w, lbl, kind, enc = ln.split("\t")
        assert len(w) == 65 and set(w) <= {"a", "b"}
        assert w.count("a") % 5 == 0 and w.count("b") % 5 == 0
        assert w not in seen and is_min_necklace(w)
        assert avoids_rules_on_circle(w), f"word hits shortening rule on circle: {w}"
        seen.add(w)
        if lbl != "000000":
            nz_witness += 1
        if kind == "greedy":
            greedy_cnt += 1
        elif kind == "tie_bfs":
            tie_cnt += 1
        else:
            raise ValueError(kind)
        p5, rl = verify_f2_trace(w, enc)
        max_p5 = max(max_p5, p5)
        max_rl = max(max_rl, rl)

    assert greedy_cnt == 562 and tie_cnt == 68 and nz_witness == 576
    assert max_p5 == 26 and max_rl == 16
    print(
        f"VERIFIED all 630 length-65 positive R(2,5)-identity necklaces in exact F_2 "
        f"(greedy={greedy_cnt}, tie_bfs={tie_cnt}, witness_nz={nz_witness}, "
        f"max_pow5={max_p5}, max_root_len={max_rl})."
    )


if __name__ == "__main__":
    main()
