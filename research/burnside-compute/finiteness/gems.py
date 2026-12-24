#!/usr/bin/env python3
"""Mined Algorithmic & Algebraic Gems from `research/burnside-*` (gemini-a631, task #810).

Integrates three high-leverage mathematical engines discovered across the research folders:
  1. `Central33Collector` (from `burnside-5/.../Central.mjs` + `tails.json`):
     Exact 33-coordinate central fifth-power cover F_2 / ([N, F_2] N^5) of order 5^67, dual to
     23 light fifth powers (|r|<=5), 9 length-6 fifth powers, and 1 length-7 fifth power, plus
     the Q_6 (`5^35`) central obstruction coordinate `z[32] % 5` (vanishing on all `|r| <= 6` fifth powers)
     and Q_{4-syl} (`5^36`) pair `(z[31], z[32])`.
  2. `BF37AffineG4` (from `burnside-frontier/.../InfiniteOrderJ2AndClass6.lean` & `burnside-star/.../JointProduct.cjs`):
     Exact O(|w|) characteristic-0 cyclotomic `GL_6(Z[zeta_5])` affine representation Phi_6 on Z^20
     killing all 160 fifth powers of length <= 4, plus the Projected Signed Double-Area Homomorphism
     `A_U : ker(Phi_6) -> Z` killing all conjugated |v|<=4 fifth powers across all 125 frames!
  3. `SyllableCascade` & `detect_mirror_aut` (from `burnside-infinity/routes/short/Minimum.py` & `BF55`):
     Half-period direct shortening (k >= 5m/2), zero-cost neutral-step BFS cascade (k = 5m/2 - 1),
     and generalized W(B_2) signed-permutation mirror-automorphism detection.
"""
from collections import deque
import pathlib

HERE = pathlib.Path(__file__).resolve().parent

BASIS_ROOTS_33 = (
    "A", "B", "Ab", "AB", "AAb", "AAB", "Abb", "ABB", "AAbb", "AABB",
    "ABab", "ABaB", "ABAb", "AAbab", "AAbaB", "AAbAb", "AAbAB", "AABab", "AABAB",
    "ABabb", "ABaBB", "ABAbb", "ABBab",
    "AAbabb", "AAbaBB", "AAbAbb", "AAbABB", "AAbbaB", "AAbbAB", "AABaab", "AABaBB", "ABabAb",
    "ABaBabb",
)

# All 7 nontrivial signed generator permutations in W(B_2) as 4-char maps for "abAB"
SIGNED_PERMS_WB2 = (
    ("aBAb", "tau_b (b <-> B)"),
    ("AbaB", "tau_a (a <-> A)"),
    ("ABab", "tau_ab (a <-> A, b <-> B)"),
    ("baBA", "swap (a <-> b)"),
    ("BAba", "swap_inv (a <-> B, b <-> A)"),
    ("bABa", "rot90 (a -> b, b -> A)"),
    ("BabA", "rot270 (a -> B, b -> a)"),
)


def is_valid_wb2_aut(map4: str) -> bool:
    """Verify map4 for 'abAB' is a nontrivial signed generator automorphism preserving inversion on every letter."""
    if not isinstance(map4, str) or len(map4) != 4 or map4 == "abAB":
        return False
    if set(map4) != set("abAB"):
        return False
    return map4[2] == map4[0].swapcase() and map4[3] == map4[1].swapcase()


def normalize_ab_word(w: str, allow_empty: bool = True) -> str:
    """Validate word uses strictly ONE alphabet ('abAB' or 'xyXY') and normalize to 'abAB'."""
    if not isinstance(w, str):
        raise ValueError("word must be a string")
    if not w:
        if allow_empty:
            return ""
        raise ValueError("empty word is not allowed here")
    s = set(w)
    if s <= set("abAB"):
        return w
    if s <= set("xyXY"):
        return w.translate(str.maketrans("xyXY", "abAB"))
    raise ValueError(f"word must use a single alphabet ('abAB' or 'xyXY'), got invalid/mixed characters in {w!r}")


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


ORDER = {c: i for i, c in enumerate("abAB")}


def canon_cyc(w: str) -> str:
    c = cyc_red(w)
    if not c:
        return ""
    return min((c[i:] + c[:i] for i in range(len(c))), key=lambda u: [ORDER[ch] for ch in u])


def apply_wb2_aut(map4: str, w: str) -> str:
    if not is_valid_wb2_aut(map4):
        raise ValueError(f"Invalid W(B_2) signed generator automorphism: {map4!r}")
    w_norm = normalize_ab_word(w)
    tr = str.maketrans("abAB", map4)
    return w_norm.translate(tr)


def detect_all_mirror_auts(w: str) -> list:
    """Return all (map4, desc) signed generator automorphisms in W(B_2) sending W to rot(W^-1)."""
    w_norm = normalize_ab_word(w)
    inv_c = canon_cyc(inv_w(w_norm))
    return [(map4, desc) for map4, desc in SIGNED_PERMS_WB2 if canon_cyc(apply_wb2_aut(map4, w_norm)) == inv_c]


def detect_mirror_aut(w: str):
    """Return first (map4, desc) if any signed generator automorphism in W(B_2) sends W to rot(W^-1)."""
    matches = detect_all_mirror_auts(w)
    return matches[0] if matches else (None, None)


# ============================================================================
# 1. Exact 33-Dim Central Cover Collector (Order 5^67)
# ============================================================================
class Central33Collector:
    # Shared across instances: parsed tail table and per-(HWW table fingerprint, word) collection results.
    _TAIL_CACHE = None
    _COLLECT_CACHE = {}
    _COLLECT_CACHE_MAX = 200000

    def __init__(self, hww_rel):
        self.rel = hww_rel  # 35x35 list from HWWCollector
        self._rel_fp = hash(tuple(tuple(tuple(cell) for cell in row) for row in hww_rel))
        if Central33Collector._TAIL_CACHE is not None:
            self.tail = Central33Collector._TAIL_CACHE
            return
        self.tail = [[0] * 33 for _ in range(35 * 35)]
        hpp = (HERE.parent / "engine" / "central33.hpp").read_text(encoding="utf-8")
        in_raw = False
        cnt = 0
        for line in hpp.splitlines():
            if 'return R"(' in line:
                in_raw = True
                continue
            if in_raw and line.strip().startswith(')";'):
                break
            parts = line.split()
            if in_raw and len(parts) == 3 and len(parts[2]) == 33:
                j, i, row = int(parts[0]), int(parts[1]), parts[2]
                self.tail[35 * i + j] = [int(ch) for ch in row]
                cnt += 1
        if cnt != 199:
            raise RuntimeError(f"Expected 199 sparse tail rows in central33.hpp, got {cnt}")
        Central33Collector._TAIL_CACHE = self.tail

    def collect(self, w: str) -> tuple:
        w = normalize_ab_word(w)
        key = (self._rel_fp, w)
        hit = Central33Collector._COLLECT_CACHE.get(key)
        if hit is not None:
            return hit
        res = self._collect_uncached(w)
        if len(Central33Collector._COLLECT_CACHE) >= Central33Collector._COLLECT_CACHE_MAX:
            Central33Collector._COLLECT_CACHE.clear()
        Central33Collector._COLLECT_CACHE[key] = res
        return res

    def _collect_uncached(self, w: str) -> tuple:
        exps = [0] * 35
        extras = [0] * (35 * 35)
        rel = self.rel

        def add_extra(i: int, j: int, r: int = 1):
            a = i * 35 + j
            extras[a] = (extras[a] + r) % 5

        def insert(i: int):
            rebuild = []
            for j in range(34, i, -1):
                ej = exps[j]
                if not ej:
                    continue
                add_extra(i, j, ej)
                if rel[j][i]:
                    rebuild.append(j)
            exps[i] += 1
            if exps[i] == 5:
                exps[i] = 0
                add_extra(i, i, 1)
            if not rebuild:
                return
            start = rebuild[-1]
            suffix = exps[start:]
            for j in range(start, 35):
                exps[j] = 0
            for off, cnt in enumerate(suffix):
                j = start + off
                for _ in range(cnt):
                    insert(j)
                    for k in rel[j][i]:
                        insert(k)

        for ch in w:
            if ch == "a":
                insert(1)
            elif ch == "b":
                insert(2)
            elif ch == "A":
                for _ in range(4):
                    insert(1)
                add_extra(1, 1, -1)
            elif ch == "B":
                for _ in range(4):
                    insert(2)
                add_extra(2, 2, -1)

        z = [0] * 33
        for t, et in enumerate(extras):
            if et:
                row = self.tail[t]
                for q in range(33):
                    z[q] += et * row[q]
        return tuple(exps[1:]), tuple(x % 5 for x in z)

    def profile(self, w: str) -> dict:
        base, z = self.collect(w)
        light_lee = sum(min(x, (5 - x) % 5) for x in z[:23])
        heavy_lee = sum(min(x, (5 - x) % 5) for x in z[23:])
        return {
            "in_R": all(x == 0 for x in base),
            "z": "".join(str(x) for x in z),
            "light_lee": light_lee,
            "heavy_lee": heavy_lee,
            "scalar_Q6": z[32] % 5,
            "q4syl_pair": [z[31], z[32]],
        }


# ============================================================================
# 2. BF37 Characteristic-0 Cyclotomic GL_6(Z[zeta_5]) Affine Action & Double-Area A_U
# ============================================================================
class BF37AffineG4:
    """Exact integer arithmetic representation Phi_6 on Z[zeta_5]^5 = Z^{5 x 4} (basis 1, zeta, zeta^2, zeta^3).
    Recall zeta^4 = -1 - zeta - zeta^2 - zeta^3.
    Generators:
      a(v) = S(v) - e_2 + e_4,   where (S v)_{i+1} = v_i   (indices mod 5)
      b(v) = T(v),               where (T v)_i = zeta^i * v_i
    Kills all w^5 for |w| <= 4 (160 words) and runs in O(|w|) integer additions!
    """

    @staticmethod
    def _mul_zeta_pow(vec4: list, k: int) -> list:
        k %= 5
        if k == 0:
            return list(vec4)
        cur = list(vec4)
        for _ in range(k):
            # (c0 + c1 z + c2 z^2 + c3 z^3) * z = -c3 + (c0 - c3) z + (c1 - c3) z^2 + (c2 - c3) z^3
            c0, c1, c2, c3 = cur
            cur = [-c3, c0 - c3, c1 - c3, c2 - c3]
        return cur

    @classmethod
    def eval_affine(cls, w: str) -> tuple:
        """Evaluate word w (left-to-right composition or right-to-left operator) on v=0 and track linear frame.
        Let operator act on left: (u * c)(v) = u(c(v)). Instead track affine state (rot, diag_slope, phase, trans)
        or apply backwards on v0 = 0 to get exact translation vector t(w) = Phi_6(w)(0) in Z^{5x4} and linear part!
        """
        # Linear part of a is S (i -> i+1), linear part of b is T (mul row i by zeta^i).
        # Note T * S: (T S v)_i = zeta^i v_{i-1}, whereas (S T v)_i = zeta^{i-1} v_{i-1} = zeta^{-1} (T S v)_i.
        # Every linear part has unique normal form zeta^k * S^r * T^s with (r, s, k) in (Z/5Z)^3!
        w = normalize_ab_word(w)
        v = [[0, 0, 0, 0] for _ in range(5)]
        r, s, k = 0, 0, 0
        for ch in reversed(w):
            if ch == "a":
                # S(v) - e_2 + e_4: new_row[i] = v[(i-1)%5]
                v = [v[(i - 1) % 5][:] for i in range(5)]
                v[2][0] -= 1
                v[4][0] += 1
                # S * (zeta^k S^r T^s): S^r -> S^{r+1}
                r = (r + 1) % 5
            elif ch == "A":
                # a^-1(u) = S^-1(u + e_2 - e_4)
                v[2][0] += 1
                v[4][0] -= 1
                v = [v[(i + 1) % 5][:] for i in range(5)]
                r = (r - 1) % 5
            elif ch == "b":
                v = [cls._mul_zeta_pow(v[i], i) for i in range(5)]
                # T * (zeta^k S^r T^s): T S^r = zeta^r S^r T
                k = (k + r) % 5
                s = (s + 1) % 5
            elif ch == "B":
                v = [cls._mul_zeta_pow(v[i], -i) for i in range(5)]
                k = (k - r) % 5
                s = (s - 1) % 5
        trans_tuple = tuple(tuple(row) for row in v)
        return (r, s, k), trans_tuple

    @classmethod
    def is_identity(cls, w: str) -> bool:
        lin, tr = cls.eval_affine(w)
        return lin == (0, 0, 0) and all(x == 0 for row in tr for x in row)

    @staticmethod
    def projected_double_area(w: str, frame=(0, 0, 0)) -> int:
        """BF37 Projected Signed Double-Area Homomorphism A_U : ker(Phi_6) -> Z (from JointProduct.cjs).
        Vanishes identically on all conjugated |v| <= 4 fifth powers across all 125 frames!
        """
        w = normalize_ab_word(w)
        i, j, k = frame
        x, y, z = 0, 0, 0
        for c in w:
            if c == "b":
                j = (j + 1) % 5
            elif c == "B":
                j = (j + 4) % 5
            elif c == "A":
                i = (i + 4) % 5
                k = (k + 5 - j) % 5
            if c in ("a", "A") and i in (1, 3):
                row = 5 - i
                s = (1 if c == "a" else -1) * (row - 3)
                ph = (j * row + k) % 5
                dx = s * ((1 if ph == 1 else 0) - (1 if ph == 0 else 0))
                dy = s * ((1 if ph == 2 else 0) - (1 if ph == 4 else 0))
                z += x * dy - y * dx
                x += dx
                y += dy
            if c == "a":
                i = (i + 1) % 5
                k = (k + j) % 5
        return z


# ============================================================================
# 3. Minimum.py Half-Period & Neutral-Step (k = 5m/2 - 1) Syllable Cascade
# ============================================================================
class SyllableCascade:
    """Direct half-period syllable shortenings (k >= 5m/2) + zero-cost neutral-step BFS cascade (k = 5m/2 - 1)."""

    @staticmethod
    def _lin_push(o: list, g: int, e: int):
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

    @classmethod
    def _cyc_syl(cls, o: list) -> list:
        o = list(o)
        while len(o) >= 2 and o[0][0] == o[-1][0]:
            ne = (o[0][1] + o[-1][1]) % 5
            o.pop()
            if ne == 0:
                o.pop(0)
            else:
                o[0] = (o[0][0], ne)
        return o

    @classmethod
    def reduce_via_neutral_cascade(cls, syl_word: list, max_neutral_visited: int = 250) -> list:
        cur = cls._cyc_syl(syl_word)
        improved = True
        while improved and len(cur) > 0:
            improved = False
            n = len(cur)
            vis = {tuple(cur)}
            q = deque([cur])
            while q and len(vis) <= max_neutral_visited:
                u = q.popleft()
                un = len(u)
                for i in range(un):
                    rot = u[i:] + u[:i]
                    # A neutral or shortening contact needs 5m/2 - 1 <= k <= un.
                    for m in range(2, 2 * (un + 1) // 5 + 1, 2):
                        k = m
                        while k < un and k < 5 * m and rot[k] == rot[k % m]:
                            k += 1
                        need_neutral = (5 * m) // 2 - 1
                        if k < need_neutral:
                            continue
                        # Build inv(root^5[0..k-1])? Equivalent: inv(root)^5 + rot
                        ui = [(g, (5 - e) % 5) for g, e in reversed(rot[:m])]
                        s = []
                        for _ in range(5):
                            for g, e in ui:
                                cls._lin_push(s, g, e)
                        for g, e in rot:
                            cls._lin_push(s, g, e)
                        cand = cls._cyc_syl(s)
                        if len(cand) < n:
                            cur = cand
                            improved = True
                            break
                        if len(cand) == n:
                            tc = tuple(cand)
                            if tc not in vis and len(vis) < max_neutral_visited:
                                vis.add(tc)
                                q.append(cand)
                    if improved:
                        break
                if improved:
                    break
        return cur
