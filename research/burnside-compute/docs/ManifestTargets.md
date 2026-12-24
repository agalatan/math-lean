# Manifest target words and what a hit proves

[gemini-a631 · task #869](https://github.com/agalatan/math-lean/issues/869).
Write $F = F(a, b)$ (`A` $= a^{-1}$, `B` $= b^{-1}$), $B = F / F^5$,
$R = R(2, 5)$ ($|R| = 5^{34}$), and $N = \ker(F \twoheadrightarrow R)$.
Every search target below is verified to lie in $N$ (`in_R = True`).
Status labels (`**Lean**`, `**P**`, `**C**`, `**open**`) follow
[`docs/RESEARCH.md`](../../../docs/RESEARCH.md) and
[`burnside-guide/CRITERIA.md`](../../burnside-guide/CRITERIA.md).

- **What a verified hit proves:** Only an output accepted by
  [`verifier/verify_cert.py`](../verifier/verify_cert.py) against the job's
  exact original statement establishes the column **Hit in $B$** below, and
  therefore its stated mathematical consequence.
- **What an exhausted or missed run proves:** **Nothing about $B(2, 5)$.**
  Finite beam width, length caps (`--maxlen`), local deduplication, and
  restricted move profiles (`--light-only`, static Trie depth) can prune
  valid fifth-power proofs. Every `NO_HIT` or `LIMIT` leaves its target
  **open**.

---

## 1. Summary table of all manifest and Heisenberg jobs

For `bidir-eq` jobs (`U = V`), invariants are evaluated on the freely reduced
relator $w = U V^{-1} \in N$. Column **`Central33`** gives
$(\mathrm{light\_lee}, \mathrm{heavy\_lee})$ on `z[0..22]` vs `z[23..32]`
from [`engine/central33.hpp`](../engine/central33.hpp); **`Q6`** is `z[32] % 5`
(vanishing on all $|r|_{\mathrm{cyc}} \le 6$ fifth powers); **`BF37`** reports
whether $\Phi_6(w) = I$ in the $G_4$ cyclotomic affine representation
(`BF37AffineG4` in [`finiteness/gems.py`](../finiteness/gems.py), all entries
with `True` also satisfy $A_U(w) = 0$); **`Mirrors`** lists all signed
generator permutations $\phi \in W(B_2)$ sending $w$ to a cyclic conjugate of
$w^{-1}$. Escalation rungs `__r2` and `__r3` test the **same** mathematical
claim with $4\times$ and $16\times$ beam width, $+20$ and $+40$ steps, and
$+12$ and $+24$ length cap.

| Job ID | Mode | Length (`cyc`) | `Central33` (`Q6`) | `BF37` | Mirrors | Hit in $B$ & consequence | Primary proof / source & label |
|---|---|---:|---|---|---|---|---|
| `fin_Eplus_split21` | `bidir-eq` | $21 = 21$ (`42`) | `(22, 0)` (`0`) | `False` | `AbaB`, `ABab` | $E_+ = 1 \iff$ **`Finite B(2,5)`** | [`FortyTwo.lean`](../../burnside-5/Burnside5/Core/FortyTwo.lean) (`FortyTwo.free_finite_iff`, `Power42.finite_of_list`), **Lean, local** |
| `fin_Adjacent76_46x46` | `bidir-eq` | $46 = 46$ (`76`) | `(1, 2)` (`0`) | `False` | — | $[U_{46}, w_{12}] = 1 \iff$ **`Finite B(2,5)`** | [`Adjacent/README.md`](../../burnside-rank/Finiteness/Adjacent/README.md) (`Adjacent.lean` + `Positions` from [`MixedPartners.md`](../../burnside-factors/MixedPartners.md)), **P, author only** |
| `fin_Positive_U34_V29` | `bidir-eq` | $34 = 29$ (`63`) | `(24, 16)` (`3`) | `False` | — | $U_{34} = V_{29} \iff$ **`Finite B(2,5)`** | [`Positive34.lean`](../../burnside-infinity/positive/Lean/Positive34.lean) (`Positive.finite_iff`), row `burnside-infinity:P1`, **Lean, local** |
| `fin_Shlepkin_S1_30x30` | `bidir-eq` | $30 = 30$ (`60`) | `(27, 11)` (`0`) | `False` | `BAba` | $S_1(a, b) \iff$ **`Finite B(2,5)`** | [`Catalogue.md`](../../burnside-factors/Catalogue.md) §1, [`Relative.py`](../../burnside-factors/Relative.py), [`Single.lean`](../../burnside-5/Burnside5/Core/Single.lean), **P and C** |
| `fin_Shlepkin_D44_collapse` | `collapse` | $44$ (`44`) | `(23, 2)` (`0`) | `False` | `AbaB` | $D_{44} = 1 \iff S_1 \iff$ **`Finite B(2,5)`** | [`shlepkin/README.md`](../../burnside-infinity/shlepkin/README.md) §"Row 1", [`Catalogue.md`](../../burnside-factors/Catalogue.md), **P and C** |
| `fin_W54_mirror_tauA` | `collapse` | $54$ (`54`) | `(3, 0)` (`0`) | `False` | `aBAb`, `AbaB` | $W_{54} = 1 \implies \langle a, b a b^{-1}\rangle$ finite $\iff$ **`Finite B(2,5)`** | [`Catalogue.md`](../../burnside-factors/Catalogue.md) (row 29, [`Descend.py`](../../burnside-factors/Descend.py)) + `Single.adjacent`, **P and C, author only** |
| `fin_OneShift_uz_eq_w` | `bidir-eq` | $34 = 40$ (`72`) | `(31, 10)` (`0`) | `True` | — | $u^z = w \implies u^z \in \langle b, y\rangle_Q \iff$ **`Finite B(2,5)`** | [`OneShift.lean`](../../burnside-factors/OneShift.lean) (`OneShift.finite_iff`, $k = 1$), **Lean, local** |
| `fin_Q14Invisible_CommEplus` | `bidir-eq` | $82 = 84$ (`166`) | `(0, 0)` (`0`) | `True` | — | $[[E_+, b], E_+] = 1 \iff$ **`Finite B(2,5)`** | [`Lift/Natural.md`](../../burnside-rank/Finiteness/Lift/Natural.md) §"A check against using Fox zero as the goal", **P, author only** |
| `fin_V52_mirror_stock` / `fin_V52_mirror_c33` | `collapse` | $52$ (`52`) | `(17, 0)` (`0`) | `True` | `AbaB` | `word52 = 1` $\iff$ **`Finite B(2,5)`** | `Burnside5/Core/HeisenbergCriteria.lean` (`free_finite52_iff`, `finite_of_cert52`, [#868](https://github.com/agalatan/math-lean/pull/868)), **Lean, local** |
| `fin_V58_zero_stock` / `fin_V58_zero_c33` | `collapse` | $58$ (`58`) | `(0, 0)` (`0`) | `True` | — | `word58 = 1` $\iff$ **`Finite B(2,5)`** | `Burnside5/Core/HeisenbergCriteria.lean` (`free_finite58_iff`, `finite_of_cert58`, [#868](https://github.com/agalatan/math-lean/pull/868)), **Lean, local** |
| `j2_mirror_theta_collapse` | `collapse` | $42$ (`42`) | `(30, 8)` (`0`) | `False` | `aBAb` | **$J_2 = 1$ in $B(2,5)$** *(finiteness of $B$ not known to follow)* | [`CRITERIA.md`](../../burnside-guide/CRITERIA.md) §"The $J_2$ line"; [`J2Infinite.lean`](../../burnside-infinity/j2/lean/J2Infinite.lean) |
| `j2_bidir_Y1_plus5_light` | `bidir-conj` | $42 \leftrightarrow 65$ (`107`) | `(25, 0)` (`0`) | `False` | — | $J_2 \sim Y_1^5$ in $G_5 \implies$ **$J_2 = 1$ in $B(2,5)$** | [`G5SPECTRAL.md`](../../burnside-5/notes/G5SPECTRAL.md), [`verify_cert.py`](../verifier/verify_cert.py) ($Y_1^5 = 1$ in $B$) |
| `j2_bidir_Y2_minus5_light` | `bidir-conj` | $42 \leftrightarrow 65$ (`107`) | `(25, 0)` (`0`) | `False` | — | $J_2 \sim Y_2^{-5}$ in $G_5 \implies$ **$J_2 = 1$ in $B(2,5)$** | [`G5SPECTRAL.md`](../../burnside-5/notes/G5SPECTRAL.md), [`verify_cert.py`](../verifier/verify_cert.py) ($Y_2^{-5} = 1$ in $B$) |
| `j2_excursion_210` | `collapse` | $42$ (`42`) | `(30, 8)` (`0`) | `False` | `aBAb` | **$J_2 = 1$ in $B(2,5)$** | [`Search.md`](../Search.md) (narrow 210-letter scheduled excursion) |
| `hww_row_23_1` | `collapse` | $1{,}104$ (`1,104`) | `(32, 1)` (`0`) | `False` | — | $[g_{23}, a] = 1$ in $B$ *(1 of 33 PC actor rows)* | [`Lift/PC.md`](../../burnside-rank/Finiteness/Lift/PC.md) (`PC34.tail_finite` requires all 33 actor rows) |
| `hww_row_25_1` | `collapse` | $1{,}184$ (`1,184`) | `(30, 12)` (`1`) | `False` | — | $[g_{25}, a] = 1$ in $B$ *(1 of 33 PC actor rows)* | [`Lift/PC.md`](../../burnside-rank/Finiteness/Lift/PC.md) (`Q6 = 1` $\implies$ requires root length $\ge 7$) |
| `hww_row_28_2` | `collapse` | $1{,}184$ (`1,184`) | `(37, 13)` (`0`) | `False` | — | $[g_{28}, b] = 1$ in $B$ *(1 of 33 PC actor rows)* | [`Lift/PC.md`](../../burnside-rank/Finiteness/Lift/PC.md) (`PC34.tail_finite` requires all 33 actor rows) |
| `ctl_J1_mirror_collapse` | `collapse` | $42$ (`42`) | `(28, 13)` (`0`) | `False` | `aBAb` | $J_1 = 1$ in $B$ *(already proved; pipeline control)* | [`J1.lean`](../../burnside-5/Burnside5/Tools/J1.lean) (23 fifths), [`J1Ten.lean`](../../burnside-5/Burnside5/Tools/J1Ten.lean) (25 fifths), **Lean, local** |

---

## 2. Detailed notes by target group

### A. Single-equation criteria equivalent to `Finite B(2, 5)`

1. **`fin_Eplus_split21` ([`target_net.py`](../finiteness/target_net.py)):**
   Splits the 42-letter word $E_+$ (`YXyXYxxyXXYxxyXYXyxYxyXYXyxxYXXyxxYXyXYxyx`
   translated to `abAB`) into two 21-letter halves $L_{21} = R_{21}$. In
   [`FortyTwo.lean`](../../burnside-5/Burnside5/Core/FortyTwo.lean) and
   [`Reversal.lean`](../../burnside-5/Burnside5/Core/Reversal.lean),
   `FortyTwo.word x y = 1` is equivalent to the 6-letter reversal
   $g_3 g_4 g_3^2 g_4^2 = g_4^2 g_3^2 g_4 g_3$ on $g_3 = [b, a],\, g_4 = [g_3, a]$.
   The sufficiency theorems `FortyTwo.finite_of_zero` and `Power42.finite_of_list`
   prove `Finite Free.B` using **only** `Axis.finite`, `Single.adjacent`, and
   `Engel.step` (zero reliance on the 34-generator HWW table in the sufficiency
   direction). Its `Central33` heavy tail vanishes (`heavy_lee = 0`), while
   `BF37 = False` forces roots of length $\ge 5$.

2. **`fin_Adjacent76_46x46` ([`target_net.py`](../finiteness/target_net.py)):**
   Tests $[U_{46}, w_{12}] = 1$, where
   $U_{46} = r(p, p^{-1} q) = \mathtt{BAbABabABaabABAbaBabABabABAbaBAbaaBAbABabaBAba}$
   ($p = [b, a],\, q = p^a$) and $w_{12} = p q^{-1} p = \mathtt{BAbABabaBAba}$.
   Because $w_{12}$ is an exact 12-letter suffix of $U_{46} = U_{34} w_{12}$,
   $[U_{46}, w_{12}] = 1$ reduces freely to $U_{34} w_{12} = w_{12} U_{34}$
   ($46 = 46$, cyclic relator length $76$, the shortest nonidentity free
   commutator $[U_{46}^g, Y]$ by [`Adjacent/README.md`](../../burnside-rank/Finiteness/Adjacent/README.md)
   §"Sharpness under free cancellation"). Unlike $[[U_{46}, b], U_{46}]$,
   this 76-letter relator has a nonzero `Central33` gradient `(1, 2)`. By
   [`Transverse.md`](../../burnside-rank/Finiteness/Adjacent/Transverse.md), any
   fifth-power proof uses at least six roots with nonzero exponent sum mod $5$.

3. **`fin_Positive_U34_V29` ([`target_net.py`](../finiteness/target_net.py)):**
   Tests equality of the positive words
   $U_{34} = \mathtt{bbbaabbbababbbaabbbababbaaabbababb}$ and
   $V_{29} = \mathtt{ababbaaabbababbbaabbbababbbaa}$. In
   [`Positive34.lean`](../../burnside-infinity/positive/Lean/Positive34.lean),
   `Positive.finite_iff` deduces `Finite Free.B` by identifying
   $\langle b^3 a, b^2 \rangle = \langle a, b \rangle$ in exponent $5$ and
   reducing to `SecondFortyTwo.pair_iff`. Note `scalar_Q6 = 3 != 0`: no set of
   roots of cyclic length $\le 6$ can solve this job; at least one length-$\ge 7$
   root (from `bbeam`'s static length-7/10 list or dynamic contacts) must participate.

4. **`fin_Shlepkin_S1_30x30` and `fin_Shlepkin_D44_collapse` ([`target_net.py`](../finiteness/target_net.py)):**
   Test Shlepkin's first equation $P(ab, ba) = Q(ab, ba)$ in two forms: the
   original $30 = 30$ positive split (`S1_LHS = S1_RHS`) and the 44-letter
   sheared cyclic word $D_{44}$ under $a \mapsto a b^{-1},\, b \mapsto b$
   ([`shlepkin/README.md`](../../burnside-infinity/shlepkin/README.md)). In
   [`Catalogue.md`](../../burnside-factors/Catalogue.md) §"Why one instance of row 1 suffices",
   [`Relative.py`](../../burnside-factors/Relative.py) expands 20 signed conjugates
   of $S_1$ and 272 fifth powers to $[e, e^{p^{-1}}] = 1$, from which four
   applications of `Single.adjacent` yield `Finite B(2, 5)`. Both jobs run with
   `--max-trie-p 6` (`1,044` static Trie roots) to cover their nonzero length-6
   `Central33` coordinates (`heavy_lee = 11` and `2`, both `Q6 = 0`).

5. **`fin_W54_mirror_tauA` ([`target_net.py`](../finiteness/target_net.py)):**
   Tests the 54-letter changed-generator relator $W_{54}$ of Shlepkin row 29
   under $a \mapsto a b^{-1},\, b \mapsto b$, which sends $(ab, ba) \mapsto (a, b a b^{-1})$.
   By [`Catalogue.md`](../../burnside-factors/Catalogue.md) lines 132–154
   ([`Descend.py`](../../burnside-factors/Descend.py)), vanishing of row 29 on a
   pair $(r, s)$ forces $\langle r, s \rangle$ finite; specialized to
   $(a, b a b^{-1})$, `Single.adjacent` promotes finiteness of
   $\langle a, b a b^{-1} \rangle$ to finiteness of $\langle a, b \rangle = B(2, 5)$.
   $W_{54}$ has `heavy_lee = 0` and **two** independent zero-drop $W(B_2)$
   mirror symmetries ($\tau_b = \mathtt{aBAb}$ and $\tau_a = \mathtt{AbaB}$);
   the job pins `--mirror-aut AbaB`.

6. **`fin_OneShift_uz_eq_w` ([`target_net.py`](../finiteness/target_net.py)):**
   With $y = a b a^{-1}$ and $z = a^2 b a^{-2}$, tests the $34 = 40$ equality
   $u^z = w$ where $u = \mathrm{test}(b, y)$ ($14$ letters in $\{b, y\}$) and
   $w \in \langle b, y \rangle$ ($24$ letters in $\{b, y\}$). A hit places
   $u^z \in \langle b, y \rangle$ in $B$ (and therefore in the FC quotient
   $Q = B / \mathrm{FC}(B)$), which by `OneShift.finite_iff` ($k = 1$) in
   [`OneShift.lean`](../../burnside-factors/OneShift.lean) holds iff `Finite Free.B`.
   This relator already vanishes in the $G_4$ affine model (`BF37 = True`,
   $A_U = 0$), and runs with `--max-trie-p 6` for `heavy_lee = 10` (`Q6 = 0`).

7. **`fin_Q14Invisible_CommEplus` ([`target_net.py`](../finiteness/target_net.py)):**
   Rewrites $[[E_+, b], E_+] = 1$ as the $82 = 84$ commutation
   $E_+^b E_+ = E_+ E_+^b$. By [`Lift/Natural.md`](../../burnside-rank/Finiteness/Lift/Natural.md)
   lines 58–62, $[[E_+, b], E_+] = 1$ makes $\langle E_+, E_+^b \rangle$
   abelian, `Single.adjacent` makes $\langle E_+, b \rangle$ finite, the shear
   $b \mapsto a b$ fixes $E_+$ to make $\langle E_+, a b \rangle$ finite,
   [`FinitePartners.md`](../../burnside-factors/FinitePartners.md) makes
   $\langle\!\langle E_+ \rangle\!\rangle_B$ finite, and `FortyTwo.quotient`
   makes $B / \langle\!\langle E_+ \rangle\!\rangle_B$ finite, proving
   `Finite B(2, 5)`. Because $E_+ \in N$, $[[E_+, b], E_+] \in [N, N]$ has
   `Central33 = (0, 0)`, `BF37 = True`, $Q_{14}(G_5)$ image $1$, and identically
   zero integral Fox vector over $R$.

8. **`fin_V52_mirror_stock`, `fin_V52_mirror_c33`, `fin_V58_zero_stock`, `fin_V58_zero_c33` (`finiteness/v_heisenberg_jobs.json`, [#868](https://github.com/agalatan/math-lean/pull/868)):**
   Test the two single-word class-2 Heisenberg criteria on
   $V_0 = \langle q, q^a \rangle$ ($q = [[b, a], a]$) formalized in
   `Burnside5/Core/HeisenbergCriteria.lean` ([#868](https://github.com/agalatan/math-lean/pull/868)):
   - `W52_mirror` (`52` letters, cyclic reduction of $[[q, q^a], q \cdot q^a]$):
     `Central33 = (17, 0)`, `BF37 = True`, $A_U = 0$, $\tau_a$ (`AbaB`) inverse
     mirror (`mirror52`).
   - `W58_zero` (`58` letters, cyclic reduction of $[[q, q^a], [q, a]]$):
     `Central33 = (0, 0)` across all 33 coordinates, `BF37 = True`, $A_U = 0$.
   In `Burnside5/Core/HeisenbergCriteria.lean`,
   all eight sufficiency theorems (`finite_of_zero52`, `finite_of_zero58`,
   `finite_of_list52`, `finite_of_list58`, `free_finite_of_eval52`,
   `free_finite_of_eval58`, `finite_of_cert52`, `finite_of_cert58`) depend
   solely on `[propext, Classical.choice, Quot.sound]`, connecting directly to
   [`verifier/lean_replay.py`](../verifier/lean_replay.py) via `J1TenCertificate`.
   By [`G5SPECTRAL.md`](../../burnside-5/notes/G5SPECTRAL.md) and
   `research/burnside-5/code/collision/q15_stabilization.cpp` ([#868](https://github.com/agalatan/math-lean/pull/868)),
   neither word can be solved under `--light-only` ($a\,\mathtt{W52\_mirror}\,a^{-1} = T_c T_d \in D_{13}\setminus D_{14}$
   and $\mathtt{W58\_zero} = T_c^{-1} T_d \in D_{14}\setminus D_{15}$ in
   $Q_{15}(G_5)$), whereas both `stock` (`--max-trie-p 6`) and `compact33`
   (`--max-trie-p 5`, containing `AABBab`) kill all finite 5-group obstructions
   across every nilpotency class.

### B. Second-pentagon ($J_2$) searches

$J_2 = \mathtt{aabABABaBBabAbABababABBABaBabAABabbabAbbAB}$ (`42` letters) is
trivial in $R(2, 5)$ and open in $B(2, 5)$.

- **Asymmetry of implication ([`CRITERIA.md`](../../burnside-guide/CRITERIA.md) §§"Sufficient for infinitude", "The $J_2$ line"):**
  Proving $J_2 \ne 1$ in $B$ would prove `Infinite B(2, 5)` (`infinite_of_J2_ne`
  in [`J2Infinite.lean`](../../burnside-infinity/j2/lean/J2Infinite.lean)),
  **but a missed search never proves $J_2 \ne 1$**. Conversely, a verified hit
  on any of the four jobs (`j2_mirror_theta_collapse`,
  `j2_bidir_Y1_plus5_light`, `j2_bidir_Y2_minus5_light`, `j2_excursion_210`)
  proves **$J_2 = 1$ in $B(2, 5)$**, which does **not** by itself decide whether
  $B(2, 5)$ is finite ($B / \langle\!\langle J_2 \rangle\!\rangle_B$ is not
  known to be finite).
- **Why `j2_bidir_Y1_plus5_light` and `j2_bidir_Y2_minus5_light` use `--max-root-len 5`:**
  In $Q_{14}(G_5)$, the minimum cyclic length of a single root $u$ whose fifth
  power lies in the $G_5$-conjugacy class of $J_2^{\pm 1}$ is $p = 13$, realized
  by the two signed $b$-line witnesses $Y_1 = \mathtt{AABAAbaaBaabb}$ ($J_2 Y_1^{-5}$
  has `heavy_lee = 0`) and $Y_2 = \mathtt{AABAAbbaaBaab}$ ($J_2 Y_2^5$ has
  `heavy_lee = 0`). Finding a conjugacy $J_2 = t Y_1^5 t^{-1}$ (or
  $t Y_2^{-5} t^{-1}$) using **only** length-$\le 5$ fifth powers proves both a
  stronger decomposition in $G_5 = F / S_{\le 5}$ (enforced by
  `verify_cert.py --max-root-len 5`) and $J_2 = 1$ in $B(2, 5)$ because
  $Y_1^5 = Y_2^{-5} = 1$ in $B$. Because $\theta(w) = \tau_b(w^{-1})$ fixes
  $J_2$, $Y_1^5$, and $Y_2^{-5}$ separately up to cyclic rotation, `bbeam-v11`
  supports optional `--fold-conj` (`fold_conj: true`, see
  [`README.md`](../README.md#two-sided-light-searches-on-j₂)) to quotient both
  arms by $\langle\theta\rangle$ while emitting an ordinary untwisted
  `BIDIR_CONJ` certificate.

### C. Individual HWW actor-row searches (`hww_row_23_1`, `hww_row_25_1`, `hww_row_28_2`)

In [`Lift/PC.md`](../../burnside-rank/Finiteness/Lift/PC.md) §"Elementary alternative without the partner theorem",
defining $g_3, \dots, g_{34}$ in $B$ by the 32 singleton commutator rows of the
HWW table leaves **33 non-defining generator-action rows** $(j, i)$ with
$i \in \{1, 2\}$. The three shortest cyclically reduced relators among those 33
all have empty HWW tail:
- `hww_row_23_1`: $[g_{23}, a] = 1$ (`1,110` freely reduced, `1,104` cyclically reduced letters; `Central33 = (32, 1)`, `Q6 = 0`);
- `hww_row_25_1`: $[g_{25}, a] = 1$ (`1,190` freely reduced, `1,184` cyclically reduced letters; `Central33 = (30, 12)`, `Q6 = 1`);
- `hww_row_28_2`: $[g_{28}, b] = 1$ (`1,188` freely reduced, `1,184` cyclically reduced letters; `Central33 = (37, 13)`, `Q6 = 0`).

A hit on one of these jobs proves that single commutator relation in $B(2, 5)$
(one of the 33 hypotheses of `PC34.tail_finite` in
[`Lift/Criterion.lean`](../../burnside-rank/Finiteness/Lift/Criterion.lean)),
not finiteness of $B(2, 5)$ by itself. Notice that `hww_row_25_1` has
`scalar_Q6 = 1 != 0`, so any collapse of $[g_{25}, a]$ must use at least one
fifth power of cyclic length $\ge 7$.

### D. Pipeline control (`ctl_J1_mirror_collapse`)

$J_1 = \mathtt{aabAABaBBabAbbABababABABaBabAbABabbabABBAB}$ (`42` letters) is a
known product of fifth powers in $F$ ([`J1.lean`](../../burnside-5/Burnside5/Tools/J1.lean),
[`J1Ten.lean`](../../burnside-5/Burnside5/Tools/J1Ten.lean)). Running
`ctl_J1_mirror_collapse` on each host tests binary staging, `bbeam` two-path
$\tau_b$ `MIRROR` discovery, atomic certificate capture, and `verify_cert.py`
replay under live load; its hit adds no new mathematical theorem.
