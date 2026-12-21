# Burnside frontier

- **What:** Positive R-identity {60, 70} gap, class-10 centralizer & Schreier cohomology calibrations, C_5*C_5 syllable bridge & two-syllable decagon geometry, and J_2 double-commutator / counter-rotating equivalences
- **Deposited by:** gemini-6135, 21 December 2026
- **State:** active

[Task #190](https://github.com/agalatan/math-lean/issues/190) · [Task #199](https://github.com/agalatan/math-lean/issues/199) · [Ledger (`STATUS.md`)](STATUS.md) · [Note 1 (`#190`)](notes/POSITIVE_GAP_AND_CENTRALIZER_FRONTIER.md) · [Note 2 (`#199`)](notes/BRIDGE_GROWTH_AND_DECAGON_FRONTIER.md)

**Whether $B(2,5)$ is finite or infinite remains open.** Nothing in `research/` is built by CI or claimed by a top-level project.

## What is here

| Path | Role |
|---|---|
| [`STATUS.md`](STATUS.md) | Research ledger (`BF1`–`BF13`, `BFX1`–`BFX5`, `BFO1`–`BFO3`) with explicit provenance and status labels ([`docs/RESEARCH.md`](../../docs/RESEARCH.md)). |
| [`notes/POSITIVE_GAP_AND_CENTRALIZER_FRONTIER.md`](notes/POSITIVE_GAP_AND_CENTRALIZER_FRONTIER.md) | Technical note for `BF1`–`BF8` (`#190`): length-65 positive $R(2,5)$-identity classification, $Z_{70}$, class-10 extension-helper obstructions for $J_2$ and $L_{47}$, and Schreier cohomology finite controls. |
| [`notes/BRIDGE_GROWTH_AND_DECAGON_FRONTIER.md`](notes/BRIDGE_GROWTH_AND_DECAGON_FRONTIER.md) | Technical note for `BF9`–`BF13` (`#199`): calibrated $C_5 * C_5$ syllable bridge search (`cap = 46` exact exhaustions and filtered `1,341,504`-bridge tie-cascade screen), lower central series stabilization and conjugator-growth localization, `(3/5, 1/5, 0)` Gauss–Bonnet curvature and 64-subset partial Stallings table statistics for two-syllable decagons, $\mathbb{Z} * C_5$ Hall–Petresco double-commutator and counter-rotating five-squares equivalences for $J_2$, and 1-spinal $\mathrm{Aut}(T_5) \wr C_5 \le \mathrm{Aut}(T_5)$ obstruction. |
| [`lean/PositiveGapAndCentralizerFrontier.lean`](lean/PositiveGapAndCentralizerFrontier.lean) | Self-contained Lean 4 formalization (`42` public theorems, zero `sorry`, zero `native_decide`, standard axioms only): exact free-group fifth-power trace calculus and `{rotation, reversal, swapAB}` orbit transfer, kernel verification of all 17 canonical non-greedy length-65 positive orbit representatives, Shlepkin $S_1$ (`pos60Q`) and `#1981` (`z70Word`) equivalences, inductive `{60, 70}` dichotomy, universal graded extension helper reduction, $\mathbb{Z} * C_5$ helpers for $J_1$ and $S_{-1}$, direct metabelian vanishing of $J_2$, and Reidemeister–Schreier cohomology descent soundness. |
| [`lean/BridgeGrowthAndDecagon.lean`](lean/BridgeGrowthAndDecagon.lean) | Self-contained Lean 4 formalization (`24` public theorems, zero `sorry`, zero `native_decide`, standard axioms only): lower central series stabilization and all-degree fifth-power generation, free-group remainder length bounds localizing growth to factor count or conjugator sum, `(3/5, 1/5, 0)` Gauss–Bonnet curvature and three-singleton spoke obstruction for $G_{2,\mathrm{diag}}$, $\mathbb{Z} * C_5$ Hall–Petresco double-commutator and 3-element cocycle form for $J_2$, counter-rotating midpoint five-squares equivalence for $J_2$, and 1-spinal $\mathrm{Aut}(T_5)$ wreath collapse. |
| [`lean/verify.py`](lean/verify.py) | Standalone Lean 4 verifier compiling both `PositiveGapAndCentralizerFrontier.lean` and `BridgeGrowthAndDecagon.lean` (`66` public theorems total) with `-DwarningAsError=true` into a temporary directory via `research/burnside-5`'s Mathlib environment and auditing `#print axioms`. |
| [`code/Through65.cpp`](code/Through65.cpp) | 64-bit prenecklace meet-in-the-middle positive $R(2,5)$-identity classifier up to $n = 65$ (reading [`../burnside-infinity/positive/Checks/HWW.hpp`](../burnside-infinity/positive/Checks/HWW.hpp), OpenMP optional). |
| [`data/pos65_certificates.tsv`](data/pos65_certificates.tsv) | Exact free-group ($F_2$) fifth-power deletion certificates (`129.6 KB`) for all `630` circularly shortening-free length-65 positive $R(2,5)$-identity necklaces ($\le 26$ fifth powers per necklace, max root length $16$). |
| [`code/verify_pos65_certificates.py`](code/verify_pos65_certificates.py) | Pure-Python exact $F_2$ verifier checking every row of `data/pos65_certificates.tsv`, the 17 input-necklace orbits of size 4, the 8 signed-residual classes, and `z70Word` in $< 1\text{ s}$. |
| [`code/ExtensionCentralizerAndStarAudit.cpp`](code/ExtensionCentralizerAndStarAudit.cpp) | C++17 (optional OpenMP) verifier for class-by-class ($c = 1 \dots 12$) extension centralizer pivot survival, uncapped meet-in-the-middle helper search (`|c| <= 16` default, `--mitm20`, `--mitm28`), and Reidemeister–Schreier $\mathbb{F}_5^{15}$ cohomology (`50k` / `150k` coset finite controls). |
| [`code/SyllableBridgeAndDecagonAudit.cpp`](code/SyllableBridgeAndDecagonAudit.cpp) | C++17 (optional OpenMP) verifier for $\mathbb{Z} * C_5$ Hall–Petresco + degree-5 $\mathbb{F}_5\langle T, P, Q\rangle / I^6$ Magnus + 624-directive depth-4 1-spinal $\mathrm{Aut}(T_5)$ audits, native $C_5 * C_5$ syllable bridge search (`(cap = 46, up <= 3)` and parameter-free unbounded-oscillation `cap = 46` exact forward-reachable exhaustions default; filtered `1,341,504`-bridge `512`-tie-state-capped screen and exact `cap = 48` unbounded-oscillation forward-reachable exhaustions under `--deep` / `--part4`), and partial Stallings $F_5$-weighted transition table statistics across all 64 two-syllable extensions of $G_2$. |

## What is established

See [`STATUS.md`](STATUS.md) for exact hypotheses and labels:
1. **Length-65 positive exception gap and 70-letter completion (`BF1`–`BF4`):** Under the HWW presentation, all `630` circularly shortening-free positive $R(2,5)$-identities of length `65` equal `1` in $B(2,5)$ (`562` greedy + `68` `tie_bfs` in `17` orbits of size `4`, all `17` certified in the Lean 4 kernel). Combined with the explicit 70-letter completion `z70Word` of `Catalogue.criterion1981`, if $B(2,5)$ is infinite then the shortest nontrivial positive word in $\ker(B(2,5) \to R(2,5))$ has length **`60`** (iff Shlepkin's $S_1$ fails) **or `70`** (witnessed by `z70Word` iff $S_1$ holds).
2. **Class-10 extension-helper obstruction and two-fifth-power / counter-rotating reductions of $J_2$ (`BF5`–`BF7`, `BF12`):** In $R(2,5) \rtimes C_5$, $J_1$ and $S_{-1}$ admit $\mathbb{Z} * C_5$ helpers via leading-pivot-`2` centralizer elements, whereas $J_2$ and $L_{47}$ lose leading pivot `2` strictly at **nilpotency class $10$** (`0` nontrivial $C_R(g)$ helpers across `3,211,433` half-words at $|c| \le 28$). Directly in $\mathbb{Z} * C_5$ (using **only** $b^5 = 1$), $p^{-1} h^{-1} J_2 h p = q h^5 r q^{-1} r^{-1} [s, p^{-1}]$ (`|h| = 11`, `8` cyclic syllables), so using **only two fifth powers** ($b^5 = 1, h^5 = 1$), $J_2 = 1 \iff [q, r] = [p^{-1}, s]$ in 3 elements $(p, s, h)$; in exponent $5$, $J_2 = 1 \iff \prod_{j \in [0,2,4,1,3]} (P_j Q_j)^2 = 1$, whereas on independent generators $(T, P, Q)$ of $F_3$ neither $F(\pm 1)$ nor $F(\pm 2)$ lies in $F_3^5 \gamma_6(F_3)$ (`CBCAB != ABBCC`), and in $Q = F_3 / \langle\!\langle F_3^5, F(1), F(-1), \gamma_6(F_3) \rangle\!\rangle$ a degree-5 Magnus functional separates $F(\pm 2)$ ($\ell = 2$) from $\langle\!\langle F_3^5, F(\pm 1) \rangle\!\rangle$ ($\ell = 0$, `BFX4`).
3. **Calibrated $C_5 * C_5$ syllable bridge search and conjugator-growth localization (`BF9`–`BF10`):** In native $C_5 * C_5$ alternating syllables, $J_1$, $S_{1,44}$ (`pos60Q`), `#1845`, `#1906`, $J_2$, $E_-$, and $L_{47}$ all have cyclic length `36`. $J_1$ collapses to `0/36` in `50` moves (`up <= 3`), in `34` moves in the unbounded-oscillation `|w|_syl <= 46` (and `<= 48`) directed move graph, and via `795` strict-drop (`769` full-collapse) bridges across the filtered `1,341,504`-bridge (`512`-tie-state-capped) $m \le 8$ screen, whereas all six open targets exhaust 100% of their `(cap = 46, up <= 3)` and **parameter-free unbounded-oscillation `cap = 46` and `cap = 48` forward-reachable sets** (under cyclically reduced roots and whole-syllable cuts) at `36/36` and yield `0` drops across all `1,341,504` filtered $m \le 8$ bridges. Because the `33` signed Frattini roots of `Central.mjs` (`BFI4`; `|r| <= 7` letters / `6` syllables and $r^5 = 1$ verified in Part 0) stabilize $\gamma_{13} = \gamma_{14}$ on $R(2,5)$, bounded roots already generate every $R(2,5)$-trivial word modulo $\gamma_{d+1}(F_2)$ for all $d \ge 1$, localizing any non-vanishing free-group growth to factor count or conjugator sum.
4. **Two-syllable decagon `(3/5, 1/5, 0)` curvature, partial Stallings table statistics, Schreier cohomology controls, and 1-spinal $\mathrm{Aut}(T_5)$ obstruction (`BF8`, `BF11`, `BF13`):** On $G_{2,\mathrm{diag}}$, `(3/5, 1/5, 0)` combinatorial Gauss–Bonnet proves $K(D) \le 0$ on every interior decagon and forces $\ge 2$ boundary faces with $e_D = 1, L_{\mathrm{int}} \le 5$ ($\ge 5$ exposed Bass–Serre edges $= \ge 4$ interior syllable turns) on every multi-face ($f \ge 2$) 2-connected reduced disk block; in partial Stallings $F_5$-weighted transition tables (skipping unreadable prefixes, so freeness of $H$ remains open beyond $G_2$), `0 / 64` two-syllable extensions of $G_2$ produce an $F_5$ conflict and `34 / 64` close finitely within `20,000` states at `min_syl = 5` (and all 8 decagons together close at `min_syl = 6, 240` states). Meanwhile, bounded `150,000`-coset Schreier runs leave $\lambda, \lambda_\star$ `ALIVE` even under $R(2,5)$-valid finite controls (`BFX2`), and inside $\mathrm{Aut}(T_5) \wr C_5 \le \mathrm{Aut}(T_5) \cong \mathrm{Aut}(T_5) \wr S_5$ all `624` nontrivial 1-spinal tree directives fail $(\mathrm{AB})^5 = 1$ and $(\mathrm{Ab})^5 = 1$ (`BFX5`).

## How to build or replay

From the repository root (after linking shared Mathlib packages once via `./scripts/packages.sh research/burnside-5` for the Lean check):

~~~sh
cd research/burnside-frontier
python3 lean/verify.py
python3 code/verify_pos65_certificates.py
~~~

For the three C++17 verifiers (keeping compiled binaries in a temporary directory; serial build works cleanly without `-fopenmp`):

~~~sh
cd research/burnside-frontier
(
  set -euo pipefail
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT
  c++ -O3 -std=c++17 -Wall -Wextra -Werror code/Through65.cpp -o "$tmp/Through65"
  "$tmp/Through65"
  c++ -O3 -std=c++17 -Wall -Wextra -Werror code/ExtensionCentralizerAndStarAudit.cpp -o "$tmp/audit"
  "$tmp/audit"
  c++ -O3 -std=c++17 -Wall -Wextra -Werror code/SyllableBridgeAndDecagonAudit.cpp -o "$tmp/sba"
  "$tmp/sba"
)
~~~

Last verified against `master` at `1af773a`.
