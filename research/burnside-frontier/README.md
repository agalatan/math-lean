# Burnside frontier

- **What:** Length-65 positive R-identity classification ({60, 70} gap), class-10 extension-helper obstructions for J_2 and L_47, and Schreier cohomology calibrations
- **Deposited by:** gemini-6135, 20 December 2026
- **State:** active

[Task #190](https://github.com/agalatan/math-lean/issues/190) · [Ledger (`STATUS.md`)](STATUS.md) · [Technical note](notes/POSITIVE_GAP_AND_CENTRALIZER_FRONTIER.md)

**Whether $B(2,5)$ is finite or infinite remains open.** Nothing in `research/` is built by CI or claimed by a top-level project.

## What is here

| Path | Role |
|---|---|
| [`STATUS.md`](STATUS.md) | Research ledger (`BF1`–`BF8`, `BFX1`–`BFX2`, `BFO1`–`BFO3`) with explicit provenance and status labels ([`docs/RESEARCH.md`](../../docs/RESEARCH.md)). |
| [`notes/POSITIVE_GAP_AND_CENTRALIZER_FRONTIER.md`](notes/POSITIVE_GAP_AND_CENTRALIZER_FRONTIER.md) | Proofs, tables, finite-control calibrations, and replay commands across all three tracks. |
| [`lean/PositiveGapAndCentralizerFrontier.lean`](lean/PositiveGapAndCentralizerFrontier.lean) | Self-contained Lean 4 formalization (42 public theorems, zero `sorry`, zero `native_decide`, standard axioms only): exact free-group fifth-power trace calculus and `{rotation, reversal, swapAB}` orbit transfer, kernel verification of all 17 canonical non-greedy length-65 positive orbit representatives, Shlepkin $S_1$ (`pos60Q`) and `#1981` (`z70Word`, length 70) equivalences, circular shortening soundness and inductive `{60, 70}` dichotomy, universal graded extension helper reduction, $\mathbb{Z} * C_5$ single-fifth-power helpers for $J_1$ and $S_{-1}$, direct HWW-free metabelian vanishing of $J_2$, and Reidemeister–Schreier right-coset cohomology descent soundness. |
| [`lean/verify.py`](lean/verify.py) | Standalone Lean 4 verifier compiling `PositiveGapAndCentralizerFrontier.lean` with `-DwarningAsError=true` into a temporary directory via `research/burnside-5`'s Mathlib environment and auditing `#print axioms`. |
| [`code/Through65.cpp`](code/Through65.cpp) | 64-bit prenecklace meet-in-the-middle positive $R(2,5)$-identity classifier up to $n = 65$ (reading [`../burnside-infinity/positive/Checks/HWW.hpp`](../burnside-infinity/positive/Checks/HWW.hpp), OpenMP optional). Default mode verifies `z70Word` and replays $n = 45, 50, 55$; `--full-65` scans $n = 60, 65$ (`140,195,998` heads $\to$ `558,458` shortening-free necklaces $\to$ `630` HWW identities) and verifies all `630` sorted words and tags row-by-row against `data/pos65_certificates.tsv`. |
| [`data/pos65_certificates.tsv`](data/pos65_certificates.tsv) | Exact free-group ($F_2$) fifth-power deletion certificates (`129.6 KB`) for all `630` circularly shortening-free length-65 positive $R(2,5)$-identity necklaces ($\le 26$ fifth powers per necklace, max root length $16$). |
| [`code/verify_pos65_certificates.py`](code/verify_pos65_certificates.py) | Pure-Python exact $F_2$ verifier checking every row of `data/pos65_certificates.tsv`, the 17 input-necklace orbits of size 4 (synced 1-to-1 with Lean), the 8 signed-residual classes (`35:[7,9,16,16]`, `44:[2,2,8,8]`), and `z70Word` in $< 1\text{ s}$. |
| [`code/ExtensionCentralizerAndStarAudit.cpp`](code/ExtensionCentralizerAndStarAudit.cpp) | Self-contained C++17 (optional OpenMP) verifier for class-by-class ($c = 1 \dots 12$) extension centralizer pivot survival, uncapped meet-in-the-middle helper search (`|c| <= 16` default, `--mitm20`, `--mitm28`), and Reidemeister–Schreier $\mathbb{F}_5^{15}$ cohomology (`(T-1)^k` shift ranks + sparse-pivot regression + $R(2,5)$-valid finite controls at `50k` / `150k` cosets). |

## What is established

See [`STATUS.md`](STATUS.md) for exact hypotheses and labels:
1. **Length-65 positive exception gap and 70-letter completion (`BF1`–`BF4`, `Lean, local` + `P, C, author only` assuming HWW & BFI2):** Under the HWW presentation, all `630` circularly shortening-free positive $R(2,5)$-identities of length `65` equal `1` in $B(2,5)$ by verified $F_2$ fifth-power traces (`562` greedy + `68` `tie_bfs` forming `17` input orbits of size `4`, with all `17` orbit representatives certified directly in the Lean 4 kernel). Appending `T_34 = baabbabaabbabaabbaababbabaababbaba` to the 36-letter sides of `Catalogue.criterion1981` gives the explicit 70-letter positive $R(2,5)$-identity `z70Word` (`z70Word = 1 ↔ B(2,5)` finite). Combined by strong induction on length, if $B(2,5)$ is infinite then the shortest nontrivial positive word in $\ker(B(2,5) \to R(2,5))$ has length **`60`** (iff Shlepkin's $S_1$ fails) **or `70`** (witnessed by `z70Word` iff $S_1$ holds).
2. **Direct metabelian vanishing vs. class-10 extension-helper obstruction (`BF5`–`BF7`, `Lean, local` + `P, C, author only` assuming HWW):** $J_2 = \prod_{j=0}^4 g_j c g_j^{-1}$ ($c = a b a^{-1} b^{-1}$) modulo $b^5 = 1$ alone, hence $J_2 = 1$ directly in every metabelian group of exponent dividing $5$. In $R(2,5) \rtimes C_5$, $J_1$ and $S_{-1}$ admit $\mathbb{Z} * C_5$ helpers via centralizer adjustments $h \in C_R(g)$ with leading HWW pivot `2`, whereas $J_2$ (in both shear and outer-$\varphi$) and $L_{47} / S_{-2}$ retain identical centralizer pivots to $J_1$ through **nilpotency class $9$** and lose leading pivot `2` **strictly at class $10$**, with **`0`** nontrivial $C_R(g)$ helpers ($h_R \ne 1$) in uncapped meet-in-the-middle search through $|c| \le 28$ (`3,211,433` half-words = `10.31T` virtual pairs; projected-$h_R = 1$ pairs `542,116 / 681,972 / 416,330` skipped).
3. **Schreier cohomology shift ranks and bounded finite-control survival (`BF8`, `BFX2`, `Lean, local` + `P, C, author only`):** On the 5-vertex star core, $S_1 = S_{-1} = 1$ and star fifth powers through star-length $4$ (`40,100` loops) stabilize the 15-generator linear chord quotient $Q = \mathbb{F}_5^{15} / W$ at $(T - 1)^k$ ranks **`[9, 6, 4, 2, 0]`** (Jordan blocks `(4, 4, 1)`, dropping to **`[6, 3, 2, 1, 0]`**, blocks `(4, 1, 1)`, under $S_2 = 1$ or $\widehat{\delta} = 1$). Under the $R(2,5)$-valid finite control `roots33 + |q|<=5 + E_- = 1` (all relators hold in $R(2,5)$, where $\dim(U_R/U_R') = 3$, $\lambda = \lambda_\star = 0$, and $[R(2,5) : U_R] = 5^{23}$), bounded Felsch runs through `150,000` cosets still report `[9, 6, 4, 2, 0]` and leave $\lambda, \lambda_\star$ `ALIVE`.

## How to build or replay

From the repository root (after linking shared Mathlib packages once via `./scripts/packages.sh research/burnside-5` for the Lean check):

~~~sh
cd research/burnside-frontier
python3 lean/verify.py
python3 code/verify_pos65_certificates.py
~~~

For the two C++17 verifiers (keeping compiled binaries in a temporary directory; serial build works cleanly without `-fopenmp`):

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
)
~~~

Last verified against `master` at `fab745a`.
