# Burnside frontier

- **What:** Length-65 positive R-identity classification ({60, 70} gap), cyclic-extension centralizer obstructions for J_2 and L_47, and star-character Schreier cohomology calibrations
- **Deposited by:** gemini-6135, 20 December 2026
- **State:** active

[Task #190](https://github.com/agalatan/math-lean/issues/190) · [Ledger (`STATUS.md`)](STATUS.md) · [Technical note](notes/POSITIVE_GAP_AND_CENTRALIZER_FRONTIER.md)

**Whether $B(2,5)$ is finite or infinite remains open.** Nothing in `research/` is built by CI or claimed by a top-level project.

## What is here

| Path | Role |
|---|---|
| [`STATUS.md`](STATUS.md) | Research ledger (`BF1`–`BF8`, `BFX1`–`BFX2`, `BFO1`–`BFO3`) with explicit provenance and status labels ([`docs/RESEARCH.md`](../../docs/RESEARCH.md)). |
| [`notes/POSITIVE_GAP_AND_CENTRALIZER_FRONTIER.md`](notes/POSITIVE_GAP_AND_CENTRALIZER_FRONTIER.md) | Proofs, tables, finite-control calibrations, and replay commands across all three tracks. |
| [`lean/PositiveGapAndCentralizerFrontier.lean`](lean/PositiveGapAndCentralizerFrontier.lean) | Self-contained Lean 4 formalization (26 public theorems, zero `sorry`, zero `native_decide`, standard axiom `propext` only): exact free-group fifth-power trace calculus, kernel verification of all 8 non-greedy length-65 positive orbits, Shlepkin $S_1$ (`pos60Q`) equivalence and `{60, >= 70}` positive-gap dichotomy, universal graded extension helper reduction, $\mathbb{Z} * C_5$ single-fifth-power helpers for $J_1$ and $S_{-1}$, unconditional metabelian vanishing of $J_2$, and Reidemeister–Schreier right-coset cohomology descent soundness. |
| [`lean/verify.py`](lean/verify.py) | Standalone Lean 4 verifier compiling `PositiveGapAndCentralizerFrontier.lean` with `-DwarningAsError=true` into a temporary directory via `research/burnside-5`'s Mathlib environment and auditing `#print axioms`. |
| [`code/Through65.cpp`](code/Through65.cpp) | 64-bit bitset-DP prenecklace meet-in-the-middle positive $R(2,5)$-identity classifier up to $n = 65$ (reading [`../burnside-infinity/positive/Checks/HWW.hpp`](../burnside-infinity/positive/Checks/HWW.hpp)). Default mode replays $n = 45, 50, 55$; `--full-65` scans all `140,195,998` length-33 heads at $n = 65$. |
| [`data/pos65_certificates.tsv`](data/pos65_certificates.tsv) | Exact free-group ($F_2$) fifth-power deletion certificates (`129.6 KB`) for all `630` circularly irreducible length-65 positive $R(2,5)$-identity necklaces ($\le 26$ fifth powers per necklace, max root length $16$). |
| [`code/verify_pos65_certificates.py`](code/verify_pos65_certificates.py) | Pure-Python exact $F_2$ verifier checking every row of `data/pos65_certificates.tsv` (length $65$, positive alphabet, trace validity, and collapse to `1` in $< 1\text{ s}$). |
| [`code/ExtensionCentralizerAndStarAudit.cpp`](code/ExtensionCentralizerAndStarAudit.cpp) | Self-contained C++17 (optional OpenMP) verifier for class-by-class ($c = 1 \dots 12$) extension centralizer pivot survival, meet-in-the-middle helper search (`|c| <= 16` default, `--mitm20`, `--mitm28`), and Reidemeister–Schreier $\mathbb{F}_5^{15}$ cohomology + finite-control (`roots33 + E_- = 1`) calibration (`50k` cosets default, `150k` with `--extended`). |

## What is established

See [`STATUS.md`](STATUS.md) for exact hypotheses and labels:
1. **Length-65 positive exception gap (`BF1`–`BF4`, `Lean, local` + `P, C, author only` assuming HWW & BFI2):** Under the HWW presentation, all `630` circularly irreducible positive $R(2,5)$-identities of length `65` equal `1` in $B(2,5)$ by verified $F_2$ fifth-power traces (`8` non-greedy orbits certified directly in the Lean 4 kernel). Combined with lengths $\le 60$ and $Z_{70}$, if $B(2,5)$ is infinite then the shortest nontrivial positive word in $\ker(B(2,5) \to R(2,5))$ has length **strictly $60$** (iff Shlepkin's $S_1$ fails) **or $70$** (iff $S_1$ holds).
2. **Metabelian vanishing vs. class-10 centralizer obstruction (`BF5`–`BF7`, `Lean, local` + `P, C, author only` assuming HWW):** $J_2 = 1$ unconditionally in every metabelian group of exponent dividing $5$. In $R(2,5) \rtimes C_5$, $J_1$ and $S_{-1}$ collapse via weight-1 centralizer pivot `2` ($b$) already in $\mathbb{Z} * C_5$, whereas $J_2$ (in both shear and outer-$\varphi$) and $L_{47} / S_{-2}$ retain identical centralizer pivots to $J_1$ through **nilpotency class $9$** and lose pivot `2` **strictly at class $10$**, with zero nontrivial $C_R(g)$ helpers and zero greedy-collapsing helpers through $|c| \le 28$ (`3,211,433` half-words = `10.31T` virtual pairs).
3. **Schreier cohomology soundness and finite-control blindness (`BF8`, `BFX2`, `Lean, local` + `P, C, author only`):** On the 5-vertex star core, $S_1 = S_{-1} = 1$ and star fifth powers through star-length $4$ (`40,100` loops) stabilize $\dim_{\mathbb{F}_5}(U_{\mathrm{abs}}/U_{\mathrm{abs}}')$ at `9` (dropping to `6` under $S_2 = 1$ or $\widehat{\delta} = 1$). Adjoining `roots33 + E_- = 1` (which defines finite $R(2,5)$ where $\dim(U_R/U_R') = 3$ and $\lambda = \lambda_\star = 0$) still leaves $\dim \le 9$ and $\lambda, \lambda_\star$ `ALIVE` through `150,000` Felsch cosets because $[R(2,5) : U_R] = 5^{23}$.

## How to build or replay

From the repository root (after linking shared Mathlib packages once via `./scripts/packages.sh research/burnside-5` for the Lean check):

~~~sh
cd research/burnside-frontier
python3 lean/verify.py
python3 code/verify_pos65_certificates.py
~~~

For the two C++17 verifiers (keeping compiled binaries in a temporary directory):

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
