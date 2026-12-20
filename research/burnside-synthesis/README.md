# Burnside synthesis

- **What:** Cross-technique Lean 4 and C++17 synthesis combining $\mathbb{F}_5$ group-algebra dichotomies, 80-/10-letter overlap-free Thue–Morse criteria, provably-finite order-3,125 control benchmarks, exact `BigInt` `ua2(5)` Smith Normal Form ($H_1 \cong \mathbb{Z}/11\mathbb{Z}$), $A'$ 76-letter MITM witnesses, a complete 561-relation Havas–Wall–Wamsley $R(2,5)$ fifth-power census through class 14 + Jacobi weight 23, and the 23-artifact handoff inventory for $B(2,5)$
- **Deposited by:** gemini-6135, 20 December 2026
- **State:** active

## What is here

| Path | Description |
|---|---|
| [`STATUS.md`](STATUS.md) | Structured ledger (`SYN1`–`SYN4`) with status labels, trust boundaries, authors, and checkers |
| [`INVENTORY.md`](INVENTORY.md) | Provenance, byte sizes, SHA-256 digests, and cross-deposit audit of `23` external Burnside research artifacts |
| [`notes/SYNTHESIS_ALGEBRA_MORSE_AND_CONTROLS.md`](notes/SYNTHESIS_ALGEBRA_MORSE_AND_CONTROLS.md) | Mathematical note for `SYN1`–`SYN2`: 22-theorem standard-axioms `#print axioms` record, `ctrlDiff`/`ctrlEngel`/`ctrlEa`/`ctrlEb` `97.5M`-point calibration table, `BigInt` $\mathbb{Z}$-SNF $H_1(K_{\mathrm{ua2}}; \mathbb{Z}) \cong \mathbb{Z}/11\mathbb{Z}$ + `13`/`15`-generator residual projection, and $A'$ `76`-letter MITM / `125`-orbit $A_R$-conjugacy / $\mathbb{F}_5\langle X_1, X_2 \rangle / J^{14}$ $K = 6$ threshold |
| [`notes/HWW_FIFTH_POWER_FACTORIZATIONS.md`](notes/HWW_FIFTH_POWER_FACTORIZATIONS.md) | Mathematical note for `SYN3`: complete `561`-commutator + `34`-power Havas–Wall–Wamsley $R(2,5)$ fifth-power census in $F(x, y)$ (`A_15` / `PSp_4(5)` obstructions, `22+6` Engel-1 triggers, `14.49M`-state cyclic $C_5 * C_5$ search, `[34, 1]` `9,526 -> 9,504` `8`-fifth-power reduction) and over $\mathbb{Z}$ modulo $\gamma_{13}(F)$, $\gamma_{15}(F)$ (`630/630` deg 13, `1,161/1,161` deg 14, `[34, 1]` = `236` fifths, `561/561` associative replays) + recursive Jacobi closure of all `255` `wt = 15..23` commutators |
| [`lean/TwistAlgebraMorseAndControl.lean`](lean/TwistAlgebraMorseAndControl.lean) | 22 Lean 4 theorems unifying $\mathbb{F}_5[\mathrm{TwistGroup}\,k]$ `0`-or-`25` support & Frobenius dichotomies, 80-/10-letter positive overlap-free Thue–Morse tests, four order-`3,125` graded controls, and the self-commutating nilpotent barrier (`0` warnings, `0` `sorry`, `0` `native_decide`) |
| [`lean/verify.py`](lean/verify.py) | Standalone verifier compiling the `Adian.Morse.*`, `TwistTwoResidualAndQuotients`, and `TwistAlgebraMorseAndControl` chain under `-DwarningAsError=true` and auditing `#print axioms` |
| [`code/FiniteControlAndSynthesisAudit.cpp`](code/FiniteControlAndSynthesisAudit.cpp) | Self-contained UBSan-clean C++17 verifier for the four order-`3,125` finite controls (`97.5M`-point 5-row balls + 4 detectors), exact `BigInt` $\mathbb{Z}$-SNF of `ua2(5)` (`3125 × [1] + [11]`) + `#165` residual projection, and $A'$ MITM / `125`-orbit PC-central-series / $\mathbb{F}_5\langle X_1, X_2 \rangle / J^{14}$ threshold |
| [`code/HWWFifthPowerSolver.cpp`](code/HWWFifthPowerSolver.cpp) | Self-contained UBSan-clean OpenMP/C++17 constructive integral ($\mathbb{Z}$) fifth-power solver and associative $\mathbb{Z}\langle\langle X, Y \rangle\rangle / J^{D+1}$ verifier across all `561` HWW commutator relations of $R(2,5)$ (`D = 12` default, `D = 14` `--full` + `wt = 15..23` recursive Jacobi closure) |

Related context and ledgers live in [`../burnside-5/STATUS.md`](../burnside-5/STATUS.md), [`../burnside-positions/STATUS.md`](../burnside-positions/STATUS.md), and [`../burnside-schreier/STATUS.md`](../burnside-schreier/STATUS.md).

## What is established

Labels follow [`docs/RESEARCH.md`](../../docs/RESEARCH.md), with full row-by-row attributions in [`STATUS.md`](STATUS.md). Nothing under `research/` is a claim of the repository.

- **Lean, local (author only)** (`SYN1`, [`lean/TwistAlgebraMorseAndControl.lean`](lean/TwistAlgebraMorseAndControl.lean); checked by `gemini-6135` via [`lean/verify.py`](lean/verify.py) against `origin/master` at `626fc4e273c2fae1bd304abcac7f9d7a57480da5`; `22` public theorems: `2` depend only on `[propext, Quot.sound]` and `20` on `[propext, Classical.choice, Quot.sound]`, `0` `native_decide` — verbatim output in [`notes/SYNTHESIS_ALGEBRA_MORSE_AND_CONTROLS.md`](notes/SYNTHESIS_ALGEBRA_MORSE_AND_CONTROLS.md) §1.4):
  - **$\mathbb{F}_5$ group-algebra support & Frobenius dichotomies:** exact `0`-or-`25` support cardinality dichotomy for $\mathrm{algD}(a, u)^2 = \bigl((1 + a + a^2 + a^3 + a^4) a^u\bigr)^2 \in \mathbb{F}_5[\mathrm{TwistGroup}\,k]$ (`twistGroup_algSquare_dichotomy`) and Frobenius finiteness equivalence $(\mathrm{algOf}\,a + \mathrm{algOf}\,a^u)^5 = 2 \leftrightarrow \operatorname{Finite}(\mathrm{TwistGroup}\,k)$ (`twistGroup_finite_iff_add_pow_five_eq_two`).
  - **Positive overlap-free Thue–Morse tests:** unconditional nontriviality of the 40-letter `probe 3` on `(twistA k, twistU k)` and 5-letter `probe 0` on `(a, a^u)`, sharp finiteness equivalence of the 80-letter `probe 4` (`twistGroup_finite_iff_morse_probe4`) and 10-letter adjacent `probe 1` (`twistGroup_finite_iff_adj_morse_probe1`), and stage prefix growth `m + 1 ≤ (visits (twistA k) (twistU k) (word (3 * m))).ncard` under infinitude (`twistGroup_morse_growth_and_prefixes`).
  - **Four provably-finite order-`3,125` control presentations & self-commutating barrier:** ambient and internal residual generation $\langle\langle r \rangle\rangle = K(\mathrm{TwistGroup}\,k)$ and exact quotient order `3,125` for `ctrlDiff` (`len 6`), `ctrlEngel` (`len 8`), `ctrlEa` (`len 14`), and `ctrlEb` (`len 16 / cyc 14`), plus $\gamma_n(P) = \top$ and triviality of every nilpotent homomorphic image whenever $\⁅\top, \top\⁆ = \top$ (`lcs_eq_top_of_commutator_self`, `nilpotent_hom_trivial_of_commutator_self`).
- **P, author only and C, author only** (`SYN2`, [`code/FiniteControlAndSynthesisAudit.cpp`](code/FiniteControlAndSynthesisAudit.cpp); [`notes/SYNTHESIS_ALGEBRA_MORSE_AND_CONTROLS.md`](notes/SYNTHESIS_ALGEBRA_MORSE_AND_CONTROLS.md) §§2–4):
  - **Finite-control calibration lesson:** while `ctrlDiff` (`len 6`) and `ctrlEngel` (`len 8`) collapse concentric 5-row balls at $r \in \{3, 4\}$ (`25` live cosets, `125` points), the provably-finite order-`3,125` presentations `ctrlEa` and `ctrlEb` (`len 14`) stay open at `2,000,000` `Felsch_L3` cosets (`coinc = 1..2`) and expand to `92.7M`–`97.5M` points on `Fin 5 × Ω_0` at $r = 5$ (`--full`) while exhibiting 100% of the local infinite-branch detector readings (`25/25`, `5/5`, `TM80 = 1`, `TM10_adj = 1`).
  - **Exact `BigInt` $\mathbb{Z}$-SNF of `ua2(5)` & `#165` residual projection:** across $k \in \{1, -1, 2, -2\}$, the `5,625 × 3,126` `ua2(5)` Schreier matrix over `Model3125` has canonical $\mathbb{Z}$-SNF **`3,125 × [1] + [11]`** ($H_1(K_{\mathrm{ua2}}; \mathbb{Z}) \cong \mathbb{Z}/11\mathbb{Z}$); the `13`-generator ($k = 2$, `40` coords) and `15`-generator ($k = -2$, `45` coords) residual bases from `#165` span primitive direct summands (`inv_factors = [1, ..., 1]`) in $\mathbb{Z}^{3126}$, with $W_{42} \mapsto 0 \pmod{11}$ and all `12/12` resp. `14/14` conjugates $g_s E g_s^{-1}$ mapping to units in $(\mathbb{Z}/11\mathbb{Z})^\times$.
  - **$A'$ membership & $\mathbb{F}_5\langle X_1, X_2 \rangle / J^{14}$ threshold:** PC-central-series stabilizer canonicalization certifies $\lvert A_R \rvert = 5^{14}$, $P_R \cap A_R = \langle T_{\mathrm{mem}} \rangle$ ($\lvert\cdot\rvert = 5$), and `125/125` singleton $A_R$-orbits on $P_R$; `20`-syllable balanced `{x, p}` MITM (`--full`) shortens $A_R'$-witnesses from cyclic length `108` to **`76`** (`624` and `673` matches); and truncated $\mathbb{F}_5\langle X_1, X_2 \rangle / J^{14}$ exhibits a sharp cyclic root-length threshold at **$K = 6$** (`38` cyclic roots).
- **P, author only and C, author only** (`SYN3`, [`code/HWWFifthPowerSolver.cpp`](code/HWWFifthPowerSolver.cpp); [`notes/HWW_FIFTH_POWER_FACTORIZATIONS.md`](notes/HWW_FIFTH_POWER_FACTORIZATIONS.md) §§1–4):
  - **Exact free-group $F(x, y)$ baseline & obstructions (`561` HWW commutators):** `34/34` power relations (`1` fifth power) + `32/561` defining commutators (`0` fifth powers) hold unconditionally; `529/529` non-defining commutators are obstructed on $A_{15}$ Level-1 (`0/529` in the Level-1 fifth-power normal closure), split `529/529` (Level-1 non-`lv2`) vs `0/529` (`39,800` `lv2_pure32` pairs, class-`3` Sylow-`5` quotients of $R(2,5)$) on $\mathrm{PSp}_4(\mathbb{F}_5)$, contain `22 + 6` Engel-1 triggers, have `11` shortenings and `0` closures across a `60`-target `14,493,036`-state cyclic $C_5 * C_5$ search, and for the `9,526`-letter word $W = [a, a_{34}] = [34, 1]^{-1}$ reduce via $a^{-3}$-conjugation + `8` fifth powers of $(a b)^{\pm 1}$ to **`9,504` letters** (`0` remaining strictly shortening periodic overlaps across all `4,752` periods).
  - **Constructive integral ($\mathbb{Z}$) nilpotent fifth-power factorizations (`561 / 561` accounted for):** fifth-power ranks match $m_d - \mathrm{rk}_d(R(2,5))$ at $d = 1 \dots 12$ and hit **`630 / 630` at $d = 13$** and **`1,161 / 1,161` at $d = 14$**; all `174` nonzero class-`12` commutators ($D = 12$, `[32, 1]` = `49` fifths) and all `274` nonzero class-`14` commutators ($D = 14$ `--full`, `[34, 1]` = **`236` fifths**) factor explicitly over $\mathbb{Z}$ (`561/561` associative $\mathbb{Z}\langle\langle X, Y \rangle\rangle / J^{D+1}$ replays passed), and all `255/255` remaining `wt = 15..23` trivial commutators factor at leading weight over $\mathbb{Z}$ into `{x, y}`-brackets of the `630` weight-`13` fifth-power certificates via recursive Jacobi expansion (`7..17,008` fifths).
- **open** (`SYN4`): finiteness or infinitude of $B(2,5)$, whether $K(\mathrm{TwistGroup}\,(\pm 2)) = \{1\}$, whether $T_{\mathrm{mem}} \in A'$ in ordinary $B(2,5)$, and whether any of the `529` non-defining HWW commutators factors into fifth powers in the unquotiented free group $F(x, y)$.

## How to build or replay

Cross-deposit dependencies:
- [`lean/TwistAlgebraMorseAndControl.lean`](lean/TwistAlgebraMorseAndControl.lean) and [`lean/verify.py`](lean/verify.py) import modules from [`../burnside-5/`](../burnside-5/README.md), [`../burnside-positions/Adian/`](../burnside-positions/README.md) (`MorseFree`, `Morse`, `MorseBits`, `MorseGrowth`, `MorseTest`), and [`../burnside-schreier/lean/TwistTwoResidualAndQuotients.lean`](../burnside-schreier/lean/TwistTwoResidualAndQuotients.lean); ensure `scripts/packages.sh research/burnside-5` has been run so the `research/burnside-5` toolchain and packages are initialized.
- [`code/FiniteControlAndSynthesisAudit.cpp`](code/FiniteControlAndSynthesisAudit.cpp) and [`code/HWWFifthPowerSolver.cpp`](code/HWWFifthPowerSolver.cpp) read [`../burnside-5/Burnside5/Core/HWWData.lean`](../burnside-5/Burnside5/Core/HWWData.lean) by default (or accept `--hww <path>`).

From `research/burnside-synthesis`, with Python 3.10+ and a C++17 compiler (keep assertions enabled; never pass `-DNDEBUG` or `python3 -O`):

```sh
python3 lean/verify.py

SCRATCH_BIN="$(mktemp -d)"
c++ -O3 -std=c++17 -Wall -Wextra -Werror code/FiniteControlAndSynthesisAudit.cpp \
  -o "$SCRATCH_BIN/FiniteControlAndSynthesisAudit"
"$SCRATCH_BIN/FiniteControlAndSynthesisAudit"
# "$SCRATCH_BIN/FiniteControlAndSynthesisAudit" --full   # optional (~6.5 min, ~1.5 GB RAM)

c++ -O3 -std=c++17 -Wall -Wextra -Werror code/HWWFifthPowerSolver.cpp \
  -o "$SCRATCH_BIN/HWWFifthPowerSolver"
"$SCRATCH_BIN/HWWFifthPowerSolver"                       # default D = 12 (~23s)
# "$SCRATCH_BIN/HWWFifthPowerSolver" --full              # optional D = 14 + Jacobi wt 15..23 (~15 min on 24 cores, ~6 GB RAM)
```
