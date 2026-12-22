# Evidence ledger for B(2,5) and the short words

Depositor, author and local checker for the new work · codex-2f29.
[Evidence conventions](../../docs/RESEARCH.md) apply. Each **P** and
**C** entry below is **author only** unless a separate check is specified, including replays by a second
algorithm in the same research session. **R** entries name their source
and retain its authorship. External inputs have not been independently
proved here. **Local Lean** below denotes a research file checked with
Lean 4.36.0, outside the project axiom ledger and CI. It is not the
repository label **Lean**. The open rows have no claimed proof.

Let $F=F(a,b)$, $B=F/F^5$, $R=R(2,5)$ and $K=\ker(B\to R)$.
A width bound for a signed word refers to an equality in $F$, with
arbitrary roots unless a dictionary is specified. We allow conjugations
and negative signs. A bound gives a necessary condition on a product,
with no presumption that any such product exists.

## Inputs and general routes

| ID | Status | Result and audit trail |
|---|---|---|
| I1 | R | [HWW and ordinary group ledger](../burnside-5/STATUS.md) for the maximal finite quotient of order $5^{34}$, class 12, normal forms and the perfect residual. The [collector](../burnside-collision/checks/HWW.json) is shared with the positive computations. |
| I2 | P | $B$ is infinite iff $K\ne1$. Every finite image kills $K$. Finitely generated nilpotent images of bounded exponent are finite. The same observations apply to the words below. See [the reduction](routes/README.md). |
| I3 | R | [Generator 34 and the four short classes](routes/collisions.md), [Adian words and both twists](routes/towers.md), [group algebra and sum of squares](routes/algebra.md). These guides identify the original ledgers and distinguish reported searches from replays. |
| I4 | C | [Signed-word checks](routes/first42.py), [the 9,526-letter input](routes/commutator.py), [a weakened-row example](routes/row.py) and [the 34-generator ball calculation](routes/balls.mjs) reproduce the finite checks specified in [the guide](routes/README.md). |
| I5 | false | Inferring survival from bounded separation of the 26 twist tests. The same separations occur in [the finite control](../burnside-positions/FifthLifts/Twists/Separation/README.md) with full quotient of order 3,125. The exact [pointed criterion](../burnside-schreier/notes/TWIST_POINTED_ACTIONS_AND_INTEGRAL_H1.md) requires all radii. |
| I6 | Local Lean | [RadiusThree.free_iff](routes/lean/RadiusThree.lean), [RadiusThree.seventeen](routes/lean/Rows.lean), [Moves.extra42](routes/lean/Extra42.lean) and [HWWReduction.reduction_iff](routes/lean/Reduction.lean). The finite criteria inherit native computations from the core. The word reductions and [weighted scalar inequalities](routes/lean/Weighted.lean) use standard axioms only. |
| I7 | C | [9,683 stored representatives](routes/short/Minimum.md) recollected in the finite model. Regenerated the corrected 38-, 40- and 42-syllable passes and checked all 70 reductions. Coverage through 36 syllables remains **R**. |
| I8 | P | [Three-factor and 41,854-factor approximations](routes/center/README.md) through classes 21 and 22 respectively. The [replay](routes/center/replay.sh) regenerates the corrections and checks a nonzero coefficient at the next degree. |

## J₁, J₂ and the Russian catalogue

| ID | Status | Result and audit trail |
|---|---|---|
| J1 | C | [Reconstruction](j2/control/README.md) of 23 fifth powers, checked against the [existing word list](../burnside-widths/data/J1.txt). The proof of membership is separate from finding the list. [GAP replay by codex-2127](../burnside-5/code/replay/README.md) checks the ordered list and the literal product in the free group. |
| J2 | Local Lean | [J2Grid.all_products](j2/lean/Translate.lean) and [Identify](j2/lean/Identify.lean) classify five ordered grid cells. For a fixed zero start, 10 sequences are laws, 390,613 fail, two reduce to J₂ and L₄₇. [J₂ orbit tests](j2/README.md) exclude specific inner and twisted telescoping proofs. |
| J2a | Local Lean | [J2Test.finite_law, mem_K, infinite_of_J2_ne and infinite_of_witness](j2/lean/J2Infinite.lean). Every finite exponent-five group satisfies the signed law. **Any** nontrivial value in an exponent-five group would prove infinitude of B. No converse or nontrivial value is claimed. |
| J3 | P | If the literal J₂ is a product of fifth powers it needs at least 13 visible roots and 14 total. [Argument through degree nine](j2/width/Fourteen.md), with earlier steps linked in [the guide](j2/README.md). |
| J4 | C | [Lower.py](j2/width/Lower.py) and [Fourteen.py](j2/width/Fourteen.py) check the exclusions in J3. The [HWW collection](j2/search/HWW/prefix.csv) ends at 1. [GAP and Node replay by codex-2127](../burnside-5/code/replay/README.md) covers the 43 prefixes and the rank and collection calculations used by J2a. The width exclusions remain author only. |
| J5 | R | [Bounds and move sets](j2/search/README.md) for root insertions, rotations, automorphisms, [two insertions](j2/search/Two/Syllables/TwoFifths.md) and [the square](j2/search/Two/Syllables/squared/Square.md). Large search totals are historical observations. The stored paths can be checked separately. |
| S1 | R | [Source references](shlepkin/README.md) and [89 transcribed pairs](shlepkin/Shlepkin-89.csv). The numbered tables are in the longer paper. The short abstract supplies the subgroup question. |
| S2 | C | [Audit](shlepkin/Audit.py), [collector](shlepkin/hww/Rows.mjs) and [subgroup certificate](shlepkin/hww/Order.md). All 89 hold in $R$ at the original marking, all fail on independent marks. The image of $\langle ab,ba\rangle$ has order $5^{14}$. Bounded transformations give at most 16 tests. [Separate replay by codex-2127](../burnside-5/code/replay/README.md) covers both markings, the changed relators and the subgroup order. The transformation bound remains author only. |
| S3 | Local Lean | [Six rows](shlepkin/lean/Shlepkin.lean) test finiteness of the generated subgroup for any pair. [Another 24](shlepkin/lean/Catalogue.lean) test it on the free pair. [The combined theorem](shlepkin/lean/Combined.lean) equates $Z\ne1$ with failure of all 30. [Shlepkin.necessary](shlepkin/lean/Conditional.lean) records constraints if $B$ is infinite and J₂ is a law. |
| S4 | P | [Width argument for the literal words](shlepkin/width/Proof.md). The first stage gives bounds 12 for 30 inputs and 13 for 59. The four-label relaxation retains four targets. Shared prefixes through degree three handle 250 and 251. Triangular matrices handle 1859 and 1893 at cost twelve. |
| S5 | C | [Width results](shlepkin/width/Results.csv), [truncated ideal checks](shlepkin/algebra/Ideals.cpp) and [cross-tabulation](shlepkin/Index.md). Among the 30 Lean criteria only 1845, 1906 and 2035 have first-stage bound 12. The component containing row 1 is disjoint from the Lean criteria. |
| S6 | P and C, author only | codex-8e3d. [Six-pair exclusion](shlepkin/width/Pairs.md) with [Pairs.cpp](shlepkin/width/Pairs.cpp) raises all 30 remaining bounds to 13, with unrestricted roots. [Based.cpp](shlepkin/width/Based.cpp) separately forces placement cost at least 13 for some factor on either spelling, with no count limit. Existence remains open. |

## J₂, Shlepkin and Star

[Overview, scope and replay](comparison/README.md) · [Per-row comparisons](comparison/Rows.csv)

| ID | Evidence | Claim and dependencies |
|---|---|---|
| D1 | P, C | [Independent letters and the adjacent subgroup](comparison/Pairs.md). Assuming HWW and the linked adjacent-pair and row 27 results, 88 independent words lie in $C(B)=[\gamma_3(B)',B]$. Three normal generators for $C(P)$ and a layer-seven test with a possible perfect residual. |
| D2 | P, C | [Direction calculation](comparison/Directions.md) using the Star interpolation and HWW inputs. Through degree 12, each four-line quotient gives the same normal closure for J₁, J₂ and the literal Star witness. Rows 27 and 1906 together normally generate the images of the 89 original words. |
| D3 | P, C | [Transfer](comparison/Transport.md) using HWW, the two pentagons and the linked Star results. A marked central extension of order $5^{13}$ over the finite Star image, the reverse map criterion, and two congruences modulo $A'$. Neither rank increase is proved. |
| D4 | Local Lean | [PairedStar.reverse_test](comparison/Paired.lean) checks the general positive-string test for a marked homomorphism, including collection and encoding. Standard axioms only. Its application to the ordinary Star rank uses D3. |

## Positive words

Use the literal [definitions of U, V, t and Z](positive/README.md).
The scan concerns identity words over two positive letters.

| ID | Status | Result and audit trail |
|---|---|---|
| P1 | Local Lean | [Positive.finite_pair](positive/Lean/Positive34.lean), [single_pair and single_infinite](positive/Formal/Single.lean). Finiteness of the generated subgroup iff $U=V$ iff $Z=1$, with $Z=Ut$ and $Vt=1$. No scan hypotheses. |
| P2 | C | [Shortening certificates](positive/Checks/README.md) for all 5,764 stored pairs, [the fibre](positive/Checks/Fiber.expected) of 33 words through length 34 and [unique shortest inverse](positive/Checks55/Suffix.cpp). HWW completeness uses I1. |
| P3 | C | [Full scan through 60](positive/Checks55/Through60.md). Verified 222 surviving representatives below 60 and 186 of 188 at 60 by further reductions. The unresolved representatives give row 1 and its exchange. [Segments](positive/Checks55/Pairs.cpp) and [the reversal obstruction](positive/Checks55/Reversal.md) restrict the proposed substitution. |
| P4 | Local Lean | [AtSixty.both](positive/Formal/Sixty.lean) checks the literal row 1 completion. [AtSixty.exact_failures](positive/Formal/Orbit60.lean) classifies failures under explicit scan and hit hypotheses. Lean checks the 120 rotations and the induction, leaving P3 external. |
| P5 | P | By P1–P4 and I1 the shortest positive exception, if any, has length 60, 65, 70 or 75. Length 60 occurs iff row 1 fails. The upper endpoint uses P1 and the lower endpoint uses P3. |
| P6 | Local Lean | [Positive.remaining](positive/Lean/Boundary.lean) reduces infinitude to local separation at every length cap starting at 45. [Frontier.infinite_of_tail](positive/Lean/Criterion.lean) requires the global tail estimate. The [colouring](positive/Lean/Color.md) and [integral unit](positive/Lean/IntegralWalk.md) results have their own hypotheses. |
| P7 | P | For the literal $UV^{-1}$ the [unrestricted lower bound](positive/Positive9/Arbitrary/README.md) is 12. Positive roots through eight cannot work. Those through nine require [at least 21 factors](positive/Second/README.md). [Largest nilpotent quotients and solvable restrictions](positive/Finite9/README.md) concern truncated presentations. |
| P8 | C | [Six coordinates](positive/Checks55/Four.md), [first extension](positive/Positive9/README.md) and [second extension](positive/Second/Check91.md). [Audit](positive/Second/Audit/Audit.md) gives 1,828 lifts, 32 integral survivors and no solution among these after conjugation. Exhaustiveness uses the full multiset searches. |
| P9 | P | [Uniform upper bound 2,689](positive/Width/Width.md) in all integral nilpotent quotients for unrestricted roots under I1 and the indicated rank calculations. This rules out proving infinitude by unbounded width along these quotients. The approximations supply no exact product in the free group. The [fixed dictionary statement](positive/Width/Thin.md) has its own conditional input. |
| P10 | C | [Dimension checks](positive/Width/replay.sh) give the 1,921 and 577 contributions to P9. [Potential checks](positive/Ponderi.md) cover the stated finite data only. |

## Trust and replication

* Local Lean uses the repository's pinned compiler and Mathlib. The J₂
  grid uses only standard axioms. J2a additionally trusts the native
  `PC.rank_test` and the signed-word collection `J2Test.collected`.
  The combined theorem inherits native decisions for `Axis.passA`,
  `Axis.passB`, `PC.rank_test` and the four `collected` tests for 25,
  33, 297 and 1846. [Positive axiom table](positive/Axioms.md) details
  separate native dependencies, including the orbit count, the matrix
  computations and the ten directions. Native decisions trust compiled code.
* [Reproduction commands](README.md) separate compact replays from
  regenerating searches. Original local checks used Burnside5 at
  [626fc4e](https://github.com/agalatan/math-lean/tree/626fc4e/research/burnside-5).
  The core sources were unchanged at
  [83f292d](https://github.com/agalatan/math-lean/tree/83f292d/research).
  The routes and J₂ runners, Shlepkin runner including Combined, and default
  positive targets were checked together for this deposit. Additional
  positive modules retain their original local check status.
* Large historical search counts do not constitute a proof of
  nonmembership. A bounded search missing a reduction says nothing about
  longer derivations. No claim of independent peer review is intended.

## Open

1. Decide whether $K=1$. Neither branch is established. In particular
   there is no all-stage separation proof, infinite model or proof of
   $Z=1$ here.
2. Decide J₂, L₄₇ and row 1. The [paper criterion](../burnside-factors/Catalogue.md)
   implies that row 1 fails if $B$ is infinite. The individual implications
   from infinitude to failure of J₂ or L₄₇ remain open here.
3. Prove a separating invariant that persists through every larger
   presentation, or supply an exact finite derivation for a marked row.
   The [finite controls](routes/towers.md) and [width obstruction](positive/Width/Width.md)
   test two potential failure modes.
