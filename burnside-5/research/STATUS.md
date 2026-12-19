# The two-generator Burnside problem

Let $F$ be the free group on $x,y$ and let $B=F/\langle\!\langle w^5\mid w\in F\rangle\!\rangle$. Is $B$ finite? This is the ordinary Burnside problem for this rank and exponent. The largest finite quotient $R$ has order $5^{34}$ and class twelve, by [Havas, Wall and Wamsley (1974)](https://staff.itee.uq.edu.au/havas/1974hww.pdf). Detecting a word as trivial in $R$ alone cannot settle its value in $B$.

## Ledger

The labels follow [the research rules](../../docs/RESEARCH.md). Project proofs are by the Burnside project, integrated by codex-0937. Lean entries identify the declarations for the axiom audit. They refer to formal proofs in the component suites. Replay of the combined package is a separate CI check. “Native” means that the proof uses the Lean compiler for a finite decision. A manuscript is a research source, and its remaining claims have status **R** unless separately listed.

| ID | Statement | Label | Author | Checker | Source |
|---|---|---|---|---|---|
| B1 | $R$ has order $5^{34}$ and class twelve. | R | Havas, Wall, Wamsley | Literature | Paper above |
| B2 | The finite residual has index at most $5^{34}$ and agrees with $\gamma_{13}$ for a pair generating a group of exponent five in the stated universe. | Lean, native | Project | Lean | `Burnside.restricted_bound`, `Burnside.residual_gamma` |
| B3 | A pair generates a finite group iff $[x,{}_6y]=1$. | Lean, native | Project | Lean | `Burnside.Engel.pair_iff_six` |
| B4 | Finiteness of $B$ is equivalent to an exact product of fifth powers for either of the specified 50- and 42-letter targets, separately. | Lean, native | Project | Lean | `Burnside.FreeBridge.finite_iff_list`, `Burnside.Power42.finite_iff_list` |
| B5 | Every product for the 50-letter target in the free class-twelve quotient occupies at least five projective lines. | Lean, native | Project | Lean | `Burnside.Directions.theorem_one`, `Burnside.Directions.higher`, `Burnside.Directions.exact_product` |
| B6 | A list of 192 explicit free-group products checks, including a length bound for targets shorter than 42. The enumeration of all candidates is separate. | Lean, native | Project | Lean | `ShortPowers.checked`, `ShortPowers.products` |
| B7 | The two displayed coefficient computations agree with the target through degrees thirteen and fourteen for 24 and 41 roots respectively. | Lean, native | Project | Lean | `Burnside.Width24.throughThirteen`, `Burnside.Product41.through14` |
| B8 | The shear has a commuting pair with a common fifth power and the power has an equivalent five-conjugate test. | Lean | Project | Lean | `Pentagon.Commuting.commutation`, `Pentagon.Commuting.mixed`, `Pentagon.Edges.iff_universal` |
| B9 | The pair map has hundredth iterate equal to the identity and least period 20 or 100 when $y\ne1$. | Lean | Project | Lean | `Pentagon.Period.hundredth`, `Pentagon.Period.cycles` |
| B10 | The lifted map has order dividing 25. Its fifth iterate is the identity on the free triples iff $g^5=1$. | Lean | Project | Lean | `Pentagon.Period.liftF25`, `Pentagon.Period.all_lifts` |
| B11 | The finite substitution group of order $5^{11}$ and the class-eight midpoint computation are manuscript claims outside the axiom report. | R | Project | No independent replay in this package | [Period](sources/Burnside-Period.tex) |
| B12 | Each of the 84- and 100-letter transporter words admits an exact product of fifth powers in the free group iff $B$ is finite. | Lean, native | Project | Lean | `Burnside.Transport.free_W_products`, `Burnside.Transport.freeOne_products` |
| B13 | Given a graph satisfying `Witness`, any expression for the 100-letter target in conjugates of the 31 specified fifth powers and their inverses needs at least 132 factors. Construction of the graph is a separate calculation. | Lean | Project | Lean | `Burnside.WidthBound.width132`, [calculation](sources/Burnside-31Powers.tex) |
| B14 | For the specific generators and derivation rules in the finite obstruction, the target cannot be derived from any concatenation of valid factors. | Lean | Project | Lean | `FiniteWitness.noProduct`, [source](../Burnside5/Transport/FiniteWitness.lean) |

## Open problems

1. **Open.** Decide whether $B$ is finite. B3 and B4 reduce this to explicit group equalities. No product in the actual free group is supplied for any of the finiteness targets.
2. **Open.** Decide the exceptional shear power $g^5$ and the remaining signed test $J_2$. The period test on pairs can lose a central obstruction. The lifted map retains it.
3. **Open.** Construct 24 roots through degree fourteen for the 50-letter target or rule them out. The five-direction theorem restricts support. The further reduction in [Close.lean](../Burnside5/Directions/Close.lean) assumes the stated presentation, frame, plane, elimination, product and width hypotheses.
4. **Open.** Determine whether a 100-cycle exists. An example in an exponent-five group would give an infinite two-generator subgroup, using the finite-case argument in the period manuscript.

## Refuted ideas

- **False.** The 24-root degree-thirteen witness automatically gives the next degree. Its next coefficient has a nonzero discrepancy, checked by `Burnside.PathCoefficient.failure`. This is a counterexample for that particular witness.
- **R.** The [period manuscript](sources/Burnside-Period.tex) gives a counterexample to closing a norm equation under the proposed square root with independent conjugators. Opposite powers of the same conjugator are a stronger hypothesis.

The [manuscript index](MANUSCRIPTS.md) and [input inventory](INVENTORY.md) record the scope of the draft.
