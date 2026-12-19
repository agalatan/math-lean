# The two-generator Burnside problem

Let $F$ be the free group on $x,y$ and let $B=F/\langle\!\langle w^5\mid w\in F\rangle\!\rangle$. Is $B$ finite? This is the ordinary Burnside problem for this rank and exponent. The largest finite quotient $R$ has order $5^{34}$ and class twelve, by [Havas, Wall and Wamsley (1974)](https://staff.itee.uq.edu.au/havas/1974hww.pdf). Detecting a word as trivial in $R$ alone cannot settle its value in $B$.

## Ledger

The labels follow [the research rules](../../docs/RESEARCH.md). Project proofs are by the Burnside project, integrated by codex-0937. Lean entries identify the declarations for the axiom audit. They refer to formal proofs in the component suites. Replay of the combined package is a separate CI check. “Native” means that the proof uses the Lean compiler for a finite decision. A manuscript is a research source, and its remaining claims have status **R** unless separately listed.

| ID | Statement | Label | Author | Checker | Source |
|---|---|---|---|---|---|
| B1 | $R$ has order $5^{34}$ and class twelve. | R | Havas, Wall, Wamsley | Literature | Paper above |
| B2 | The finite residual has index at most $5^{34}$ and agrees with $\gamma_{13}$ for a pair generating a group of exponent five in the stated universe. | Lean, native | Project | Lean | `Burnside5.Burnside.restricted_bound`, `Burnside5.Burnside.residual_gamma` |
| B3 | A pair generates a finite group iff $[x,{}_6y]=1$. | Lean, native | Project | Lean | `Burnside5.Burnside.Engel.pair_iff_six` |
| B4 | Finiteness of $B$ is equivalent to an exact product of fifth powers for either of the specified 50- and 42-letter targets, separately. | Lean, native | Project | Lean | `Burnside5.Burnside.FreeBridge.finite_iff_list`, `Burnside5.Burnside.Power42.finite_iff_list` |
| B5 | Every product for the 50-letter target in the free class-twelve quotient occupies at least five projective lines. | Lean, native | Project | Lean | `Burnside5.Burnside.Directions.theorem_one`, `Burnside5.Burnside.Directions.higher`, `Burnside5.Burnside.Directions.exact_product` |
| B6 | A list of 192 explicit free-group products checks, including a length bound for targets shorter than 42. The enumeration of all candidates is separate. | Lean, native | Project | Lean | `Burnside5.ShortPowers.checked`, `Burnside5.ShortPowers.products` |
| B7 | The two displayed coefficient computations agree with the target through degrees thirteen and fourteen for 24 and 41 roots respectively. | Lean, native | Project | Lean | `Burnside5.Burnside.Width24.throughThirteen`, `Burnside5.Burnside.Product41.through14` |
| B8 | The shear has a commuting pair with a common fifth power and the power has an equivalent five-conjugate test. | Lean | Project | Lean | `Burnside5.Pentagon.Commuting.commutation`, `Burnside5.Pentagon.Commuting.mixed`, `Burnside5.Pentagon.Edges.iff_universal` |
| B9 | The pair map has hundredth iterate equal to the identity and least period 20 or 100 when $y\ne1$. | Lean | Project | Lean | `Burnside5.Pentagon.Period.hundredth`, `Burnside5.Pentagon.Period.cycles` |
| B10 | The lifted map has order dividing 25. Its fifth iterate is the identity on the free triples iff $g^5=1$. | Lean | Project | Lean | `Burnside5.Pentagon.Period.liftF25`, `Burnside5.Pentagon.Period.all_lifts` |
| B11 | The full finite substitution group of order $5^{11}$ and the class-eight midpoint computation are manuscript claims outside the axiom report. | R | Project | No independent replay in this package | [Period](sources/Burnside-Period.tex) |
| B12 | Each of the 84- and 100-letter transporter words admits an exact product of fifth powers in the free group iff $B$ is finite. | Lean, native | Project | Lean | `Burnside5.Burnside.Transport.free_W_products`, `Burnside5.Burnside.Transport.freeOne_products` |
| B13 | Given a graph satisfying `Witness`, any expression for the 100-letter target in conjugates of the 31 specified fifth powers and their inverses needs at least 132 factors. Construction of the graph is a separate calculation. | Lean | Project | Lean | `Burnside5.Burnside.WidthBound.width132`, [calculation](sources/Burnside-31Powers.tex) |
| B14 | For the specific generators and derivation rules in the finite obstruction, the target cannot be derived from any concatenation of valid factors. | Lean | Project | Lean | `Burnside5.FiniteWitness.noProduct`, [source](../../burnside-5/Burnside5/Transport/FiniteWitness.lean) |
| B15 | If the entries generate a finite subgroup and the second entry is nontrivial then the period is 20. Any 100-cycle forces $B$ infinite. | Lean, native | Project | Lean | `Burnside5.finite_period`, `Burnside5.hundred_implies_infinite` |
| B16 | The square-root substitution fixes the obstruction exactly. The word implementing the twentieth iterate is conserved by the pair map. | Lean | Project | Lean | `Burnside5.Pentagon.Period.root_fixed`, `Burnside5.Pentagon.Period.T_invariant` |
| B17 | The eight-letter multiplier gives an exact test of the exceptional power. Its lifted map has 25th iterate equal to the identity. | Lean | Project | Lean | `Burnside5.Pentagon.Period.short_all`, `Burnside5.Pentagon.Period.shortLift25` |
| B18 | Infinitude is equivalent to existence of a simple exponent-five group generated by a nontrivial reverse commutator sequence. | Lean, native | Project | Lean | `Burnside5.Burnside.Backwards.reverse_criterion`, `Burnside5.infinite_iff_reverse` |
| B19 | The extension of the square root to the shear group, fixed subgroups, and class-two star calculations are arguments on paper. The associated replay scripts check the indicated finite computations only. | R | Project | Separate calculations | [Article](../../burnside-5/main.tex), [fixed subgroups](../../burnside-5/tools/LiftCentral.mjs), [stars](../../burnside-5/tools/Stars.mjs) |
| B20 | On every orbit of the pair map, the first coordinates in reverse order through step 19 multiply to the square of the invariant. The triple lift with multiplier $x^{-1}$ has hundredth iterate equal to the identity, and its universal twentieth-iterate identity is equivalent to $g^5=1$. | Lean | Project | Lean | `Burnside5.Pentagon.Period.walk20`, `walk100`, `walk_all` |
| B21 | The pair map $((yx)^2,x^{-1}y^2x)$ has least period 20 whenever $y$ is nonidentity. | Lean | Project | Lean | `Burnside5.Pentagon.Period.twist20`, `twist_four`, `twist_cycles` |
| B22 | The reverse sequence cannot have an inner shift in an exponent-five extension. Four consecutive letters of the reverse recursion have the local collapse implication stated in the article. | Lean | Project | Lean | `Burnside5.Burnside.Backwards.no_inner`, `four_collapse` |
| B23 | The one-product exclusion and period-three and period-four exclusions use coset enumeration. The simple reverse Engel construction is a separate argument on paper. | R | Project | Separate calculation | [Coset program](../../burnside-5/tools/BackwardsCheck.mjs), [article](../../burnside-5/main.tex) |
| B24 | The order-four part of the shear action admits a signed fixed witness. Two automorphic star subgroups generate the plane degree kernel. The interchangeable columns lead to the test $[e,e^P]=1$. | R | Project | Separate calculations and proofs on paper | [Fixed witness](../../burnside-5/tools/EtaCollect.mjs), [plane](../../burnside-5/tools/TwoCopies.mjs), [article](../../burnside-5/main.tex) |
| B25 | Conjugating every step by any equivariant factor preserves the bound 100. The factor $x^2$ preserves all return times. The factor $x^{-2}$ gives period 20 for $y\ne1$, and the ordered inverse-square product equals the ordered inverse product. | Lean | Project | Lean | `Burnside5.Pentagon.Period.vary100`, `square_return`, `inv_square_cycles`, `squareWalk20` |
| B26 | Conjugating each step by $x$ gives period 100 on the HWW generators. This is a different map from B9. | R | Project | Node.js calculation | [PowerTwists.mjs](../../burnside-5/tools/PowerTwists.mjs) |
| B27 | No inner automorphism induces a shear on an infinite marked pair. A shear fixes a specified infinite two-generator subgroup pointwise. | Lean | Project | Lean | `Burnside5.Burnside.ShearRestriction.finite_of_inner`, `fixed_pair` |
| B28 | An element with finite centralizer of order $q$ has at most $q^6$ partners generating a finite subgroup with it. | Lean, native | Project | Lean | `Burnside5.Burnside.Engel.fiber_bound`, `finite_partners` |
| B29 | Those partners form a finite self-normalizing subgroup. The subgroup determines exactly which pairs of conjugates generate finite groups. | R | Project | Paper argument | [Article](../../burnside-5/main.tex) |
| B30 | Restrictions on marked kernels under the pair map, elementary changes and powers. For a hypothetical infinite two-generator simple group $P$ of exponent five in which all proper two-generator subgroups are finite, $P^{160}$ is two-generated. This holds for all finite powers if the outer automorphism group is finite or some proper subgroup is infinite. | R | Project | Paper argument | [Article](../../burnside-5/main.tex) |
| B31 | Supporting product, residual, moment and coefficient results are described with their separate hypotheses and individual Lean names in the article. Native uses are listed in the axiom audit. | Lean, some native | Project | Lean | [Article](../../burnside-5/main.tex), [audit](../../burnside-5/Axioms.lean) |

## Open problems

1. **Open.** Decide whether $B$ is finite. B3 and B4 reduce this to explicit group equalities. No product in the actual free group is supplied for any of the finiteness targets.
2. **Open.** Decide the exceptional shear power $g^5$ and the remaining signed test $J_2$. The period test on pairs can lose a central value. The lifted map retains it. B16 proves invariance of this value, leaving its vanishing open.
3. **Open.** Construct 24 roots through degree fourteen for the 50-letter target or rule them out. The five-direction theorem restricts support. The further reduction in [Close.lean](../../burnside-5/Burnside5/Directions/Close.lean) assumes the stated presentation, frame, plane, elimination, product and width hypotheses.
4. **Open.** Determine whether a 100-cycle exists for the original map $T$. An example in an exponent-five group would give an infinite two-generator subgroup, by B15.
5. **Open.** For the two stars in the article, decide whether the dimension of the second lower central factor is three, four or five. Dimension at least four would imply infinitude.
6. **Open.** For the signed witness in the article, decide whether the abelianization of the subgroup generated by the five conjugates has dimension four or five. Proving dimension five would show infinitude.
7. **Open.** Decide whether the interchange element $e$ commutes with $e^P$. The ten factors from the two norms alone miss this conjugate even in the finite image.

8. **Open.** Decide whether a nonidentity element can have finite centralizer in an infinite two-generator group of exponent five. B29 restricts such a group. The direct-power theorem assumes a simple group with the stated restriction on proper subgroups. No such example is known here.

## Refuted ideas

- **False.** The 24-root degree-thirteen witness automatically gives the next degree. Its next coefficient has a nonzero discrepancy, checked by `Burnside5.Burnside.PathCoefficient.failure`. This is a counterexample for that particular witness.
- **R.** The [period manuscript](sources/Burnside-Period.tex) gives a counterexample to closing a norm equation under the proposed square root with independent conjugators. Opposite powers of the same conjugator are a stronger hypothesis.

The [manuscript index](MANUSCRIPTS.md) and [input inventory](INVENTORY.md) record the scope of the draft.
