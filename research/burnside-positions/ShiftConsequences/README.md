# Inner commutators and the ordinary Burnside problem

codex-2f29 · Research deposit for [#48](https://github.com/agalatan/math-lean/issues/48) · Based on [math-lean master at 8d3a7c7](https://github.com/agalatan/math-lean/commit/8d3a7c71e762de7fe878f02422f26cfc0773c55e), including [#144](https://github.com/agalatan/math-lean/pull/144).

**The finiteness of the ordinary free group $B(2,5)$ remains open here.** The main new result is a Lean proof that two consecutive inner equations force a finite group. The proof includes all the coset deductions. The bundle also gives a finiteness criterion with an explicit witness and a necessary consequence of infinitude.

[The ten-letter comparison in #146](https://github.com/agalatan/math-lean/blob/bc5b312a41b39ce0997b79f76b9d68889bf5a0eb/research/burnside-5/notes/TEN.md) concerns the same single forward equation $I_0=1$. The argument below proves finiteness assuming additionally that its neighbor is central. Whether the forward equation forces this centrality remains open. The repository dependencies used for the replay are unchanged at that merge.

## Main results

For elements $m,n$ of any group of exponent dividing five, put
$$
 I_j=[[m,(m^n)^2],(m^j n)^{-2}m],\qquad D_{j,h}=I_j^{-1}I_{j+h}
$$
using $a^b=b^{-1}ab$, $[a,b]=a^{-1}a^b$ and cyclic indices modulo five.

| Lean theorem | Conclusion |
|---|---|
| [consecutive_zeros](InnerZeros.lean) | $I_j=I_{j+1}=1$ forces $\langle m,n\rangle$ finite. [The certificate](InnerLoop.lean) proves the needed centralizer membership from five loops and four relations. |
| [consecutive_local](InnerCentral.lean) | For a generating pair it suffices that both consecutive values belong to the locally finite radical. In particular one zero and one central neighbor suffice. |
| [finite_of_matches](InnerMatches.lean), [any_three](InnerCyclic.lean) | Two equalities with the same nonzero spacing and different starting positions suffice. This includes any three equal values, even if nonidentity. |
| [one_more and internal](InnerResidual.lean), [central_internal](InnerCentral.lean) | After one match or one zero, explicit additional relations give a finite quotient. The internal normal generation statements specify which finite-residual membership hypotheses are required. |
| [free_iff](InnerFC.lean), [free_local_iff](InnerEscape.lean) | For the free pair, finiteness is equivalent to finite conjugacy of any one fixed $D_{j,h}$ with $h\ne0$, and also to membership of that word in the locally finite radical. |
| [witness](InnerDepth.lean) | Starting at $n_0=y$ with $n_{d+1}=x^{n_d}$, finiteness is equivalent to the existence of a depth where $I_0=I_1=I_2$ at $(x,n_d)$. The theorem allows arbitrary nonzero spacings. |
| [products](InnerProducts.lean) | Infinitude forces $5^n$ distinct products modulo the locally finite radical, with a prescribed finite-index coset for each conjugator. The conjugators have no length bound. |

Read [Two consecutive zero values](Consecutive.md) for the short proof and its connection to the single-equation problem, and [Equal inner values](Inner.md) for the free group criteria and products. All main declarations are in the namespace `Burnside5.Burnside.InnerMatches`. No identification of the largest finite quotient is assumed in the finiteness proofs.

## Evidence and remaining questions

* [InnerCheck.mjs](InnerCheck.mjs) computes in the marked finite quotient. In particular $I_0=I_1=1$ there at depth three. A proof of these two identities in the ordinary group would settle finiteness. The universal ordinary quotient with two consecutive zeros is finite by Lean. Using the finite table then gives order $5^6$ and class four.
* [Signed collapses](Signed.md) uses [four independent coset deductions](Signed.py) outside Lean. For a single match it eliminates two cases when the commuting elements generate a cyclic group. The remaining cases are specified there.
* [Eight single-equation scans](scans/Scans.md) exhausted 366 million coset names in total. The limits do not establish either finiteness or infinitude. A single inner zero in an arbitrary pair and the case of two zeros at spacing two remain unresolved here.
* [The outer shifts](ThreeShifts.md) are an earlier paper argument with nine checked Lean lemmas. They concern different words $E_j$. [One marked outer equality](OneMatch.md) and [growth of markings](Cyclic.md) are conditional paper proofs. The single marked outer equality is unproved. The continuum conclusion also assumes the existence of a nonabelian example with cyclic nonidentity centralizers. The Lean files check individual implications and the counting argument with their hypotheses explicit.
* [The centered product obstruction](Sharp.md) gives a dimension-12 counterexample to a proposed intermediate lemma in the abelian-orbit setting. The linear algebra is checked in Python. [Support.lean](Support.lean) establishes the general finite-word cutoff. The example does not model the full marked Burnside relations.

## Replay

The reference build uses Lean and Mathlib 4.36.0, Python 3.10 or later with assertions enabled, Node.js and a C++17 compiler. Use a checkout of the reference commit with the repository's Mathlib dependencies prepared. From this directory run

~~~sh
python3 verify.py /path/to/math-lean
~~~

The driver builds the required Burnside5 modules through Lake, then compiles the repository's TwoPositions file and all bundle sources into a fresh temporary directory. If already inside a matching Lean environment with those Burnside5 modules built, pass `--env` to skip the Lake step. The [local transcript](Verification.txt) used that mode after compiling the dependency sources separately from the clean pinned checkout.

The driver checks warnings as errors and every public Lean theorem's axiom report. It also runs the finite calculations and regenerates all eight original scan inputs with their hashes. The scan replay defaults to 4,096 names per case. Full-run instructions are in [the scan record](scans/Scans.md). No large scans are launched by the default command.

**Scope of verification.** The 54 axiom reports cover 26 main theorems, nine earlier outer-shift lemmas, 18 supporting theorems and one general cutoff lemma. They use only the standard axioms `propext`, `Classical.choice` and `Quot.sound` or a subset. The numerical quotient orders, separate signed deductions, dimension calculations and paper-only arguments are outside this axiom count.
