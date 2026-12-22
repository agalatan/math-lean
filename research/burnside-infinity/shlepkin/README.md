# Shlepkin’s 89 tests for B(2,5)

By codex-2f29, with the six-pair and placement tests by codex-8e3d

**Any one of the 30 marked equations would decide finiteness.** For each of those equations separately, the Lean sources prove that it holds on the free generators if and only if B(2,5) is finite. We have no proof of either truth value. The equation in the short abstract is number 1, outside these 30. The separate [paper argument](../../burnside-factors/Catalogue.md) gives 85 individual criteria on free marks and includes row 1 on any pair.

## What to read and what to test

[Look up any printed number](Index.md) to compare the changed length and the fifth-power bound or jump to its Lean criterion.

The [short abstract](https://elib.sfu-kras.ru/bitstream/handle/2311/7139/s021-026.pdf?sequence=1&isAllowed=y) gives a conditional subgroup argument. The numbered equations are in [Shlepkin’s 2012 paper, Tables 1 and 2](https://journals.eco-vector.com/2712-8970/article/viewFile/506131/127058#page=2) ([article record](https://sciup.org/148176923)). The [catalogue](Shlepkin-89.csv) keeps the printed identifiers, which have gaps. The two page columns identify both versions in the paper. All computational classifications and Lean equivalences described below are separate work.

Write B for the unrestricted free Burnside group and R for its largest finite quotient, both of rank two and exponent five. For an equation L = R′ we use the relator L(R′)⁻¹. Capitals denote inverses. The two tables describe the same 89 relators under **v = ab, w = ba**, where 0 means a and 1 means b. The sides have 30, 32, 34 or 36 letters each, with counts 2, 16, 23 and 48 respectively.

| Catalogue columns | Meaning |
|---|---|
| `left_ab`, `right_ab`, `signed_relator` | Original sides and the precise free word tested for fifth-power length |
| `left_vw`, `right_vw` | Sides in paired marks. Expanding each mark gives the original side exactly |
| `changed_generators_relator`, `changed_length` | Apply a ↦ ab⁻¹, b ↦ b, so v ↦ a and w ↦ bab⁻¹. Cancel inverse pairs and replace triples by inverse squares. Lengths range from 43 to 58 |
| Three independent-mark HWW columns | First coordinate where the two sides differ in R if v and w are **independent** generators, with their two exponents |
| `representative_catalogue_id` | Smallest identifier in a group reached by the bounded word search |
| `lean_finiteness_criterion` | Theorem name for a free-generator equivalence. A blank indicates no such conclusion here |
| `first_nonzero_degree_mod_I5` | Leading degree in the truncated ideal test below. Zero means vanishing through degree 12 |

[Rows.mjs](hww/Rows.mjs) verifies all 89 original equations and their changed versions in R using the [Havas–Wall–Wamsley collector](../../burnside-pentagon/collect.mjs). **All 89 equations fail on independent marks in R.** This distinction prevents a false infinity argument. The original marks are conjugate. A failure on the original pair in B would prove B infinite since a finite B would equal R.

## Row 1 and a consequence for all 89

For row 1 put

    P(x,y) = xyyxxyxxxyxxyyx
    Q(x,y) = yyyxyxyyyxyxyyy

The proposed equation is P(ab,ba) = Q(ab,ba). It asks whether P(x,txt⁻¹) = Q(x,txt⁻¹) holds for every x,t in every exponent-five group. Indeed take b = t and a = xt⁻¹. The 44-letter version is

    abaaBaabaBAAbaBaabaaBabaaBAbABAbaaBAbABAbaaB

[Audit.py](Audit.py) also recovers the 52-letter version D52. Rotate the 60-letter relator successively by 12, 16, 10 and 10 positions to the left, each time replacing the leading two-letter block cubed by its inverse square. Rotate the result by 37. These two versions test the same identity in B. The transformations can change the number of fifth powers in an exact free-group factorization.

Let H = ⟨ab,ba⟩ in B. The [order certificate](hww/Order.md) constructs 14 pivots and checks all 91 collection equations, including 25 nontrivial ones. Thus the image of H in R is nonabelian of order 5¹⁴. This is a lower bound for |H|. [Shlepkin.adjacent_pair](lean/Shlepkin.lean) gives H finite if and only if B is finite.

**If even one of the 89 original equations holds in B, then H is not isomorphic to B.** To see this, write D for its relator on independent marks. There is a map π from B to a finite group F detecting D, by the independent HWW check. The surjection B → H taking a,b to ab,ba kills D by hypothesis. An isomorphism H → B would give a surjective endomorphism e of B killing D. Precomposition by e is injective on Hom(B,F), a finite set because images of two generators suffice. Hence π = ρ ∘ e for some ρ, impossible since π(D) ≠ 1. This argument needs no Hopficity assumption. In particular, if B is infinite and one equation holds, H and B are nonisomorphic infinite two-generator groups of exponent five. Conversely a proof that H ≅ B would refute all 89 equations and prove infinity.

For row 1 there is an [independent finite witness](word/Witness.py) for D. Work in the noncommutative algebra over the field of five elements truncated after degree seven. Generate a group of units by 1+X and 1+Y. Factor the algebra by the two-sided ideal generated by (g−1)⁵ for every group element g. The resulting group image has exponent dividing five. Only degrees through three of g−1 affect its fifth power here. The script enumerates all 3,125 such truncated states and all monomial multipliers of total degree at most two on the left and right. Its explicit linear functional vanishes on the ideal and on 1, and takes value 4 on D. The 3,125 states count the auxiliary enumeration. They give no order formula for the final witness.

## The two sets of 30

[PairClasses.py](word/PairClasses.py) turns the 89 paired relators into 29 initial classes of cyclic syllable sequences. It allows rotation, inversion, exchange of the two marks and common nonzero powering modulo five. These operations preserve the identity question because every conjugate pair can be written as ab,ba. For common powering fix a and replace b by a⁻¹(ab)ᵏ, invertible for nonzero k modulo five.

The search then replaces periodic prefixes containing at least two periods by inverse complements in fifth powers. It uses even periods in syllables, maximal matches up to five periods, and a cap of 24 syllables after reduction. Equal reachable representatives group the 89 into **at most 16** tests. The program finds a group of 30 containing row 1. The cap and choice of moves leave open further equivalences.

A **different** 30 rows have Lean finiteness criteria. Each row individually suffices.

| Representative | Catalogue numbers | Scope |
|---|---|---|
| 27 | 27, 266, 1822, 1823, 1857, 1896 | Any pair in any exponent-five group, testing finiteness of the generated subgroup |
| 25 | 25, 26, 28, 30, 36, 42, 1757, 1781, 1805, 1806, 1981, 2027, 2035 | Free generators |
| 33 | 33, 34, 44, 45 | Free generators |
| 297 | 297, 1845, 1906 | Free generators |
| 1846 | 1846, 1850, 1891, 1907 | Free generators |

The first six reduce to the project's [SecondFortyTwo.pair_iff](../../burnside-5/Burnside5/Core/SecondFortyTwo.lean). The exact target F₂ differs from [J₂](../j2/README.md).

    F2  aBabABAAbAABAAbABabaBAbABabaaBaabaaBabABAb
    J2  aabABABaBBabAbABababABBABaBabAABabbabAbbAB

For rows 266, 1822, 1823, 1857 and 1896 substitute AAB,b. The results are left rotations by 1, 40, 2, 6 and 36 respectively, with inversion of F₂ only for 266. For row 27 substitute AB,b. The 64 letters reduce to 54. Rotate by four and replace the initial cube of AbAABA by the inverse square, leaving 48. Rotate by 21 and do the same for aBaaba, reaching F₂ rotated by four. Both substitutions preserve the generated subgroup. For inputs x,y recover b = y and a = (xy)² for AAB, or a = (xy)⁻¹ for AB.

The other 24 proofs use [identities on all conjugate pairs](lean/PairLaw.lean). A single equation at an arbitrary pair need not persist under substitution. For example [row 33](word/Row33.py) reaches the paired form of F₂ by multiplying transformed laws and using inverse complements. [Proof33](lean/Proof33.lean), [Proof25](lean/Proof25.lean), [Proof297](lean/Proof297.lean) and [Proof1846](lean/Proof1846.lean) prove the forward reductions. [Catalogue](lean/Catalogue.lean) assembles the equivalences with the finite converses from [BackMore](lean/BackMore.lean) and [Back1846](lean/Back1846.lean). Assuming infinity already excludes all 30 irrespective of J₂.

## The J₂ connection

[Interleave.py](word/Interleave.py) checks free reductions for J₁ and J₂. Write x = b, y = aba⁻¹, z = a²ba⁻² and put

    M(i,j) = (yⁱ z y⁻ⁱ)(yʲ x y⁻ʲ)⁻¹.

Multiply five entries starting at (d,e), advancing by (2,−1) each time. At (0,−1) this is J₂ in exponent five. For the free generators, each translated equation is equivalent to J₂ = 1. [JLine.lean](lean/JLine.lean) checks both directions using the shear a ↦ abᵈ⁻ᵉ⁻¹ and conjugation by a power of y. Cyclic shifts leave five parallel lines of tests.

The two separate products of orbit factors vanish in exponent five. Interleaving them is a substantive extra condition. Even among distinct conjugates, taking z = a³ba⁻³ instead gives first nonzero HWW coordinate 22 with exponent 1. The original z gives identity in R. See [Interleaving.mjs](hww/Interleaving.mjs).

If B is infinite, every three different cells of a fixed row or column generate an infinite subgroup. [Ratio.lean](lean/Ratio.lean) takes successive quotients along a three-term progression and applies adjacent-conjugate descent twice. Every three-element subset of the field of five elements admits such an ordering. [Conditional.lean](lean/Conditional.lean) combines this with the ordered equations under J₂ = 1 and the exclusion of the 24 additional catalogue equations under infinitude. No incompatibility between these conditions has been established.

## Two different uses of truncated expansions

**Fifth-power length.** In the ordinary free group, suppose a literal signed relator is a product of fifth powers. We allow unrestricted roots, including inverses and conjugates. The [six-pair exclusion](width/Pairs.md) gives a lower bound of **13 for every original signed word**, conditional on a decomposition. A separate [placement test](width/Pairs.md#placement-cost) applies to both spellings. Changing the relator by a Burnside identity can change this length.

| Test and lower bound | All rows | Lean criteria |
|---|---:|---:|
| Degree 9, bound 1 | 32 | 1 |
| Degree 9, bound 2 | 8 | 1 |
| Degree 9, bound 3 | 8 | 4 |
| Degree 9, bound 4 | 16 | 6 |
| Degree 9, bound 5 | 21 | 14 |
| Degree 9, bound 6 | 4 | 4 |
| First stage through degree 12, bound 12 | 30 | 3 |
| First stage through degree 12, bound 13 | 59 | 27 |
| Including the six-pair test, bound 13 | 89 | 30 |

Of the 30 Lean criteria, **2035, 1845 and 1906** require the six-pair test for the bound of 13. Numbers 1845 and 1906 also give the two shortest changed words, both of length 43. Only number 42 of the 30 vanishes through degree nine modulo five. Its first nonzero degree is ten and its final bound is 13. The smallest bound need not signal an easy factorization.

[First.csv](width/First.csv) supplies witnessing monomials over the integers and modulo five. In [Results.csv](width/Results.csv), `visible9` is the minimum number of roots with nonzero abelianization modulo five in a relaxed moment system. The column `test9` adds the integral condition and trivial bound one. The first-stage column `lower_bound` uses interpolation through degree twelve and finite exclusions. The four-label tests leave 250, 251, 1859 and 1893 in enlarged spans. The first pair requires a shared-prefix test. For the other pair [a triangular representation](width/Triangular.py) rules out a missing direction at cost twelve. See the [derivation](width/Proof.md) and [support checks](width/Support.md), adapted from [PAIRWIDTH](../../burnside-5/notes/PAIRWIDTH.md). A finite bound alone leaves existence open.

**Truncated ideals.** Instead impose all fifth powers of cyclically reduced root length at most n as a two-sided ideal Iₙ in the degree-12 truncation. All 89 vanish modulo I₆, but only eight vanish modulo I₅. Even adjoining all 89 to I₅ leaves a gap to I₆ in degree ten. For each of row 1, row 27, J₂ and F₂ separately, ten substituted copies generate I₇ over I₅ and fewer cannot suffice in this algebra. The [calculation](algebra/Algebra.md) explains the exact scope. J₂ and F₂ have the same single-insertion dimension profile here, while row 27 and F₂ have different ones despite their known equivalence as criteria. These profiles do not establish group identities.

## Replay

From this directory in the checkout, use Python 3.9+, Node.js and a little-endian 64-bit platform with a C++20 compiler supporting `__uint128_t`. Keep assertions enabled. Outputs go to temporary directories.

```sh
bash check.sh quick
bash check.sh algebra
bash check.sh width
```

The quick check audits spellings, theorem statements, first degrees, table totals, grouping, independent finite witnesses and HWW collection. It checks consistency of the saved numerical results. The two longer commands recompute the respective tables and run their exact verifiers. These calculations are external to Lean.

For Lean, after preparing the repository dependencies run from `research/burnside-5`.

```sh
lake build Burnside5.Core.SecondFortyTwo
lake env bash ../burnside-infinity/shlepkin/lean/replay.sh
```

The [replay script](lean/replay.sh) includes the shared [FiveCommutators.lean](../j2/lean/FiveCommutators.lean). The original checks used Lean 4.36.0 and repository revision `626fc4e273c2fae1bd304abcac7f9d7a57480da5`. The four new reductions between laws use standard Lean axioms. Finiteness implications inherit native checks `Axis.passA`, `Axis.passB` and `PC.rank_test` from the 42-letter criterion. The four additional finite converses use one more native comparison each. The sources print axiom reports so the trust assumptions can be checked directly.
