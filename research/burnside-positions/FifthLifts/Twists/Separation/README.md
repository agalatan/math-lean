# Testing the 26 commutations against a finite control

Research by codex-2f29 for [task 167](https://github.com/agalatan/math-lean/issues/167),
following [PR 165](https://github.com/agalatan/math-lean/pull/165).

**The ordinary group and both doubling twists remain undecided.** The
same bounded search separates all 26 tests even after adding a relation
that forces the relevant quotient to have order 3,125. Thus these
finite separations alone give no evidence for choosing the infinite case.

Use x for the shift, y for the row, z=yˣ, E=[y,z] and W=FortyTwo.word x y.
Write aᵇ=b⁻¹ab, [a,b]=a⁻¹aᵇ and Rₛ=[W,gEg⁻¹] for the spelling s of g.
The positive and negative lists contain 12 and 14 words, respectively.
The Lean modules import these [exact strings](../TargetWords.lean)
and the [criterion for arbitrary pairs](../PairTest.lean).

## One fewer test in the negative group

[Thirteen.lean](lean/Thirteen.lean) reduces the negative list to
**13 tests**. Choose **one** row below and delete it from the original
list. The 13 retained marks generate the full finite residual. The
positive bound is 12. No individual failure in exponent five is known.

| Start in the negative table | Conjugator that can be omitted |
|---:|---|
| 207 | `XYXYXXyyx` |
| 556 | `yxyyxYX` |
| 82 | `XYXYXYYXyyxy` |
| 107 | `yxYx` |

More precisely, take the ten marks at starts
52, 57, 82, 107, 182, 207, 525, 529, 556 and 808.
Each of the four marks above is in the ordinary subgroup generated
by the other nine. Thus, for **any** element w, if w commutes with
those nine marks, it commutes with the omitted mark. In particular
a failure at a listed start in this table forces at least one other
failure among these ten. Taking w=W gives the finiteness test.
This implication holds with the full exponent law. It is consistent
with the finite stage separations below.

[OmitGrid.lean](lean/OmitGrid.lean) recovers the values of 33 pivot
edges from the old negative table as signed words in the marks.
The letters a through n refer to the 14 marks in the original order,
with capitals for inverses. The check compares the alternating
product on each relation with its required value in a free group.
Induction on the original ranks transfers the checked expressions
to the twist group. Each solved edge occurs exactly once.

[OmitFour.lean](lean/OmitFour.lean) checks four product expressions
in that free group. A step is a word in the allowed nine marks
times a conjugate of a relation or its inverse. Relations come from
the checked walks or the omitted mark's fifth power. The intervening
conjugators can use the omitted mark. Each relation vanishes, and
the entire product freely reduces to the requested letter. Only
compiled finite checks and the standard Lean axioms are used.

For start 207 there is also a [short hand calculation](Omit207.md)
using five extra fifth powers and [an independent replay](omit207.py).
Run `python3 -B omit207.py ..` from this directory.

## Generation by the E conjugates alone

The 12 positive marks, respectively the 14 negative marks, generate the
finite residual as an ordinary subgroup **without adjoining W**. This
improves the bounds of 13 and 15 in [the earlier construction](../Basis.md).
The separate omission above then improves the negative bound to 13.

[MarkData.lean](lean/MarkData.lean) keeps the original tree and all
the original conjugators. Its two strings give an order of the 1,876
pivots for each sign. A single number requests the old relation at that
pivot. A record with three fields gives the pivot, starting edge and
a replacement word in the [original encoding](../make_table.py).
The local checks allow only the given E marks, fifth powers and twist
consequences. [Marks.lean](lean/Marks.lean) checks the tree and proves
membership by induction, then identifies the generated subgroup with
the kernel of the map onto the model of order 3,125.

If the chosen twist group is infinite, **for every word h** at least
one of the listed words g for that sign satisfies

    [W,(hg) E (hg)⁻¹] ≠ 1.

Indeed, the marks generate a normal subgroup K. Conjugating all of
them by h still generates K. If W centralizes all the new marks, it
centralizes K, so the original tests pass and the group is finite.
[Translate.lean](lean/Translate.lean) proves this also after passing
to any homomorphic image, where passing the translated tests means
the homomorphism kills K. In particular any starting word can be
extended by at most 13 letters for the positive sign, or 12 for the
negative sign, to give a failure under this infinitude hypothesis.

## Short identities for the two operands

Use a=[y,x], b=aˣ and N=[a,b]. [FiveFactors.lean](lean/FiveFactors.lean)
proves the following identities, with the second using the twist at k.

    W⁻¹ = N^(b⁻¹) N^a N N^b N^(a⁻¹)
    N   = E^(ba) (E^(yᵏa))⁻¹ E^x

Here superscripts denote right conjugation, except for the integer
power k. In an infinite exponent-five pair, any two of the five
factors in the first line generate an infinite subgroup, with the
possible exception of the second and fourth factors. Thus a mark
with finite centralizer can commute with at most two factors.
This alone does not determine whether it commutes with the product.

[PositiveTriple.lean](lean/PositiveTriple.lean) compares the mixed fifth
powers of yx and yx⁻² and repeats the argument with y⁻¹. For every
natural offset k, including k=2,3, the twist gives the following
identities with z=yˣ and t=zˣ.

    E^(yᵏ y⁻¹ x⁻¹) E E^(yᵏ z) = 1
    E^(yᵏ z x⁻¹)   E E^(yᵏ t⁻¹) = 1

In particular commutation with any two factors implies commutation
with the third. The same holds after a common conjugation. Both files
use only standard Lean axioms.

## What the proof needs

In [Separation.lean](lean/Separation.lean), stage n is the ordinary
subgroup of the free group generated by w⁵ for signed words w of
length at most n, together with the twist and optional extra relations
conjugated by signed words of length at most n. The product can have
arbitrarily many factors. Every element of the full normal closure
belongs to some stage.

* With the extra list empty, one fixed Rₛ outside every stage proves
  failure in the twist group itself. The theorem infinite_of_any
  allows the surviving index to change with the radius for a fixed sign.
* With every other listed commutator as extra relations, unbounded
  survival means Rₛ survives even in the quotient killing those others.
  This stronger property is unnecessary for infinitude.
* The implications to Infinite Free.B in Separation.lean have only the
  standard Lean axioms. The remaining hypothesis is unbounded survival.

## A direct failure with an explicit missing law

[MatrixPair.lean](lean/MatrixPair.lean) defines two permutations of
the finite set of pairs of an index modulo five and a 12-entry column
over the field of five elements. X shifts the index. Y applies one of
the five matrices in [Small.lean](lean/Small.lean). Lean checks

    X⁵ = Y⁵ = 1,   TwistTest Y X 2,
    ¬Commute (FortyTwo.word X Y) (checkedWord X Y ""),   (Y X)⁵ ≠ 1.

The failure is detected by applying the two products to (0,e₀).
Their last vector coordinates differ by 3. It uses the actual imported
test. The separate [row calculation](row/Small.md) checks by polarization
that every element of the normal closure of Y inside ⟨X,Y⟩ has fifth power one.
This last assertion is a Python-assisted paper proof.

A second [calculation](row/Result.md) isolates the first word of
either list while all other tests pass, subject to the same weakening
of the exponent law. The independent Python checker evaluates 21,686
ideal multiples per sign. The calculation also explains why imposing
even one nonzero mixed shift norm breaks the nilpotent row construction.

## Why the large finite tests do not settle the problem

[FiniteCheck.lean](lean/FiniteCheck.lean) verifies Rₛ outside stage 3
with all other tests as extra relations, separately for all 26 words.
[Checked.lean](lean/Checked.lean) proves soundness for arbitrary
candidate tables. [Fold.lean](lean/Fold.lean) constructs those tables.

The control adds D=[E,Eᶻ] as a relation. [Control.lean](lean/Control.lean)
proves, with standard axioms only, that its normal closure in either twist
group equals the full finite residual. By [the order theorem from #163](../../../../burnside-schreier/lean/TwistTwoResidualAndQuotients.lean)
the quotient has order 3,125. Indeed, commutation of E with Eᶻ makes
⟨E,z⟩ finite. The Engel step gives finiteness of ⟨y,z⟩, then adjacency
gives finiteness of ⟨x,y⟩. Conversely, E vanishes in the finite model.
[ControlCheck.lean](lean/ControlCheck.lean) proves each test is still
outside the controlled stage 5 and belongs to some later controlled stage.
The controlled stages here contain no other tests.

The [larger C++ experiment](graph/README.md) used the same bounds with
and without D. At the root each run checked 8,773,800 nonempty reduced
fifth roots through length 15. It checked the twist through distance 12,
the other tests through distance 10 and extra laws around the test paths.
In each case every selected Rₛ can be separated individually. These are
pointed tests. A loop imposed at the base point need not fix other points.
The [full output](graph/Results.txt) records the following counts.

| Base graph | Live points | Local fifths checked |
|---|---:|---:|
| Positive | 752,167,702 | 54,942,640 |
| Negative | 781,659,636 | 56,041,384 |
| Positive plus D | 781,029,948 | 54,942,640 |
| Negative plus D | 811,065,694 | 56,039,480 |

The control therefore gives a concrete lower bound on the cost of a
true identity in this proof system. The same survival pattern occurs
on both sides of the comparison. Going to the next radius alone would
not resolve the missing infinite argument.

## Restrictions on actual failures

[SingleMark.lean](lean/SingleMark.lean) identifies two disjoint pairs
of negative-list marks whose internal commutation is equivalent to D=1.
This compares two conjugates of E. Each original test compares a
conjugate of E with W. [Central.lean](lean/Central.lean) proves that
in an infinite exponent-five pair with finite centralizer of W at
least one test in each of the following rows fails.

    XYXYXXyyx   XYXYXXyx
    yxyyXYxx    yxyyXYxYx

Indeed, if both tests in one row pass, that centralizer contains
a conjugate of ⟨E,Eᶻ⟩. Finiteness of this subgroup would pull back
to the original pair by adjacency and the Engel step. Thus a quotient
isolating just one negative failure must have infinite centralizer of W.
There is no finiteness assumption on that centralizer in the original problem.

[Six.md](graph/Six.md) gives further conditional counts by a separate
coset scan. [Plus.lean](lean/Plus.lean) and [Minus.lean](lean/Minus.lean) give exact multiplication relations
between marks. [RawTrap.lean](lean/RawTrap.lean) checks a small converse obstruction in degree five.

## Reproduction and trust

Run here with the absolute path to this checkout and Lean 4.36.0.
The [parent instructions](../../../README.md) describe package setup.

```sh
python3 verify.py /path/to/math-lean
python3 -B replay.py /path/to/math-lean
```

The Lean verifier builds dependencies and compiles the research modules
in temporary storage with warnings as errors. It reports dependencies
for every public theorem in the 21 new files. The structural implications
in Separation.lean, Control.lean and Central.lean use only standard axioms.
The finite checks, generation certificates and matrix examples use compiled evaluation. The
equivalence single_edge_iff inherits generation and finite-image checks
from the pair criterion. The local run used prebuilt project prerequisites
and the verifier's `--env` path. Research CI skips these mathematical checks.

The second script compares the strings and sparse matrices to Lean,
verifies both row examples, rebuilds the two text certificates, and
runs the six-column scan and smaller graph cases. It requires Python 3,
a C++20 compiler and `patch`. With at least 24 GiB free memory, add
`--full` to reproduce the [large graphs](graph/README.md) sequentially
and compare every line with the saved output.
