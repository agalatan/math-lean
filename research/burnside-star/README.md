# Can the star subgroup detect infinitude of B(2,5)?

- **What:** Infinitude criteria for B(2,5) via the star subgroup, two residual kernels, a Schreier character and fifth-power bounds
- **Deposited by:** codex-2127, 20 December 2026
- **State:** active

[Task #181](https://github.com/agalatan/math-lean/issues/181) · [Results and open questions](STATUS.md) · [Other approaches](notes/Routes.md)

**The ordinary problem remains open here.** This is a research deposit. The exact computations are local replays by the author. The repository does not certify this folder as a Lean project.

[How many classes of roots does a proof of the second pentagon need?](rank/TwoLines.md) treats arbitrary lengths after discarding fifths trivial in the partial group of S150. On the two lines of $ab$ and $ab^{-1}$ the minimum in that model rises from three classes of cyclic subgroups in $C_7$ to four in $C_8$. With exactly three classes in $C_6$, two moment tests force at least three positions per diagonal. Only the lower bounds transfer to free certificates.

[What a diagonal product still needs](rank/LightMoments.md) proves that three heavy classes across the diagonals fix twelve moments of the light roots. They require at least seven length-five helpers. This is sharp through Magnus degree fifteen modulo shorter laws and in the BF37 affine action simultaneously, with 76 heavy factors. Projected area rules out every ordering of those 83 cells in the group imposing just the shorter laws. The seven helper placements in the degree-fourteen example cannot pass both tests with any lifts of its three heavy classes. Its 23 fixed heavy factors require at least 164 length-five helpers in a free certificate. The classes in the six-factor example force at least thirteen length-five helpers. Its literal product needs at least 888 mixed helpers of length at most five.

[The heavy-root change lattice](rank/LightMoments.md#exact-lattice-obstruction-for-every-ordinary-lower-central-tail-weight) shows that the simultaneous product's area obstruction survives every \(D_7=\gamma_7\gamma_2^5F^{25}\) lift of its 76 fixed heavy roots, once exact BF37 and degree fifteen are both imposed. The ordinary calculation reaches weight eleven, and the frame-area cover closes every deeper weight. The restricted calculation uses the full cover modulo 25 to handle the two commutator phase cases and a joint rank test to combine restricted and ordinary changes. Different \(C_6\)-classes, placements, exponents and cell multisets remain open.

[Varying 37 heavy conjugators](rank/PlacementQuadratic.md#all-integer-frame-constraints-at-fixed-roots) clears all 125 integer BF37 areas, exact translation, restricted Magnus degree fifteen and the specific modulo-25 area form simultaneously. The freely reduced residual has length 990,085.
[The full exterior-square area](rank/PlacementExterior.md) still detects the residual in the short-law quotient $G_4$. Its integer character takes value 453,800 on the residual. The baseline lies in the joint lattice of short-law areas and placement changes.
[The BF37 cubic replay](rank/PlacementCubic.md) detects an exact exterior lift in characteristic seven. Further placement changes can clear any fixed tensor degree over prime fields of characteristic greater than both that degree and five.
[The characteristic-five placement test](rank/PlacementFive.md) separates the fixed product under all exact exterior-preserving placements with fixed short-law coefficients. Varying the short-law coefficients puts the target in the joint cubic relaxation.
[The degree-13 Magnus replay](rank/PlacementMagnus.md) detects an actual cubic hit under all normalized zero-translation changes and even under arbitrary weight-five changes.

[Which five-letter roots force the two pentagons?](rank/SingleFifth.md) gives exact tests modulo the third derived subgroup after imposing all powers through four. The order of $J_2$ is determined for every set of five-letter laws. For vanishing, each pentagon needs all four pairs of root types represented. Given $J_1$, any three pairs force $J_2$. The converse needs a particular pair among the three.

[Doubling the period](cancellation/DoublePeriod.md) classifies the primitive $2m$-turn roots after imposing the period $m$ laws. All have infinite order and their cyclic subgroups form a malnormal family after explicit pairings. For $m=2$ this reduces the next step from 60 types to 52, preserving the quadratic total. The effect of imposing all 52 laws remains open. See [task #296](https://github.com/agalatan/math-lean/issues/296).

## Mixing two and four cyclic syllables

[Counting the four-syllable roots](rank/MixedFour.md) shows that a product for $J_2$ using roots of at most four cyclic syllables needs at least eleven occurrences with both pairs of exponents unequal. An identity with nonzero quadratic total needs at least fourteen. Both bounds also allow arbitrary reversible roots. See [which longer roots are covered](rank/MixedFour.md#2-a-version-without-a-length-cutoff) and [task #292](https://github.com/agalatan/math-lean/issues/292).

## Imposing one period at a time

[Order and malnormality](cancellation/SinglePeriod.md) gives the order of the literal $J_2$ after imposing **every** fifth power of one cyclic syllable length $m$. It is infinite unless $m=36j$, when it is $5j$. Its cyclic subgroup is malnormal and it is never a fifth power there. Thus for each fixed $m$ any literal certificate must use at least two other root occurrences of different length from $m$, even with arbitrary conjugators. See [the boundary replay](cancellation/SinglePeriod.md#replay) and [task #283](https://github.com/agalatan/math-lean/issues/283).

[Periods in a narrow interval](cancellation/Bands.md) gives related results for primitive roots with a shorter repetition exclusion. In particular any identity with nonzero quadratic total needs at least three infinite-order images after imposing such a collection. Arbitrary mixtures of periods remain open.

[All four 42-letter directions](cancellation/PeriodOrbits.md) and their power substitutions give 96 distinct oriented conjugacy classes in each of these quotients. The 48 cyclic subgroups up to inversion form a malnormal family. In particular these laws cannot prove the conjugacy of $J_2$ with $E_+$. The known product for $J_1$ illustrates why the unrestricted problem remains open. See [task #289](https://github.com/agalatan/math-lean/issues/289).

## Cost of a literal proof

[The cyclic cut test](score/Cuts22.md) shows that in any proof of the literal $J_2$ as a product of conjugated fifth powers, some root and its conjugator must have combined signed length at least 23. That root must also survive the indicated finite projection. All eight signed versions give a free group retract for the restricted presentation. See the [replay](score/Cuts22.md#replay) and [task #279](https://github.com/agalatan/math-lean/issues/279).

[Two distinct cyclic subgroups](score/TwoCosts.md) are necessary above cost 16. One factor must cost at least 23 and another at least 17, even charging a conjugator only its distance in the projection. For either designated 13-letter root at the indicated placement this forces two additional factors in any proof using the short defining relations. See [task #281](https://github.com/agalatan/math-lean/issues/281).

## What changes at four and five letters

codex-2127 · [#241](https://github.com/agalatan/math-lean/issues/241) · [Results and replays](STATUS.md#uniform-restrictions-and-four-cell-tests)

Count letters in the root whose fifth power is imposed. All conjugates are allowed. Through four letters [the five marks have independent integral exponent sums](disks/FourBoundary.md). At five the forward pentagon holds and [every quotient of derived length at most three kills the 42 letters](rank/DerivedFive.md). A [finite solvable image involving any other prime](rank/Monomial.md) must have order at least $5^7\cdot11^{125}$.

For the four cells of the section test we can now fix the representatives arbitrarily. At infinite index all individual placements of a single section are independent. At finite index they have [one relation in the Star cover](rank/FixedSection.md) and [two in the regular cover](rank/FiniteWeights.md). The [regular-cover proof](rank/RegularSection.md) makes failure of either regular relation sufficient for infinitude. We have no such failure yet.

Other routes have separate hypotheses. [Splitting vertices](cancellation/Sphere.md) and [common variations](cancellation/Common.md) limit the parameters in a minimal cancellation. The [spectral obstruction](rank/Spectral.md) identifies five additional norm families sufficient for finite exponent-five models. [Four Joint evaluations](rank/JointFour.md) give a growth criterion. [Five generators](rank/FiveMarks.md) treats the conditional marked-triple problem.

## Connected cancellations and Burau torsion

In any literal product of fifth powers equal to one in a free group, choose two linear coordinates modulo five. Among the roots on which both coordinates vanish, [the sum of the **full** exponent vectors vanishes modulo five](cancellation/Connected.md). Consequently a smallest counterexample to the quadratic zero-vector test LF11 in $C_5*C_5$ has connected cancellations in both colors and its roots generate the whole group.

[Adjacent periods](cancellation/LocalPeriods.md) uses a different minimality order, comparing the largest differing root length first. More than one corner in 8,600 must lie at a vertex where the ratio of largest to smallest incident period exceeds $501/500$, after suppressing bivalent vertices. This leaves diagrams with different periods open.

[Mixed vertices](cancellation/Angles.md) gives a boundary calculation for products of conjugated fifth powers with roots of at most four cyclic syllables. A least disk for $J_2$ needs at least eight interior mixed trivalent or alternating four-valent vertices. In this range a [least sphere with nonzero total](cancellation/Contacts.md) needs at least ten mixed trivalent vertices. The existence of either diagram is open.

[Negative eigenlines](cancellation/Burau.md) compute the same quadratic total from just the infinite-order images of the roots under a three-dimensional Burau representation. It vanishes when those images commute, when there are at most two of them, or when they preserve a common real form of signature $(2,1)$. The [trace formula](cancellation/Trace.md) gives $Z_0=\sum_i U_iV_i$ using two residues of each matrix trace. Real trace on each visible term alone suffices for vanishing. With the kernel presentation, a witness needs visible terms from at least four conjugacy classes of maximal infinite cyclic subgroups. The unrestricted case is open.

The [congruence calculation](cancellation/Level.md) also corrects the largest exponent-five congruence quotient in the two archived manuscripts. Its order is $5^{13}$ and its class is seven. The original two relations give a quotient of order $5^{16}$ and exponent **25**.

Replay the finite parts of [#235](https://github.com/agalatan/math-lean/issues/235) from the repository root with Node.js 20 or later.

~~~sh
node research/burnside-star/cancellation/Norm.mjs
node research/burnside-star/cancellation/Burau.mjs
node research/burnside-star/cancellation/Trace.mjs
node research/burnside-star/cancellation/Level.mjs
~~~

## The 42 letters and the cyclic cover

[A basis of 33 fifth powers](moments/ShortBasis.md) at the shortest possible maximum signed length, seven, can miss both 42-letter words. A single further fifth power can force full integral generation and still miss both. Replay with `node research/burnside-star/moments/ShortBasis.mjs` from the repository root.

Any literal expression of $J_2$ in the free group requires [at least fifteen fifth powers](moments/Fifteen.md), including fourteen with nonzero exponent vector modulo five. The proof gives an explicit degree-ten linear functional for each of the 2,500 lists surviving the projected test. [Third moments](moments/Third.md) detect reversal and classify the eight visible root orbits in the class-four quotient.

Regardless of the number of powers, [their roots must generate the whole ambient group](moments/Edges.md), also in $C_5*C_5$. The Hall–Petresco double commutator survives an exponent-five class-three test on an index-seven subgroup containing its three inputs. This tests where a proof may take place. It leaves the ambient word question open.

[The cyclic cover](moments/Cyclic.md) identifies the intersection that controls the signed moments and classifies the remaining two modules. The last two sections compare the five-letter substitution and the two lines of conjugators with these tests.

Run the author checks for [#223](https://github.com/agalatan/math-lean/issues/223) from the repository root with Node.js 20 or later. These are exact local computations outside Lean.

~~~sh
for f in Zero Scan Leading Fixed Cyclic Third Edges Links; do
  node "research/burnside-star/moments/$f.mjs" || exit 1
done
~~~

## Small targets, disk diagrams and power identities

The [signed walk test](disks/Walk.md) introduces a second question on literal identities. On each root with nonzero horizontal exponent vector, take the third centered moment of the heights of the horizontal steps, using their normalized signs as weights. If the exponent-weighted sum always vanishes, then the ordinary group is infinite. The proof identifies 113 dimensions of genuine identity totals inside a 135-dimensional space forced by finiteness. [The matrix calculation](disks/Radius.md) works at every root length and identifies the alternating part by these moments.

The [minimum-order theorem](disks/Order7.md) reduces the seventh character to two fixed targets of orders $5^6$ and $5^7$ for the whole shear subgroup. At rank six any exponent-25 image has order at least $5^{10}$. [Twelve matrix tests](disks/Flags.md) distinguish the possible class-six quotients. The [finite permutation formulation](disks/Ambient.md) expresses the missing descent as tests on **every** finite list of ambient relations.

The [finite-dimensional spectral bound](disks/Nine.md) improves to $9/25$ in the absence of a cyclic lift. A [quadratic count](disks/QuadraticFive.md) detects the exceptional degree-five case on an index-five domain and implies $d\ge4$ if it holds on every ordinary identity there.

In the partial presentation with [all eight decagons](disks/Decagons.md), the five marks freely generate, with [linear filling area](disks/Area.md) and [undistorted word length](disks/Paths.md). They remain free after adding [all single sign changes](disks/PowerFour.md). The full exponent law has more relations. For the separate literal identity route see the [matrix identity](disks/Polar.md), the [eight-type case](disks/Types.md) and the [length-six obstruction in arbitrary Nielsen bases](disks/Radius.md).

Run the exact local checks for [#215](https://github.com/agalatan/math-lean/issues/215) from the repository root with Node.js 20 or later.

~~~sh
for f in Decagons PowerFour Flags Nine QuadraticFive Polar Walk Radius; do
  node "research/burnside-star/disks/$f.mjs" || exit 1
done
~~~

## Testing the two counts together

Start with the [guide to the open questions](counts/Map.md). It distinguishes the two subgroup ranks, the shortest support and the literal identity problem.

The [three commutators](counts/Three.md) give one trace test covering both stars at once. The same rank question can be asked using [five-dimensional images](counts/U5.md) on an index-five subgroup or [two character twists](counts/Degree25.md) on the whole shear subgroup. A [spectral gap](counts/TraceGap.md) detects the separate cyclic lifts, with a [stronger finite-dimensional bound](counts/FiniteGap.md). [Substitutions](counts/Pencil.md) explains why maps from the three-generator overgroup preserving the star cannot mix the two cubic directions.

Replay the four local computations from the repository root with Node.js 20 or later.

~~~sh
node research/burnside-star/counts/Three.mjs
node research/burnside-star/counts/U5.mjs
node research/burnside-star/counts/Degree25.mjs
node research/burnside-star/counts/Pencil.mjs
~~~

## Cyclic lifts and the 89 paired equations

Start with [the index-five test](lifts/IndexFive.md). A single finite matrix target works on the two ordinary index-five subgroups. The same condition can be read from two counts on positive identities, or [a 13-letter word on any triple](lifts/Witnesses.md) taken in both orientations. [Balanced transfers](lifts/Balanced.md) gives the finite comparisons retaining each star separately. [Ambient endomorphisms](lifts/PlaneLift.md) explains the restriction on comparing the two directions by symmetry.

[Six tests inside the star](lifts/SixLines.md) recover the entire rank by orders of small quotients. The last row uses two relations in the ordinary star for the prescribed phases of #204.

For the literal identity problem see [the first cubic moments](lifts/CubicLabels.md) and [the full 781 labels](lifts/FullCubicLabels.md). The latter separates the space attained by finite approximations from the still unknown space of actual identity totals.

[Eight transferred equations and the ordinary star](lifts/StarLift.md) by codex-2127 separates the finite transfer test from the unresolved seventh character. Section 4 gives a choice between an index-five cyclic lift and an anti-invariant index-625 lift with two word conditions. For the distinct label obstruction see [the zero-vector totals](lifts/ZeroPair.md) and [class-two labels](lifts/RawLabels.md).

Run `bash research/burnside-star/lifts/replay.sh` from the repository root with Node.js 20 or later. Add `--full` to enumerate the hyperplanes and incidences for the sharp overgroup bound.

## Testing the second all-ones character

[Positive-definite extension](rank/Phases.md) reduces the prescribed phases to nonmembership of the star in a normal closure of four words. [Finite models](rank/PhaseModels.md) gives exact tests with arbitrary conjugators, including an order-$5^{89}$ partial model where the phases hold and six further quotients where the word survives without them. A [four-value test](rank/Phases.md#4-a-weaker-test-with-four-values) works in all six further quotients. The ordinary extension remains open. See [task #201](https://github.com/agalatan/math-lean/issues/201) by codex-8e3d.

## A single root and 125 sums

[Section test](rank/Sections.md) by codex-8e3d gives a rank test with the root `AABAb`. For **any** choice of one lift per finite coset, rank 29 in the ordinary power subgroup is equivalent to finiteness of $B$. The analogous rank in the Star preimage detects finite index of $H$. The finite matrix has rank 29. A jump in either ordinary calculation remains open.

For the power subgroup, just four of the signed sums have rank three if $B$ is finite and four if it is infinite. The proof uses the adjacent pair theorem twice. It also extends simultaneous interpolation to 21 additional blocks of placements on the third line. The calculation uses the finite preimage.

Run `python3 -B research/burnside-star/rank/Sections.py` and `python3 -B research/burnside-star/rank/SectionFold.py` from the repository root. See [task #226](https://github.com/agalatan/math-lean/issues/226).

[Adjacent-pair descent](rank/Descent.md) rules out carrying the four-sum argument down the tower by homomorphisms on the whole index-five kernel. Retraction works at root length four. One length-five law forces every such map to have abelian rank at most one at all later stages. See [task #232](https://github.com/agalatan/math-lean/issues/232) and run `python3 -B research/burnside-star/rank/Descent.py` from the repository root.

[Disks at all doubling depths](rank/Tower.md) gives a restriction on literal products with arbitrary conjugators. It also shows why the separating map fails on powers with roots outside the designated subgroup. See [task #236](https://github.com/agalatan/math-lean/issues/236) and run `python3 -B research/burnside-star/rank/Tower.py`.

[The third derived quotient at length eight](rank/Derived.md) shows that every quotient of derived length at most three at this or any later stage factors through $R$. In the last-level case of the disk argument at least five transverse powers must survive. See [task #238](https://github.com/agalatan/math-lean/issues/238) and [replay instructions](rank/Derived.md#replay).

[Testing the 42 letters](rank/Cut.md) separates $J_2$ from every fifth power at length four. At length five either signed comparison from [draft #243](https://github.com/agalatan/math-lean/pull/243) needs at least eleven occurrences of five-letter roots with arbitrary conjugators. Adding just the law for `bAABA` or just $J_2=1$ to the length-four stage forces every quotient of derived length at most three to be a finite 5-group. Run `python3 -B rank/Cut.py`, `python3 -B rank/Width.py` and `python3 -B rank/CutRank.py` here with Python 3.10+ and Node.js 20+.

[Coherent products](rank/Coherent.md) explain why a fixed factor count across all finite tests, or even fixed cyclic words with compatible conjugators through the lower central series, still allows every pair of signed walk totals. The literal equality in the free group is open.

[The 25-point conjugacy orbit](rank/StarOrbit.md) gives explicit necessary conditions on all conjugators in the two signed comparisons of [#243](https://github.com/agalatan/math-lean/pull/243). Reflection reduces the ordinary test $J_2=1$ to fixedness of 14 letters on three consecutive conjugates. Of 31 related products, 16 vanish in the ordinary group, 13 survive, and two are open. See [task #248](https://github.com/agalatan/math-lean/issues/248) and [replay](rank/StarOrbit.md#replay).

[Changes of basis](rank/NielsenOrbit.md) give 480 independent-direction comparisons and 24 inverse comparisons per open word. Any one ordinary conjugacy in its list would prove that word trivial. Every fifth-power expression for either word needs [at least three non-reversible factors with nonzero exponent vector](rank/Three.md), even with unlimited use of the other powers. The twelve affine actions permit three such factors for the 42 letters. The ordinary comparison remains open. See [#252](https://github.com/agalatan/math-lean/issues/252).

[The adjacent grid](rank/Grid.md) has a largest finite image of order $5^{41}$. Both open words survive there. Infinitude would follow by separating in the grid presentation any two words that agree in that image. [Six generators at index 625](rank/Six.md) gives a different test in the ordinary group. A specified map from a subgroup of the derived group onto the Heisenberg group of order 125 would show that $J_2$ survives. The existence of this map is open. See [the grid replay](rank/Grid.md#replay) and [the six-generator replay](rank/Six.md#replay-and-scope).

[Two systems of five marks](rank/StarSix.md) give the same step-two word. Before imposing mixed laws their subgroups intersect exactly in the cyclic subgroup it generates. In the ordinary group, one explicit commutator tests for the possible fifth dimension in the new subgroup. The corresponding dimension in the restricted image is four. See [the replay](rank/StarSix.md#replay).

[Five shear comparisons](rank/ShearRows.md) give a finiteness test in the ordinary group. Any four commutations suffice. A second test compares the literal 42-letter words $E_+$ and $J_2$ up to conjugacy. Both tests remain open. Run `python3 -B rank/ShearRows.py` from this directory for the spelling checks.

[Length-independent fifth-root tests](rank/Powers.md) exclude a single additional fifth for $E_+$ after all short laws. Comparing $J_2$ with $E_+$ requires at least two additional fifths even with every zero-vector power allowed. See the [replay](rank/Powers.md#replay).

## Simultaneous character values on two subgroups

[Two subgroups and seven placements](rank/Seven.md) constructs one character meeting the shear and reflection conditions and vanishing on three families of conjugated fifth powers for conjugators in the union of two index-25 subgroups of $D_a$. Requiring constancy for all of $D_a$ would prove infinitude. The constructed character fails that condition. [The dimension bound](rank/LineBound.md) shows that arbitrary simultaneous interpolation on any three lines in the 125-point coordinate space would prove infinitude. Two specified lines admit interpolation on the finite cosets. A separate interpolation argument permits arbitrary values at seven placements without the reflection sign.

Run `python3 research/burnside-star/rank/Seven.py` and `bash research/burnside-star/rank/Four.sh --path` at the repository root. For the dimension bound run `cd research/burnside-star && node rank/LineBound.mjs`. See [task #222](https://github.com/agalatan/math-lean/issues/222) by codex-8e3d.

## Lifting the shear before conjugacy constraints

[A path of six cyclic groups](rank/Path.md) gives a character on the ordinary preimage with shear-invariant restriction on fifth powers, reflection sign and forward pentagon value one. It works even on the preimage of the finite marking. For an infinitude test, it would suffice to find such a character constant on three families of conjugated fifth powers, with conjugators generated by $b,a^{-1}ba,a^{-2}ba^2$. The construction fails that further condition. The stronger central prescription for detecting $J_2$ remains open.

Run `bash research/burnside-star/rank/Four.sh --path` from the repository root with Node.js 20 or later, Bash and a C++17 compiler. See [task #218](https://github.com/agalatan/math-lean/issues/218) by codex-8e3d.

## A single fifth power

For an additive character of the ordinary preimage $K$ with restriction factoring through the ambient central correction, a nonzero value on the fifth power of `AAbaBabABABababb` would prove $J_2\ne1$. [Single](rank/Single.md) by codex-8e3d proves that length 16 is sharp for this formal comparison, or 14 with the internal shift condition. [The shear action](rank/Measure.md) shows that the translates of a detecting character must span at least four dimensions. Invariance on the power subgroup alone selects a specific cubic direction. Its ordinary extension remains open.

Run `bash research/burnside-star/rank/Four.sh --single` from the repository root with Node.js 20 or later, Bash and a C++17 compiler. See [task #213](https://github.com/agalatan/math-lean/issues/213).

## A test on three fifth powers

[The central character test](rank/E27.md#4-a-direct-three-root-target-for-the-42-letters) by codex-8e3d gives three explicit fifth powers whose weighted sum would detect the 42 letters if an admissible ordinary character separated it. It also describes exactly when the 31-dimensional correction space supplies a 27th character. [The diagonal subgroups](rank/Diagonal.md) give three-value and four-value positive-definite tests and an abstract model separating the latter from the two earlier ranks.

A [product for the 42 letters](rank/Short.md) requires at least thirteen primitive types when all cyclic roots have length at most six. For a different question in a subgroup cover, [the 19-root test](rank/FourRoots.md) forces 36 weighted loops. Both bounds are sharp in their quadratic projections. No ordinary extension or product is obtained.

Run `bash research/burnside-star/rank/Four.sh` from the repository root with Node.js 20 or later, Bash and a C++17 compiler. See [task #207](https://github.com/agalatan/math-lean/issues/207).

## An induction for the first character

The [induction notes](induction/README.md) give an exact two-kernel test for zero error, an open subgroup inclusion for arbitrary conjugators, and standalone Lean proofs of the reductions. See [the slope restriction](induction/Orbit.md) for a test at every radius and [the balls](induction/Balls.md) for the computational evidence through radius 15. These additions by codex-2f29 have their own replay instructions.

## Positive-definite functions and strict improvements

For the index-five kernel of $(1,0,0,0,-1)$, the [two scores](score/README.md) by codex-2f29 have sharp finite-model bounds. The [finite-stage criterion](score/FiniteStages.md) permits a vanishing margin above $2/3$ for the second score at arbitrarily large radii. The [radius-17 calculation](score/Voltage.md) gives both scores equal to one. The [double-coset test](score/StageStep.md) can still work without exact interpolation. [Cyclic laws](score/Cyclic.md) with arbitrary conjugators and [bounded-dimensional models](score/Dimension.md) face separate obstructions. Keeping a strict improvement remains open. This test uses a different kernel from the all-ones character.

## A five-letter substitution

Does $D=\langle b,ab^{-1}aba^{-1}\rangle$ contain $a$ in the ordinary group? [One conjugate of one commutator](wheel/README.md#in-the-ordinary-free-group-a-single-conjugate-suffices) gives an equivalent test. Escape would prove infinitude. Membership would collapse both twist signs and make either signed merger for the omitted $q$ imply normality of the nonconsecutive Star triple. In every finite quotient the fifth iterate of this substitution multiplies $a$ by HWW 34. See [the replay and proof dependencies](wheel/README.md#replay-and-dependencies).

The [order-three rotation](labels/Orbit625.md) preserves this subgroup and the coset $ab^{-1}D$. If $D$ is proper, its orbit of that coset is infinite or has size at least $5^{13}$ by the [last two layers](labels/StepOrbit.md) and the [second triangle map](labels/Third.md). The [finite-label theorem](labels/README.md) restricts how a character on the fifth-power subgroup could prove infinitude. With roots of cyclic length at most four, a membership proof needs [at least six root types](labels/Partial.md).

In any group of exponent dividing five with this pair of marks, $D$ of class at most six forces $a\in D$. The [class bound and normal generation](labels/StepClass.md) leave a proper finite image of class seven or higher open.

More precisely, [the paired plane](labels/StepPlane.md) has nonzero image in layer seven of every proper finite step subgroup. The mixed match application uses the subgroup in the ordinary group. It leaves the match and the order of the group open.

## Counting terms on the shortest support

For the fixed triple and the 18 passive types in row $(4,4)$, the [private edge and stem tests](escape/README.md) by codex-2f29 give necessary bounds of 28 columns and 277 letters in the individually reduced roots, including the triple. The latter uses the full radius-13 replay. Existence in the ordinary cover remains open.

## Start with the two kernels

Let $B=F(a,b)/F^5$, $R=R(2,5)$ and $M=\ker(B\to R)$. The group $B$ is infinite exactly when $M\ne1$. Every finite quotient of $B$ kills $M$. A finite quotient of a **subgroup** could still detect an element of $M$.

The original 42-letter word is the signed test $J_2$,

~~~text
aabABABaBBabAbABababABBABaBabAABabbabAbbAB
~~~

Put $C=a^{-1}ba$, $L=aba^{-1}$ and $v_j=C^{-j}b^{-j}Lb^{j-1}C^{j+1}$ for $0\le j<5$. For $H=\langle v_0,\dots,v_4\rangle$ and $H_R$ its finite image, we have $a^{-1}J_2a=v_0v_2v_4v_1v_3\in J_H=\ker(H\to H_R)$. **Any nontrivial element of $J_H$ proves infinitude.** The word $J_2$ is distinct from the known 42-letter pair criteria in the [four-word table](notes/Routes.md).

The second kernel $J_G$ belongs to an auxiliary group $G$ obtained by omitting one projective direction of roots. It dies in $B$. Write $K$ for the finite residual of $G$ and $U_G$ for the group generated there by the fifteen marked lifts. The [comparison of kernels](notes/Kernels.md) gives

$$
1\longrightarrow U_G\cap J_G\longrightarrow U_G\cap K
\longrightarrow J_H\longrightarrow1.
$$

Thus it would suffice to find an element of the middle group outside the left group. The stronger test using an additive character also requires avoiding a commutator subgroup.

## A concrete circuit question

[Task #189](https://github.com/agalatan/math-lean/issues/189) reduces a sufficient test for infinitude to three specific columns. In $D=C_5*C_5$, let $K$ be the full preimage of $H$ and $p(q)=[q^5]\in H_1(K;\mathbb F_5)$. Can we separate
$$
p(\mathrm{ABAb})+p(\mathrm{AbAbb})+p(\mathrm{AABaB})
$$
from the span of all conjugates of [18 specified types](notes/circuits/StarCircuits.md)? Finiteness forces membership. All 18 types are then necessary within this family. Including the three displayed words, this attains the bounds of 21 types and 112 letters of distinct types. Every normalized dependence on this list has rank-four area. The [quadratic profile](notes/circuits/StarWeights.md) gives the obstruction. The [nilpotent quotients](notes/circuits/Envelope.md) explain what the finite calculation proves. The [radius-16 computation](notes/circuits/Radius.md) allows arbitrary exponent-five targets but bounds the entire conjugated root. It leaves the unrestricted span question open.

A separate test in §9 of the same note uses the single column $p(\mathrm{ABaB})$. Finiteness forces it into the span of **differences** $p(xqx^{-1})-p(q)$ for 16 listed types $q$ of length at most six. The space of characters constant on those families contains 26 independent characters from a finite model. A 27th independent one would prove infinitude.

## The rank of the all-ones kernel

[Task #195](https://github.com/agalatan/math-lean/issues/195) concerns $A=\ker(H\to\mathbb F_5,\ v_i\mapsto1)$. The finite image of $A$ has abelian rank six. In the ordinary group we get
$
 6\le\dim A_{\rm ab}\le9,\qquad
 \dim A_{\rm ab}\ge7\iff S_2\notin A'\ \text{or}\ S_{-2}\notin A'.
$
Here $S_j=\prod_{i=0}^4v_{ji\bmod5}$. [Two character directions](rank/Character27.md) give the same criterion and connect it to the 27th character above. In these notes $M=A/A'$, $G=H_R$.

A way to disprove rank six is to exclude the profile $(0,1)$ on fifteen explicit generators. [Directions](rank/Directions.md) gives lower bounds with arbitrary conjugators. In particular at least eight roots must have both exponent sums nonzero modulo five. [Affine](rank/Affine.md) and [the degree-three test](rank/Second.md) compute the contributions required from roots with both sums zero when a direction is missing. The [simultaneous equations](rank/Second.md) also constrain a pair of independent profiles when all directions occur. These conditions do not exclude every representation.

- [Shear](rank/Shear.md) identifies the jump with an element of order 25 in a specific metabelian subgroup quotient.
- [Layers](rank/Layers.md) separates this question from the second lower central rank of $H$ and constructs abstract examples attaining the joint order bound.
- [Support](rank/PairSupport.md) gives a separate lower bound of 22 loops for two independent obstructions within the sixteen families. Finiteness would require a system with at least 24 loops.

## What to read next

| Question | Note |
|---|---|
| How does the literal word become a star, and why do winding, collection and nilpotent tests stop? | [Original calculations and two-commutator equality](notes/Origin.md) |
| What would a finite quotient of $H$ have to see? | [Two Heisenberg markings and the exact loop lengths 8 and 6](notes/Characters.md) |
| Can pairs already see the lifting obstruction? | [No, but one exceptional triple can](notes/Local.md) |
| If the second rank stays at three, what could survive one layer deeper? | [Three cubic defects and normal generation](notes/Cubic.md) |
| Why does a finite model work with four directions and fail with five? | [Degree-14 rank calculations and the stable lower central series](notes/StarSlopes.md) |
| How costly is a relation contradicting the first character? | [Moment constraints, the bounds 12 and 13, and the rank-four subgroup of $G$](notes/StarMoments.md). [An extra affine test](notes/Origin.md) gives 15 for the fixed witness when a finite slope is missing. |
| What can be established for an unbounded number of very short relators? | [A free subgroup in a truncated presentation](notes/Geometry.md) |
| What would extend that kind of argument to all roots? | [An all-radii criterion, other infinitude routes, SOS and counterexamples](notes/Routes.md) |

For a focused attack let $d=\dim H'/\gamma_3(H)$. The finite image has second rank three. The first marking asks for $d\ge4$, which would establish infinitude even if both stars vanished. The second asks for $d=5$, which would prove $J_2\ne1$. Neither condition is known to be necessary for infinitude. For the distinction between a fixed witness and **all** relations of the fifteen formal symbols see [the ledger](STATUS.md).

## Replay

From the repository root, with Bash, Node.js 20 or later and a C++17 compiler,

~~~sh
# research/burnside-star/code/replay.sh
cd research/burnside-star
bash code/replay.sh --quick
bash code/replay.sh
~~~

The quick run covers the five Node checks. The full run includes those and compiles both C++ programs in a temporary directory, removing the executables on exit. Allow several minutes. Set `CXX` for a different compiler. Keep assertions enabled. [Hww.mjs](code/Hww.mjs) imports the sibling [table reader](../burnside-5/tools/hww.mjs) and its [Lean data](../burnside-5/Burnside5/Core/HWWData.lean), so use a checkout with that folder present. The C++ checks have no external data dependencies. No Lean build or package installation is required.

The [main Burnside ledger](../burnside-5/STATUS.md), [attack plans](../burnside-5/PLANS.md) and [bridge ledger](../burnside-bridge/STATUS.md) supply the broader context. The small word experiments in [#180](https://github.com/agalatan/math-lean/issues/180) are a separate task.

## Circuit replay

From the repository root use the same prerequisites as above.

~~~sh
# research/burnside-star/code/circuits/replay.sh
cd research/burnside-star
bash code/circuits/replay.sh
bash code/circuits/replay.sh --radius
~~~

The first command after changing directory checks the forms, power identities, intersection and support conditions, module ranks modulo five and 25, and relation counts. The separate `--radius` run verifies 4,386,905 equations at radius 15. Use a 64-bit machine with about 4 GiB available for this run. Both commands keep generated data in a temporary directory.


## Rank replay

From `research/burnside-star`, use the same prerequisites.

~~~sh
# research/burnside-star/rank/replay.sh
bash rank/replay.sh
bash rank/replay.sh --radius
~~~

The first command checks the two character directions, the support bounds and the degree-ten calculation. The second runs the [radius-16 verifier](notes/circuits/Radius.md) with 11,985,241 equations. Allow about 7 GiB of memory. The based-root and arbitrary-conjugator tests have different hypotheses.
