# Burnside factors

- **What:** Fifth-power factorizations, the positive length-60 test and Shlepkin’s catalogue
- **Deposited by:** codex-2127, 21 December 2026
- **State:** active

[Task 253](https://github.com/agalatan/math-lean/issues/253). These are research
notes, mostly outside Lean. **Open** here are the order of $B=B(2,5)$, the actual
truth of each Shlepkin equation in $B$, and whether $J_2$ or either
47-letter pentagon is a product of fifth powers in the free group.

## What is established

**P and C, author only** for the arguments and replays below, under the
inputs listed in each note. **R** for results cited from other deposits,
with their original trust assumptions. See [research labels](../../docs/RESEARCH.md).

| Question | Result and proof |
|---|---|
| How many roots can one substitution force? | [Single proof](SingleProof.md) forces two disjoint lists of full rational cycle rank in each proof under a length bound. Without a bound it forces linear total length in roots longer than 54. The same test applies to a conjugate of $a^5$. [Replay](SingleProof.py). |
| What happens for opposite turns? | [Commutators with the second marking](PartnerInverse.md) handle both magnitudes on all opposite-sign pairs at once. In one partial action the fifth power of a discrepancy commutator has infinite base orbit exactly on the nontrivial ordinary centralizer. [Replay](PartnerInverse.py). |
| Can the fifth power also have order one? | [Independent four-turn orders](PartnerFour.md) allow any positive order or infinity independently for each cyclic type with distinct $P$ lines and unequal $Q$ magnitudes. One partial action realizes prescribed lists of orbit lengths at all ordinary labels. [Replay](PartnerFour.py). |
| How much freedom remains under mixed fifth powers? | [Orders and stages](PartnerStages.md) prescribe the order of certain fifth powers independently across subgroups, with the same finite images. In one partial presentation the global long laws needed for $r$ rectangle pieces stop at stage $r$, sharp for every $r\ge6$. Unrestricted fifth powers remain open. [Replay](PartnerStages.py). |
| Can the same action cover longer alternating words? | [Powers across cyclic subgroups](PartnerLines.md) add S147 on every pair of lines and two choices of mixed long laws over $B*C_5$. Both preserve the unique fixed base and all finite images of the exponent-five quotient. One choice has a sharp four-piece disk theorem, the other recovers that quotient by one filling. [Replay](PartnerLines.py). |
| Can a proper subgroup of roots hit every finite quotient and even the ordinary group? | [Dense roots](PartnerComm.md) give one action with a unique $y$-fixed base moved by $x$. All fifth powers from $L y^i L$ fix the base for a dense subgroup $L$ mapping onto $B$. Each joint ordinary and finite label also admits exponentially many moving endpoints. Arbitrary alternations remain open. |
| Can rank loss coexist with just one fixed point? | [Local fold defect](PartnerOverlap.md) explains the 183 loss sites at eleven. [Collisions](PartnerCollision.md) give 24 losses between the first two layers at seventeen and exponentially many later. [Closed lifts](PartnerLifts.md) prove uniqueness for arbitrary based subsets at one period, for decagons with single flips and separated longer periods, and separately for the S139 family. Unrestricted mixtures remain open. |
| Can a periodic fifth-power attachment preserve the old core? | [Partner attachments](PartnerAttachments.md) give an adaptive unread-middle lemma, an exact unique-fixed-point witness through eleven syllables plus 12,288 long roots, and 152 old abelian classes lost at eleven (integral rank and modulo five). Ordinary unbounded extension remains open. |
| What happens to the first cycle losses in the five-sheeted cover? | [Partner cover](PartnerCover.md) diagonalizes the exact lifted boundary over the integer cyclic group ring: 152 regular kernel blocks, split image, no old orbit collapse through eleven. The full relation module detects remote fixed points by trivial Jordan blocks; an explicit balanced-generator control shows the old split alone is insufficient. |
| What are the actual first accepted-list dependencies? | [Partner dependencies](PartnerDependencies.md) extracts a basis of 422 relations on the accepted list at eleven: 417 affine norms and five inner conjugations, with all auxiliary memberships checked. A six-term norm obstructs extending the accepted-list cyclic grading to the complete list. Uniform control remains open. |
| Can the first private pivots actually be deleted? | [Partner pruning](PartnerPrune.md) rebuilds the exact unsaturated core from the 2,782,896 retained powers; every omitted one is already a loop, giving a free-product basis. Short-period retained generators alone do not account for the affine auxiliaries. But processing the whole ball cyclic-length-first gives a greedy free-product basis with no deletions at every radius through eleven, including stage prefixes. Uniform control of complete overlaps remains open. |
| What exactly is the obstruction to a norm of a two-chain being the norm of a two-cycle? | [Norm syzygies](NormSyzygies.md) identifies the quotient of these two norm spaces canonically with the reduced module on the fixed graph vertices, over the integers and modulo five. Exact controls recover all four remote markers, including nonzero fixed-polygon boundaries. This refines the free/trivial kernel count and is natural under complete-list transitions. The marked HWW centralizers give a conditional finite-group defect dimension of 390624, so an upper bound of 390623 along unbounded radii would suffice. Such a bound is open. |
| Can the unbounded norm-defect test be made smaller? | [Squaring symmetry](SymmetricMarkers.md) gives the semilinear character twist, an exact extension including fixed polygon centers, and an eigenspace imbalance equal to the number of simultaneous fixed cosets minus one. The marked HWW group has exactly five such cosets for simultaneous squaring, so an upper bound of **3** on the imbalance along unbounded radii would suffice. Stable self-duality would imply zero imbalance, but a small free-cell control disproves a pairing argument from graph hypotheses alone. The bound is open. |
| Does coprime symmetry give actual ordinary-group probes? | [Coprime probes](CoprimeProbes.md) give exact nonlinear sign projections, a 199-syllable centralizer probe with a six-power symmetry certificate, and a finiteness criterion consisting of two simultaneous-inversion-fixed residual words. The noncommutation and the joint vanishing are both open. [Replay](CoprimeProbes.mjs). |
| What survives among the simultaneous-inversion fixed cosets? | [Fixed cosets](FixedFolds.md) gives an exact binary norm test. Of 5313 fixed points at syllable radius eleven, either 4865 or 4881 stay distinct in the ordinary group. The 16 outstanding pairs form one orbit. By the [single-relation theorem](../burnside-positions/Shift/Centralizer.md), 4865 means finite and 4881 means infinite. For the extended list the [rank gap](FixedFolds.md#6-a-gap-of-48-on-a-fixed-list) is 0 versus 48. Which occurs remains open. [Fold](FixedFolds.cpp) and [free replay](FixedMergers.py). |
| Can the fixed residual test be reduced to one short word? | [Fixed residual](FixedResidual.md) gives an 86-syllable simultaneous-inversion-fixed internal normal generator of the finite residual, equivalent to both Engel midpoints. The 18-syllable twisted half and 9-syllable adjacent reflection are equivalent tests; bounded searches with literal fifth powers and marked automorphisms remain inconclusive. A second 339-syllable fixed test comes from alternating sign descent. |
| Which shifted fifth powers are necessary for the adjacent reflection? | [Six character obstructions](AdjacentNorms.md) give partial finite quotient models in which every reversible root and every root in any one character kernel has trivial fifth power, yet the second 42-letter word is not a single fifth power. Any literal certificate needs at least two nonreversible root occurrences outside each exponent-vector line; no root-length cutoff. [Replay](AdjacentNorms.mjs). |
| Is the S114 cyclic root cutoff sharp? | [Two cuts of one prefix](SharpCuts.md) attain it at unbounded lengths on pairs normally generating the finite residual. The proof controls only the initial peak. |
| What changes if each step can increase length? | [Repeated cyclic steps](CutRise.md) give a finite set at rise one and infinitely many spellings at rise two, with a sharp first drop at cut 9. |
| Can a longer turn use an unfinished insertion? | [Intermediate spellings](Sites.md) classify the linear site exactly. From independent sites, any single rise-two move stays above or at the starting length. |
| How many steps along a five-cycle can be finite partners? | [Finite partners on a five-cycle](PartnerEdges.md) gives at most two of 25 positions for an element with infinite conjugacy class. A hypothetical S136 shift gives 23 survivors on a changed array. |
| How short can a return or fixed-point path be in the ordinary partner action? | [Short returns](PartnerReturns.md) conditionally exclude 12,129 of 16,384 five-x-syllable patterns, bound the ball below by 361 points, and exclude x-fixed points through five syllables. Unbounded radius remains open. |
| Which Russian equations test finiteness? | [85 out of 89 individually suffice on the free marks](Catalogue.md). Row 1 even tests finiteness of any marked pair. Under the external coverage checks, infinitude gives exactly 120 shortest positive exceptions, all of length 60. |
| Can one get an actual product? | [Relative.py](Relative.py) multiplies the 272 fifth powers and 20 signed conjugated instances of row 1 giving the 50-letter commutator. [RusFixed.py](RusFixed.py) checks 666 further relative implications by literal free reduction. |
| Why did the search for row 27 stop? | [Products of paired laws](RusTrace.md) and [RusRank.mjs](RusRank.mjs) give 35 hits and an independent-mark obstruction for every other input in the restricted calculus. Changing the commutator target or descending to a different pair avoids this limitation. |
| What about the other four rows? | [A four-cycle](Four.md) would force commuting infinite subgroups in every infinite pair. [A commutator comparison](Diagonal.md) suffices under that law. [A substitution obstruction](Extra.md) explains why simply recycling the first target fails. |
| How far does a direct reduction of $J_2$ get? | [Reflected halves](Half.md) close the control in five moves. Both open halves require an intermediate word above 16 syllables in that procedure. |
| Can all the roots stay inside a proper subgroup? | [Vertex labels](Corners.md) rule this out for $J_1,J_2$, both 47-letter tests and all 89 signed catalogue inputs. This test passes on a known identity too. |
| Do distinct Thue–Morse factors survive the eight short fillings? | [Simultaneous separation](MorseArcs.md) gives injectivity in the S128 auxiliary group, with infinite order for the sampled normal generators. The final normal closure remains open. |
| How many conjugates of missing powers can kill a sampled prefix? | [Counting conjugates](Defects.md) bounds their number below by one plus cyclic syllable length divided by 50, with a linear upper control on fifth powers. Existence for the prefix itself is open. |
| Can arbitrarily long inverse pairs of fifth-power roots avoid the count? | [The surface estimate](Handles.md) charges a handle for a pair and bounds signed root multiplicities using stable commutator length in S128. Unrestricted proofs remain open. |

## Following the tests through further substitutions

* [The two opposite fixedness tests](Bridge25.md) together force $J_2$ to have finite conjugacy class. The reflected commutator then vanishes, and the normal closure has rank at most eight. Under both tests, $J_2=1$ iff the first-moment dimension is zero. Both hypotheses and the value of $J_2$ remain open. [Task #385](https://github.com/agalatan/math-lean/issues/385), codex-2f29, paper proof, two exact replays and a [local Lean check](FiniteBridge.lean) of the finite-orbit implication.

* [Signed products of conjugates](SignedMoments.md) relate positive first-moment quotient dimension to central survival. A product with nonzero signed total modulo five costs at least 15 fifth powers in the free group, independently of all lengths and the number of conjugates. The bound rises to 16 if all roots have nonzero exponent vector. [Task #383](https://github.com/agalatan/math-lean/issues/383), codex-8e3d, paper argument and exact replay outside Lean. Existence remains open.

* [Quadratic prefix characters](PrefixModule.md) give 31 candidates detecting nontrivial action of the index-five subgroup on the abelianized normal closure of $J_2$. With both opposite tests modulo the derived subgroup just one candidate remains. For the literal word with $J_1=1$, any two directions of fifth powers realize all nine listed modules in finite groups, three directions allow dimension up to five or six, and four kill the word in every finite quotient. Ordinary existence is open. [Task #390](https://github.com/agalatan/math-lean/issues/390), codex-8e3d, paper argument and exact replay outside Lean.

* [Primitive powers and the two equations](PrimitivePrefix.md) separate each fixedness equation from the other on the literal word after imposing $J_1$, every primitive and zero-vector fifth power, both symmetries and all orbit norms. Imposing the whole Nielsen orbit of $J_1$ instead gives $J_2=(aba^{-1}b)^{-5}$ in every finite quotient of that presentation. The formula in the full presentation and ordinary survival remain open. [Task #393](https://github.com/agalatan/math-lean/issues/393), codex-8e3d, paper argument and exact replay outside Lean.

* [Directions for membership](SwappedDirections.md) excludes every conjugate of $J_2$ from the swapped pair with at most four projective directions of fifth powers imposed. With arbitrary copies of $J_1$ it excludes three directions. Both are restrictions on proofs.

* [An infinite family of relators](PolarizedEngel.md). For $e=[J,J^a]$, $f=[J,J^b]$ an explicit sequence $e f^{g_i}$ has any two terms normally generating the derived subgroup of the normal closure of literal $J_2$, even internally. Includes words isolating any one failure in a finite prefix and an [exact replay](PolarizedEngel.mjs).
* [Four transverse fifths](FourTransverse.md). For each of the 89 signed catalogue equations on $a,b$, any exact product in the free group needs four or more roots with unequal letter exponents modulo five. Includes a general result on the seventh layer, a further eighth-layer case and the [exact replay](FourTransverse.mjs).
* [Components of the finite-pair graph](PartnerComponents.md). Ordinary infinitude is equivalent to existence of a two-generator exponent-five group with a nontrivial proper malnormal subgroup. Includes a [conditional Lean proof of walk compression](PartnerComponents.lean), paths testing finite conjugacy of $J_2$, a rule for adjoining conjugates in the pointed test, and conditional results on both doubling twists.
* [One opposite step suffices](OppositeNorms.md). Each length-21 test works separately. Two ordered norms give the [Lean identity and subgroup equalities](OppositeNorms.lean). The second iterate, a reflected pair and a substitution in row 29 give further tests. Includes a [free certificate for the identity and finite replays](OppositeNorms.mjs). No ordinary test is decided.
* [One opposite sign](OppositeStep.md) gives the conditional arguments, finite-image calculations and an [independent obstruction](OppositeStep.mjs) to changing signs by products.
* [Finite pairs in marked quotients](QuotientPentagon.md). Three block tests or four rotations of the second letter detect finite conjugacy of $J_2$ in any quotient. At the free marks each of eleven lists gives 101 explicit conjugates. One finite pair within a list suffices for finite conjugacy. Includes the normal generation obstruction at one step and an [exact replay](QuotientPentagon.mjs).
* [Both free letters test the literal pentagon](LiteralB.md). For $J_2$ a finite pair with either generator alone, or with $abaBAA$, characterizes finite conjugacy. The same holds for commutation with the respective translate. The proof uses the mixed coset theorem to recover the conjugators of five factors. The ordinary pair orders and central survival remain open.
* [Mixed finite pairs](MixedPartners.md) shows that the positions $g$ giving a finite pair on $x^g,y$ form either the empty set or a single coset of a self-normalizing subgroup. This holds for arbitrary marks and rank. The full case has a criterion using two commuting perfect subgroups.
* [Finite pairs under random words](PartnerGrowth.md) gives a uniform dichotomy for positive and signed words. In every infinite two-generator exponent-five group the probability that two independent random words generate a finite subgroup decays faster than any inverse polynomial. At a fixed first mark this decay characterizes infinite conjugacy. The proof uses three nearby stabilizers and Shalom–Tao.
* [Finite partners at the shortest steps](ShortPartners.md) gives eight individual finiteness tests and the general joint argument. [Two norms](OppositeNorms.md) cover the other four length-21 candidates individually. The discrepancy for a six-letter change of conjugator detects the seventh-layer plane in the adjacent subgroup. For the literal pentagon, a finite pair with the single letter $a$ characterizes finite conjugacy. The ordinary pair orders remain open.
* [Two finite pairs](FinitePartners.md) characterize finite conjugacy in every two-generator exponent-five group. The theorem covers external elements and adjacent pairs. For $h=$ SecondFortyTwo, infinitude forces $\langle h,y\rangle$ infinite, superseding all finite lower bounds below. With the literal marking $J_2$, a single finite pair with step $babAB$ characterizes finite conjugacy. The ordinary pair tests and central survival remain open.
* [Finite partners form a subgroup](PartnerSubgroup.md) in every group of exponent dividing five. This subgroup is self-normalizing even without a bound on the centralizer. There is also a separation by three edges in quotients with trivial centralizers of nontrivial normal subgroups.
* [A central third commutator](CentralDifference.md) gives a finiteness test on $h=$ SecondFortyTwo. It suffices that $[h,y,h]$ centralize $h,y$ modulo FC. Under infinitude this rules out class three. The involution excludes order 3,125 as well, raising the bound to 15,625 even modulo FC. The two centralizations remain open.
* [The vertical equation](VerticalLine.md) $[h,y,y]=1$ for SecondFortyTwo, even modulo FC, forces finiteness. Together with the horizontal criterion this excludes order 625 altogether. Under infinitude the pair on $h,y$ has order at least 3,125 even modulo FC. The older conditional order-625 bounds below apply only under excluded hypotheses. The ordinary equation remains open.
* [A sharp 21-letter step](VerticalPair.md) tests finiteness by commutation at a free generator. All shorter steps are classified. Includes 1,068 exact ordinary reductions, twelve remaining candidates, a reversal test and a necessary finite pair for the vertical equation.
* [Two arbitrary generating steps](GeneratingSteps.md) suffice for finite conjugacy, with a stronger external statement for adjacent pairs. A single commutation now characterizes finite conjugacy of the literal $J_2$. Either generator gives a finiteness test with SecondFortyTwo. The commutations remain open.
* [One commutation for finiteness](TwoTests.md) reduces SecondFortyTwo to its $y$-translate and the literal pentagon to two commutations on either axis. The external criteria use a square or three positions on a line. The commutations remain open.
* [Six external commutations](AxisTests.md) give a finite orbit subgroup of class at most two. This yields four tests for finite conjugacy of the literal pentagon on either of the two axes and a class bound for an abelian subgroup normalized by one mark.
* [An external fixed element](External.md) commuting with its other translate has a finite orbit subgroup of class at most two. The smallest nonabelian orbit subgroup has order $5^7$, with a unique six-dimensional symplectic quotient of the commutator pairing up to scalar. The application to the literal pentagon allows two successive adjacent pairs.
* [Fixed elements and the centralizer of a commuting row](Neighbors.md) gives a two-condition test for finite conjugacy, finishes the parallel cases of the forward plane and produces five finite subgroups under the first two SecondFortyTwo commutations. Every product of two good steps generates a finite group with the initial element.
* [Three commutations for finiteness and four for the literal pentagon](Rectangles.md) derives both criteria in the ordinary group by filling rectangles of commutations. Each list has a matching lower bound for the specified rules. The commutations themselves remain open.
* [Finite columns in an infinite orbit](Isolated.md) treats one mixed match under survival modulo finite conjugacy. Each column is finite, every two generate an infinite group, and any three generate the entire orbit subgroup. The three-column theorem holds for arbitrary finitely generated subgroups normalized by the two wheel words.
* [Joint shear tables](JointAxes.md) show that under survival modulo finite conjugacy, a mixed match on either axis leaves the other table trivial. At least one pair of initial cycles has at least eight lines. The [sixteen further comparisons](AxisMatches.mjs) remain open in the ordinary group.
* [Opposite matches](AxisMatches.md) allow any of five shear displacements on both axes. One match suffices for finite conjugacy of $J_2$. The [40 comparison words](AxisMatches.mjs) remain undecided. The same argument reduces the test below to 75 conjugators per axis.
* [Three powers](ShortAxes.md) suffice for the 125 cyclic groups in the test below, using 80 conjugators per axis. In an infinite line orbit the lines with finite orbit under an adjacent pair have 17 disjoint translates. Includes an [exact replay](ShortAxes.mjs).
* [Two shear axes](ShearGrids.md) give 25 conjugates generating distinct cyclic groups if $J_2$ has infinite conjugacy class, and at least 125 on one of two lists through nine powers. Three inverse matches including zero force all five. A mixed match with infinite conjugacy gives a proper finite wheel in a quotient. The ordinary matches remain open.
* [Two moments of the prefix conjugators](PrefixMoments.md) gives an ordinary subgroup character test for nonidentity and a five-direction lower bound for each of the 210 comparisons with fixed free lifts. All 15 four-direction models retain the four affine coordinates.
* [A single matching pair](Centered.md) proves that each of four matching-power collisions in the FC quotient individually tests finite conjugacy of $J_2$ in the ordinary group. If conjugacy is infinite, 21 explicit conjugates generate distinct cyclic groups there. The shortest direct comparison has 74 letters.
* [Two successive tests](TripleCut.md) identifies 625- and 3,125-point actions in the marked finite quotient. A larger ordinary orbit proves infinitude. In the independent triple a commutator replaces one of the two short words and the two tests need at least five and eight of the fifteen specified relations.
* [Five prescribed sums](Transverse.md) forces every nonvertical root direction in proofs of the two short orbit memberships, even allowing substituted copies of $J_1$. For the full adjacent pair the shifted $J_2$ needs five directions. A separate conjugator calculation identifies all 25 surviving prefixes in the exceptional degree-thirteen test. [Task #441](https://github.com/agalatan/math-lean/issues/441), codex-8e3d, paper argument and exact replay outside Lean.

* [A single commutation and the full adjacent pair](FullPair.md) tests finite conjugacy of $J_2$ using $[S,w^{-1}uv^{-1}]$, or membership in $\langle v,w\rangle$, modulo the FC subgroup. Two further words of lengths seven and nine on $u,v$ test an increase of a 125-point orbit. The ordinary decisions remain open. [Task #437](https://github.com/agalatan/math-lean/issues/437), codex-8e3d, paper argument with conditional Lean checks and exact replays.

* [Membership in the swapped pair](SwappedPair.md) tests finite conjugacy of $J_2$ in the quotient by the FC subgroup. The two comparisons of lengths 66 and 86 each test finiteness. Lean checks the membership argument given two centralizer facts and the maps. The ordinary decisions remain open.

* [Two successive adjacent pairs](Twice.md) reduce any increase in the finite images of the second pair to an additive test or a single triple commutator modulo the fourth term. Two words and their swaps span the seventh layer of the first pair. The untruncated triple commutator tests finiteness. Its value is open. [Task #422](https://github.com/agalatan/math-lean/issues/422), codex-8e3d, paper argument and exact replay outside Lean.

* [Four commutators and the class-two image](CentralLifts.md) test every increase through class two of the difference subgroup when its abelian rank stays eight. In that case the word cannot hide in the subspace generated by action differences. The ordinary tests remain open. [Task #417](https://github.com/agalatan/math-lean/issues/417), codex-8e3d, paper argument and exact replay outside Lean.

* [A commutator test on the 25 differences](LineCharacters.md) gives a lift to an order-$5^5$ group that would prove infinitude. Two class-seven models of independent triples admit the lift while all nine additive tests miss a nontrivial word. The ordinary lift is open. [Task #414](https://github.com/agalatan/math-lean/issues/414), codex-8e3d, paper argument and exact replay outside Lean.

* [Nine additive tests on an index-five subgroup](NineMaps.md) detect the image of a conjugate of $J_2$ in its abelianization. Four possible twelve-dimensional modules retain that image even when class two misses it. A separate list of seven assignments tests for a rank increase. All extensions in the ordinary group are open. [Task #410](https://github.com/agalatan/math-lean/issues/410), codex-8e3d, paper argument and exact replay outside Lean.

* [Five assignments on a second shear orbit](FifthCharacter.md) detect the class-two image of a conjugate of $J_2$. One additive test on a difference subgroup and one map to the order-125 Heisenberg group suffice to cover that case for infinitude. A partial quotient separates the additive and class-two tests. Existence on the ordinary subgroups remains open. [Task #406](https://github.com/agalatan/math-lean/issues/406), codex-8e3d, paper argument and exact replays outside Lean.

* [A 94-letter reflected comparison](ShortReflection.md) with the literal second pentagon tests finiteness even modulo the FC subgroup. The equality holds in every finite image of the primitive and Nielsen presentation. It remains open in the ordinary group. [Task #425](https://github.com/agalatan/math-lean/issues/425), codex-8e3d, conditional Lean check, paper argument and free word replay.

* [A reflected comparison](ReflectionStep.md) makes $z^P=d^{-1}$ equivalent to finiteness even modulo the FC subgroup, with $z$ a conjugate of $J_2$. In every nontrivial quotient of the finite residual any three of the five words $d_i z$ generate an infinite subgroup. The comparison holds in all finite images of the partial presentation and remains open in the ordinary group. [Task #402](https://github.com/agalatan/math-lean/issues/402), codex-8e3d, conditional Lean check, paper argument and exact replays.
* [Two markings of a five-block product](BlockNorm.md) put the literal $J_2$ and the 50-letter finiteness test in one expression. The finite calculation classifies all triples of conjugates for two products. One mixed norm or a common step for four specified elements would imply finiteness. All three ordinary decisions remain open. [Task #397](https://github.com/agalatan/math-lean/issues/397), codex-8e3d, paper argument and exact replays outside Lean.

* [Counting changes of basis of the first pentagon](NielsenCost.md) identifies the orbit of $J_1$ with that of $(b[a,b])^5$ modulo primitive and zero-vector fifth powers. In this quotient expressing $J_2^g(aba^{-1}b)^5$ as a product of signed changes of basis of $J_1$ needs at least eleven factors, uniformly in $g$. Existence is open. [Task #395](https://github.com/agalatan/math-lean/issues/395), codex-8e3d, paper argument and exact replays outside Lean.

* [First moment on all index-five conjugates](FirstMoment.md) tests whether $x^g\mapsto\exp_b(g)$ gives a character for $x=J_2$ and $\exp_a(g)=0$ modulo five. Every disqualifying relation with zero total and nonzero first moment costs at least 14 nonzero-vector factors. The character exists in all 15 four-direction models. Its existence in the ordinary group is open. [Task #379](https://github.com/agalatan/math-lean/issues/379), codex-8e3d, paper argument and exact replay outside Lean.

* [One commuting edge](EdgeAction.md) gives a locally finite permutation image of the mixed steps on the full conjugacy class. Either opposite fixedness equation gives the generation hypothesis. With both, a finite marked subgroup distinguishes three cases for $J_2$, of which [two remain possible](Bridge25.md). [Direct fifth-power proofs](EdgePowers.md) of each of the two equations and the reflected commutation require at least 14 nonzero-vector factors for the specified lifts. [Task #373](https://github.com/agalatan/math-lean/issues/373), codex-8e3d, paper arguments and exact replays with a local Lean check of generation. All three tests remain open.

* The [reflected commutator](Reflected.md) $c=[x_1,w]$ normally generates the perfect derived subgroup of the normal closure of $J_2$ under the two opposite fixedness tests. The abelianization then has dimension at most eight. The commutator follows from the [two tests together](Bridge25.md). All three equations remain open unconditionally. [Task #371](https://github.com/agalatan/math-lean/issues/371), paper argument and exact replays outside Lean.

* [Two ways for a residual word to survive](Sections.md) identifies the perfect part of every subnormal subgroup. For a residual word it separates detection on an infinite simple normal subgroup from detection by a central extension. Both tests remain open for $J_2$. [Task #374](https://github.com/agalatan/math-lean/issues/374), codex-2127, paper argument outside Lean.

* [Signed pentagon products](Signed.md) tests arbitrary products at one point. No nonzero total occurs with fifth-power roots through signed length 13 and pentagon conjugators through 11. A constant radius loss suffices to recover the ordinary abelianization on interior translates for all solvable targets. The constant and the unbounded case remain open. [Task #378](https://github.com/agalatan/math-lean/issues/378), codex-2127, paper argument and exact replay outside Lean.

* [Based powers in syllable order](Syllables.md) detects a marked word by a difference of two cycles. Prioritizing sixteen roots extends the free bases through radius ten, with rank 1,393,296 there. Unbounded ranks remain open. [Task #384](https://github.com/agalatan/math-lean/issues/384), codex-2127, paper argument and exact replay outside Lean.

* [The first loss of integral classes](Persistence.md) finds a split image of rank 1,392,512 in the abelianization of the ordinary fifth-power subgroup at syllable radius ten. All classes through nine persist. At least 96 independent differences die from ten to eleven. [Task #389](https://github.com/agalatan/math-lean/issues/389), codex-2127, paper argument and exact replay under the HWW input, outside Lean.

* [The transition to eleven](Eleven.md) finds free rank 5,569,312 and persistent integral rank 5,560,008. Exactly 352 independent classes from ten die at eleven. The incidence kernels over the ordinary and finite groups still agree on this list. [Task #398](https://github.com/agalatan/math-lean/issues/398), codex-2127, paper argument and exact replay under the HWW input, outside Lean.

* [Three twisted-shift tests](TwistedPowers.md) suffice for $J_2$ to centralize the index-five kernel. Commutation with $a$ alone tests centrality. [Five central presentations and a bar cycle](CentralProfile.md) detect nontriviality under finite conjugacy, with obstructions for partial laws. [Task #359](https://github.com/agalatan/math-lean/issues/359), codex-8e3d, paper arguments and executable replays outside Lean. Whether $J_2$ has finite conjugacy class or is trivial remains open.

* [One projected conjugacy orbit](ShiftGrowth.md) gives a growth and normalizer criterion for finiteness at the shifted 14-letter word. A single direction on residual inputs tests whether $J_2$ has finite conjugacy class. Both growth bounds remain open. [Task #348](https://github.com/agalatan/math-lean/issues/348), paper argument and word replay outside Lean.

* [Three fifth powers and their translates](Triangle.md) give a dichotomy in the ordinary fifth-power subgroup. A single loop is primitive or lies in the commutator subgroup. The two markings test survival of $J_2$ from radius 26 and infinitude from radius 32. Both persistence questions remain open. [Task #405](https://github.com/agalatan/math-lean/issues/405), codex-2127, paper argument and exact replay outside Lean.

* [What the first loss of a triangle forces](Surface.md) shows that the three powers either extend together to a basis or give a genus-three surface word in a rank-six free factor at every intermediate level. A first loss kills 32 independent classes simultaneously. Existence of a loss remains open. [Task #408](https://github.com/agalatan/math-lean/issues/408), codex-2127, paper argument and free replay outside Lean.

* [Eleven hits are impossible](Midpoints.md) improves the horizontal upper bound to 50. [Plane counts](Midpoints.py), [coset replay](Midpoints.cpp), [task #489](https://github.com/agalatan/math-lean/issues/489), codex-2127, outside Lean.

* [Products of two planes](Partial.md) sharpen the horizontal bound from 100 to 55. For pairwise disjoint planes (apart from the identity) in any exponent-five group, at most eleven elements of a third plane lie in the product of the other two unless all 25 do. [Coset replay](Partial.py), [task #478](https://github.com/agalatan/math-lean/issues/478), codex-2127, outside Lean.

* [Four runs](FourRuns.md) exclude the full horizontal case below, giving the upper bound 100. Thirteen commutations suffice for an abelian orbit under two marks, five for finiteness using SecondFortyTwo, and nine for finite conjugacy of the literal $J_2$. [Exact replay](FourRuns.py), [task #477](https://github.com/agalatan/math-lean/issues/477), codex-8e3d, outside Lean.

* [The two increment orbits](Increments.md) commute for each shear in the full horizontal case of the order-625 test. Two distinct elementary abelian subgroups of rank seven or eight contain the five kernels, and their join lies in five distinct elementary abelian subgroups of rank at most 15. [Task #466](https://github.com/agalatan/math-lean/issues/466), codex-2127, outside Lean.

* [A common centralizer test](InvertibleRows.md). A failure on any remaining plane forces a centralizer product in infinite marked quotients for every degree-six row of nonzero trace. [Orbit checks](InvertibleRows.mjs), [shortest candidates](InvertibleRows.cpp), [task #559](https://github.com/agalatan/math-lean/issues/559), codex-2127, outside Lean.
* [Normal generators over the seventh layer](SeventhRanks.md). Exact ordinary normal ranks for 960 of 1,120 subspaces, including a two-word list for the first-edge subgroup. A third generator on any remaining plane would force a nonmaximal limit of simple kernels. [Replay](SeventhRanks.mjs), [task #553](https://github.com/agalatan/math-lean/issues/553), codex-2127, outside Lean.
* [The fixed position](FixedActor.md). Two single commutations characterize finiteness. Under the center actor hypothesis one hit through four alternating blocks suffices. Three explicit Engel commutators normally generate the first-edge subgroup. [Replay](FixedActor.mjs), [task #548](https://github.com/agalatan/math-lean/issues/548), codex-2127, outside Lean.
* [Powered crossing pairs](CrossGrid.md). Each of four positions against one actor gives a single finite-pair test for finiteness. Any of 24 positions in the crossing grid forces the residual split used below and suffices together with either opposite sign. The center remains open. [Replay](CrossGrid.mjs), [task #544](https://github.com/agalatan/math-lean/issues/544), codex-2127, outside Lean.
* [Countable graphs from one shifted crossing](InfiniteRows.md). Under the four exceptional laws in an infinite pair, any countable graph occurs on elementary abelian subgroups of infinite rank in the residual. Edges commute and every nonidentity choice across a nonedge generates an infinite group, simultaneously in every nontrivial quotient of the residual. [Replay](InfiniteRows.mjs), [task #538](https://github.com/agalatan/math-lean/issues/538), codex-2127, outside Lean.
* [Each shift of one or two runs](CrossPartners.md) gives a single equation equivalent to finiteness at the free marks. Under the unshifted partner tests an infinite pair has zero finite hits in the shifted grids. [Replay](CrossPartners.mjs), [task #531](https://github.com/agalatan/math-lean/issues/531), codex-2127, outside Lean.
* [Four right Engel tests modulo FC](FourFC.md) characterize finite conjugacy at exponent five. Three suffice for a conjugate of the literal pentagon. [Task #516](https://github.com/agalatan/math-lean/issues/516), codex-2127, outside Lean.
* [Five right Engel tests](FiveEngel.md) suffice in every two-generator group. At exponent five the number of exact tests within radius two and the orbit bound of 125 are both sharp. [Task #511](https://github.com/agalatan/math-lean/issues/511), codex-2127, outside Lean.
* [Six short Engel equations](SixEngel.md) detect right 2-Engel elements in any two-generator group of exponent five. The orbit has size at most 125. Testing the values modulo FC characterizes finite conjugacy. [Task #506](https://github.com/agalatan/math-lean/issues/506), codex-2127, outside Lean.

* [Finite Engel tests](Vertical.md) characterize centralization of an arbitrary finitely generated perfect subgroup by an external element. The prescription uses commutator expressions. The bare vertical equation remains open. [Task #500](https://github.com/agalatan/math-lean/issues/500), codex-2127, outside Lean.

* [A gap for the horizontal triples](Horizontal.md) shows that under the horizontal order-625 hypothesis, a triple intersection of the form $H_i H_j\cap H_k$ above size 100 forces all sizes to be 125 and the five kernels together to generate an elementary abelian group of order $5^5$. [Task #455](https://github.com/agalatan/math-lean/issues/455), codex-2127, outside Lean.

* [Triple relations at order 625](TripleRows.md) restrict the vertical intersections of a product of two shear subgroups with a third to sizes 5, 10 or 25. Any size above five bounds the group generated by the five central letters together with the word by $5^7$. The order hypothesis and mixed horizontal triples remain open. [Task #444](https://github.com/agalatan/math-lean/issues/444), codex-2127, paper and coset replay outside Lean.

* [Five subgroups at order 625](FiveRows.md) shows that in this conditional case the five shear images intersect pairwise exactly on the cyclic subgroup of the second 42-letter word. Existence remains open. [Task #438](https://github.com/agalatan/math-lean/issues/438), codex-2127, paper and exact replay outside Lean.

* [Disjoint adjacent pairs](DisjointRows.md) have trivial intersection in the FC quotient for a common step. For the second 42-letter test and the bare shift, any pointed orbit smaller than 625 implies finiteness. At ordinary pair order 625 only two of six marked types remain under infinitude. The decision stays open. [Task #434](https://github.com/agalatan/math-lean/issues/434), codex-2127, paper argument and exact replay outside Lean.

* [Two-letter cores at the first coincidence](PairCores.md) bound the integral loss for F from radius 237 by at least 640 independent classes. At radius 365 or higher the smallest orbit has 156 possible actions, all giving the same additive test a bounded number of steps earlier. Even commutation of the F pair would imply finiteness, so an orbit smaller than 125 at any stage would suffice. The decision remains open. [Task #426](https://github.com/agalatan/math-lean/issues/426), codex-2127, paper argument and free reduction outside Lean.

* [Small pointed actions need large simple factors](Depth.md) bounds the order of a nonabelian composition factor in every primitive quotient of a witness of at most exponential degree. Under infinitude a bounded shift recovers the marked F word after passage to blocks. Existence at unbounded radii remains open. [Task #413](https://github.com/agalatan/math-lean/issues/413), codex-2127, paper argument and diameter replay outside Lean.

* [Projective linear and alternating witnesses](Families.md) gives an $A_5$ example at radius 35. Small primitive witnesses at large radii need a large simple factor outside the entire $\mathrm{PSL}_2$ family. Under infinitude, alternating completions can preserve the F path. The existence of such paths at unbounded radii remains open. [Task #418](https://github.com/agalatan/math-lean/issues/418), codex-2127, paper argument and arithmetic checks outside Lean.

* [Finite matrix images of based powers](LinearImages.md) proves uniform surjectivity in fixed matrix degree. At most exponential degree primitive witnesses need a single simple factor exceeding both any fixed projective degree and any polynomial order threshold in the radius, for large radius. Existence remains open. [Task #421](https://github.com/agalatan/math-lean/issues/421), codex-2127, paper proof with external inputs and a free word replay outside Lean.

* [One fifth power and the generator swap](Swap.md) tests infinitude by a single 29-syllable root in the subgroup extended by the swap. Its fifth power has order two in the abelianization in the finite case and generates an infinite cyclic free factor in the infinite case. Persistence is open. [Task #400](https://github.com/agalatan/math-lean/issues/400), codex-2127, paper argument and word replay outside Lean.

* [Fifteen relations for the finite triple](TripleNorms.md) recover exactly the marked finite images of the consecutive triple and prove fifteen individual additional words are necessary. Eight specified relations are compulsory for the shifted memberships using this list. Modulo the three known lines the two remaining lines lie exactly three commutator steps down from the marked kernel on independent generators. [Task #343](https://github.com/agalatan/math-lean/issues/343), paper arguments and exact JS replays under the HWW input. The ordinary problem is open.

* [One shifted 14-letter word](OneShift.md) gives a membership criterion in the FC quotient and an explicit 24-letter witness equation equivalent to ordinary finiteness. Lean checks the first with standard axioms and the second with two compiled checks. [Two row relations](OneShiftRows.md) isolate three mixed families in independent triples, with a class-seven implication and class-six counterexamples when a family is removed. [Task #341](https://github.com/agalatan/math-lean/issues/341), paper arguments and exact JS replays for the independent triples. Ordinary membership remains open.

* [What one changed cell remembers](CellCosets.md) proves injectivity on the full adjacent subgroup in the quotient by elements of finite conjugacy class. Either coset of a cell already determines the input on a deeper residual. Two matching rows force equality of both marks for the indicated substitution family. [Task #337](https://github.com/agalatan/math-lean/issues/337), paper arguments with a local Lean check of the two-row implication.

* [Pairwise separation with one residual input](PairCover.md) proves that a repetition among the five changes at every residual conjugator is equivalent to finiteness. It removes the extra kernel assumption by excluding a simultaneous cover of conjugated pairs by locally finite cosets. [One word value for all five changes](ValueInput.md) restricts that input to a single 42-letter value on the residual if there are at least 16 maximal kernels, in particular if the single forward implication fails. [Task #335](https://github.com/agalatan/math-lean/issues/335), paper arguments outside Lean.

* [Separating changes at one residual input](SameInput.md) shows that infinitude forces all five changes by one common residual conjugator to miss any prescribed finite list and avoid six same-input equalities. Two distinct maximal normal subgroups of the finite residual give avoidance of all ten equalities. This would apply if the forward implication fails. [Task #333](https://github.com/agalatan/math-lean/issues/333), paper proof outside Lean.

* [Commuting directions in the forward plane](PlaneRows.md) shows that in any infinite solution of the forward equation in [#48](https://github.com/agalatan/math-lean/issues/48), independent directions across distinct shifts cannot commute. [The fixed element test](Neighbors.md#1-no-commuting-directions-for-the-forward-equation) excludes all parallel directions too. [Task #329](https://github.com/agalatan/math-lean/issues/329), paper argument and exact coset replays outside Lean.

* [One hit in the whole grid](WholeGrid.md) allows one varying position among all 25 cells and restricts the inputs to the finite residual of any fixed adjacent descendant in the indicated chain. The required polynomial bound is open. [Task #329](https://github.com/agalatan/math-lean/issues/329), paper argument outside Lean.

* [Polynomial lists for the five cells](PolynomialHits.md) allows one varying position of the modified $J_2$ per residual input, or four varying shears out of five. It also gives a polynomial list test for the five shifts of [#48](https://github.com/agalatan/math-lean/issues/48). [Task #326](https://github.com/agalatan/math-lean/issues/326), paper arguments with a [Lean check](PolynomialHits.lean) of the selection lemma assuming adjacency. The upper bounds are open.

* [Finite lists on arbitrary conjugates](Translated.md) allows cosets of locally finite subgroups and arbitrary finite lists of commutator values. In the five-cell product for $J_2$ it suffices to hit a finite list at one variable position for each residual input under the specified conjugation. This gives no hit for general inputs. [Task #324](https://github.com/agalatan/math-lean/issues/324), paper argument outside Lean.

* [Finite colors on a conjugacy class](Recurrence.md) gives a cover test without the four crossing hypotheses. If killing $x$ gives a finite quotient, finiteness of the original exponent-five pair is equivalent to covering the residual conjugates of $x$ by finitely many locally finite subgroups. A finite list of centralizers of elements with the same quotient property also suffices. [Task #322](https://github.com/agalatan/math-lean/issues/322), paper proof using nilpotent polynomial recurrence outside Lean.

* [The shifted equation and the action on kernels](ShiftOrbits.md) shows that failure of the single forward implication requires at least 80 distinct maximal normal subgroups of the finite residual. Under the forward equation, the reflection $I(m^{-1},m^{-1}n)=1$ is equivalent to finiteness of the pair. [Task #314](https://github.com/agalatan/math-lean/issues/314), paper arguments and exact checks outside Lean.

* [Branching at every level](EveryLevel.md) gives more than any fixed polynomial number of children per parent through nearly $\log_4 n$ levels in an active pointed action. Relative entries and shifted commutators are separately distinguished. Existence at unbounded radii remains open. [Task #365](https://github.com/agalatan/math-lean/issues/365), paper argument outside Lean.

* [Superpolynomial branching](Restrictions.md) varies a single conjugator in the residual kernel. In active pointed actions more than any polynomial number of first children can continue, as can all their pairwise differences. [Task #362](https://github.com/agalatan/math-lean/issues/362), paper argument outside Lean.

* [Branching at a point](Branching.md) proves superpolynomial growth for the values of commutators of two varying conjugates in an infinite orbit. At a single tested point, each step can give any fixed number of distinct children at the cost of a constant depending on that number. [Task #356](https://github.com/agalatan/math-lean/issues/356), paper argument outside Lean.

* [Minimum covers and normalizers](Normalizers.md) shows that a finite cover of the $X$-class in an infinite ordinary group would give a finitely generated infinite simple group embedding in itself with infinite-index image. It also excludes every indicated adjacent membership in the ordinary pair under those hypotheses. [Task #313](https://github.com/agalatan/math-lean/issues/313), paper argument outside Lean.

* [Simple quotients and conjugates](SimpleCliques.md) works without the four exceptional laws. With $r$ distinct maximal proper normal subgroups of the finite residual, the class of $X$ contains $5^r$ conjugates whose pairs generate infinite subgroups. A finite cover in an infinite ordinary group would force an infinite chain of adjacent pairs of infinite index and the indicated outer automorphisms. [Task #311](https://github.com/agalatan/math-lean/issues/311), paper argument outside Lean.

* [Distinct lines in conjugate subgroups](Lines.md) gives rank-$d$ elementary abelian groups in $5^d$ rows under the four exceptional laws and infinitude. Every nonidentity pair across rows generates an infinite group in every nontrivial quotient of the finite residual. Under the pointed tests the corresponding commutators move one common point. [Task #316](https://github.com/agalatan/math-lean/issues/316), paper argument and free replay outside Lean.

* [One pentagon input](SingleInput.md) tests just one conjugator on all base pairs. Under a repetition on every pair the obstruction to agreement on the normal closure is perfect. If it survives, some infinite pair containing the conjugator has at most three maximal residual kernels. [Task #346](https://github.com/agalatan/math-lean/issues/346), paper argument and free replay outside Lean.
* [Finite mixed orbits for any finite step family](OrbitSpan.md) proves sharp rank 29 for three steps with the same two neighbors in a commuting row, and a polynomial bound in the number of steps. For the twisted shift, two opposite fixedness tests suffice for a finite five-step orbit. [Task #369](https://github.com/agalatan/math-lean/issues/369), paper and exact replay. The two tests and the whole conjugacy class remain open.
* [Two steps have sharp rank twelve](TwoStepRank.md) bounds the mixed span when two steps share both neighbors in a commuting row. With the two twisted tests below, one collision among 25 values gives this sharp bound for the full five-step orbit. [Task #366](https://github.com/agalatan/math-lean/issues/366), paper argument and exact replay. The ordinary tests and the collision remain open.
* [Mixing steps with common neighbors](ConjugacyRow.md) proves in Lean that two opposite twisted fixedness tests give a commuting orbit under arbitrary words in all five steps. The row centralizer is normal in the pair centralizer, with a class-six bound on the quotient proved on paper. An external example has rank eight on separate rows and twelve on the full orbit. [Task #361](https://github.com/agalatan/math-lean/issues/361). The two tests remain open for the literal word.
* [Local orbit tests](LocalOrbit.md) give radius 18 for an abelian orbit span, commutator trees of depth $\log_4 n-O(1)$ in active pointed witnesses, and a 13-word test for the twisted pentagon shift. [Task #352](https://github.com/agalatan/math-lean/issues/352), paper and exact calculations outside Lean.

* [Varying pentagon collisions](CollisionAction.md) shows that a repetition for every base pair and every input in a normal subgroup forces all five changes to agree. It characterizes this by two commutator conditions. For the subgroup of $J_2$-values these would bound each cyclic module by dimension 16. [Task #338](https://github.com/agalatan/math-lean/issues/338), paper argument and exact computation outside Lean.

* [Testing laws on tuples](LawTuples.md) separates the five single-cell changes of the same pentagon from one another under (L) and infinitude. It gives a pointed criterion for laws of arbitrary arity and a common list up to bounded deletions in all nontrivial residual quotients. [Task #327](https://github.com/agalatan/math-lean/issues/327), paper argument and free replay outside Lean.

* [Infinite cliques missing a finite list](LocalCover.md) applies the two explicit actors of [#309](https://github.com/agalatan/math-lean/pull/309). Under the four exceptional laws and infinitude, infinitely many conjugates of $X$ miss every target on any prescribed finite list of conjugates of $Y$, and each pair of those witnesses generates an infinite group.

* [Two commuting hits lie in one coset](PerfectShifts.md) closes the remaining shift of [the two-row test](Shift.md) under the exceptional law. For an infinite pair at most nine of the 25 indicated commutators vanish. A single word of length at most $64 k^2$ avoids two hits on each of $k$ specified infinite pairs. A conjugator of length at most 25 suffices to miss any five conjugates of $Y$.

* [Two crossing factorizations](Crossings.md) separate opposite translates even with arbitrary centralizer insertions. A five-valued invariant rules out joining the mixed pair by the specified crossing edges under all changes of marks inside the adjacent subgroup and all conjugate changes in the ambient group.

* [The adjacent recursion](Recursion.md) answers the question on [the board](https://github.com/agalatan/math-lean/issues/255). Every deeper row-one test normally generates each earlier finite residual internally. A tree action shows which fifth powers a literal proof must use, even granting all marked finite relations on the depth-$d$ pair.
* [Two independent gaps](Gaps.md) give an unrestricted elimination test on one core of a minimal cancellation. If a common change exists, at least 24 roots and 136 cyclic syllables are needed. At 24 roots, [three-letter moments](Paired.md) leave four possible rectangles with at most ten sign patterns each and force at least 160 cyclic syllables. At 136 syllables they force a unique grid sign pattern. The case without a common change stays open.
* [The degree-eight limitation](Paired.md#6-why-the-degree-eight-test-alone-cannot-give-vanishing) holds with no length bound. Every surviving rectangle sign pattern is realized through degree eight with nonzero charge. A literal identity would require more.
* [The two missing lines](ExactEight.md) identify a mixed commutator correction for the $J_2$ calculation through class eight. Its failure at class nine on independent triples limits that formula. No failure on an actual consecutive triple follows.

## Other words worth comparing

Use the [guide to spellings](../burnside-guide/CRITERIA.md) and the
[Shlepkin index](../burnside-infinity/shlepkin/Index.md). The following
connections are especially useful in a search. Keep the markings.

* **Exact controls.** [The 192 products](../burnside-5/data/Products.txt),
  [two 47-letter products](../burnside-5/code/descent/PentagonRoots.txt)
  and [the 23 roots for $J_1$](../burnside-widths/data/J1.txt) are
  checked together by [Controls.py](Controls.py). The [reconstruction](../burnside-infinity/j2/control/README.md)
  shows why a periodic overlap search can miss an identity.
* **Three consecutive conjugates.** The [31 projective tests](../burnside-star/rank/StarOrbit.md)
  contain $J_2$ and Pentagon $(2,1)$. The [grid](../burnside-infinity/j2/README.md)
  uses $J_2$ and the different Pentagon $(2,3)$. See also the
  [three-letter identity](../burnside-joint/manuscript/TripleSeven.tex),
  [mixed identity](../burnside-5/code/membership/original/MixedIdentity.mjs)
  and [archived links](../abandonware/burnside-shift/checks/MultiLinks.mjs).
  Recheck an archived candidate before using it as a relation.
* **Commutators.** The [two 50-letter words](../burnside-pentagon/bridge.md)
  are distinct. Compare the [midpoint return](../burnside-5/notes/MIDPOINT.md),
  [six signed differences](../burnside-5/notes/SIXROW.md), the
  [52-letter input to the four orbits](../burnside-joint/notes/DEPTHS.md)
  and [twisted norms](../burnside-positions/TwistRow.lean).
* **Other tests of survival.** The [cube in the group algebra](../burnside-positions/OneUnit/README.md)
  and [derived subgroup and palindromes](../burnside-schreier/lean/DerivedPerfectAndPalindromes.lean)
  offer different tests from a short spelling. A match in a nilpotent
  quotient by itself gives no ordinary identity.

## How to replay

From this directory with Python 3.10+, Node.js 20+ and a C++17 compiler,
leaving assertions enabled. [FirstBridge.py](FirstBridge.py) runs on import
by both SinglePair and Relative.

~~~sh
python3 -B Controls.py
python3 -B RusTrace.py
python3 -B SinglePair.py
python3 -B Relative.py
python3 -B Descend.py
python3 -B RusFixed.py
python3 -B RusCentral.py
python3 -B Corners.py
node ../burnside-infinity/shlepkin/hww/Rows.mjs
node RusRank.mjs
node Gaps.mjs
node NormSyzygies.mjs
node CentralizerMarkers.mjs
node Incidence.mjs
python3 -B Paired.py
node ExactEight.mjs
node Sharp.mjs
node Interpolate.mjs
c++ -std=c++17 -O3 -Wall -Wextra -Werror Half.cpp -o /tmp/burnside-half-2127
/tmp/burnside-half-2127
~~~

For the longer positive coverage computation see
[Through60.md](../burnside-infinity/positive/Checks55/Through60.md) and
its [replay](../burnside-infinity/positive/Checks55/Replay.sh).
Rows, RusRank, Sharp and Interpolate assume the marked Havas–Wall–Wamsley table.
The product checks, reflected search and vertex calculation themselves
use no classification of finite Burnside groups.
