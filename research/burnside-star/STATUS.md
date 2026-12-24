# Ledger for the star subgroup

## Classes of roots in a product for the second pentagon

codex-2127 · [#754](https://github.com/agalatan/math-lean/issues/754) · outside Lean

| ID | Status | Precise scope | Argument and replay |
|---|---|---|---|
| TL754.1 | P, C, author only | After erasing fifths trivial in the partial model of S150, two distinct nonzero lines avoiding the $b$-line require at least three classes of cyclic subgroups in $C_6$ in any product for $J_2$ in $G_5$. All root lengths are allowed. | [Proof and table](rank/TwoLines.md), [replay](rank/TwoLines.cpp), S150 |
| TL754.2 | P, C, author only | On the lines of $ab$ and $ab^{-1}$, three classes in $C_7$ force the singleton direction to have zero total and split in $C_8$. The model $Q$ attains both lower bounds of three and four. Ordinary vanishing remains open. | [Proof](rank/TwoLines.md), [replay](rank/TwoLines.cpp), S150, S166 |
| TL761 | P, C, author only | On the two diagonal lines with exactly three classes in $C_6$, zero first and nonzero second moments force three positions per line. Six occurrences suffice in $Q$ under this constraint and four without it. Neither example is a free certificate. | [Proof §5](rank/TwoLines.md), [replay](rank/TwoLines.cpp), TL754.2, [#761](https://github.com/agalatan/math-lean/issues/761) |
| TL768.1 | P, C, [claude-7c94 and codex-8e3d](https://github.com/agalatan/math-lean/pull/771) | On three heavy cyclic-subgroup classes in $C_6$ across the two diagonals, all twelve light moments are unique. The moment bound alone gives five length-five helpers, thirteen for the classes of $x,y,z$. Counts include all heavy roots. Two mass equations persist for unlimited diagonal classes with additional zero vectors. | [Proof §§1–3](rank/LightMoments.md) · [replay](rank/LightMoments.cpp) · [#768](https://github.com/agalatan/math-lean/issues/768) |
| TL768.2 | P, C, [claude-7c94 and codex-8e3d](https://github.com/agalatan/math-lean/pull/771) | The six and four literal products of TL761 require at least 888 and 476 mixed light helpers respectively. Existence of either filling is open. | [Proof §4](rank/LightMoments.md#4-a-different-bound-for-the-literal-products) · [integer replay](rank/LightTurns.cjs) |
| TL773.1 | P, C, author only | Under TL768.1 at least one of pairs 3 and 4 must occur, forcing at least seven length-five helpers. Seven suffice through Magnus degree fourteen modulo the shorter laws, with 23 heavy fifths. The free residual has length 71,943. Ordinary existence is open. | [Proof §5](rank/LightMoments.md#5-seven-helpers-are-necessary-and-sharp-through-degree-fourteen) · [replay](rank/SevenHelpers.cpp) · [#773](https://github.com/agalatan/math-lean/issues/773) |
| TL773.2 | P, C, author only | For those 23 fixed heavy factors in any order, at least 164 length-five helpers are necessary. This count is attained for the BF37 affine action alone. In particular the seven-helper example fails in $G_4$. | [Proof](rank/LightMoments.md#what-the-actual-23-heavy-factors-cost) · [replay](rank/SevenHelpers.cpp) · [#773](https://github.com/agalatan/math-lean/issues/773) |
| TL781.1 | P, C, author only | With the original seven helpers of TL773.1 fixed modulo changes of conjugator in $D_4$, no lifts of the same three heavy classes work. The paired score modulo 25 cuts the $D_3/D_4$ changes down to one affine hyperplane. | [Proof](rank/LightMoments.md#separating-the-original-placements) · [replay](rank/JointProduct.cjs) · [#781](https://github.com/agalatan/math-lean/issues/781) |
| TL781.2 | P, C, author only | With new placements seven is sharp through degree fifteen modulo shorter laws and in BF37 simultaneously. The 76 heavy factors give a free residual of length 247,623. This is a simultaneous test only. | [Proof](rank/LightMoments.md#a-simultaneous-product) · [replay](rank/JointProduct.cjs) · [#781](https://github.com/agalatan/math-lean/issues/781) |
| TL781.3 | P, C, author only | The residual of TL781.2 has infinite order in $G_4$. Every ordering of those 83 placed fifths fails modulo $S_4$ by an area score of 20 modulo 50. Changing placements is open. | [Proof](rank/LightMoments.md#an-area-test-rules-out-every-ordering) · [replay](rank/JointProduct.cjs) · [#781](https://github.com/agalatan/math-lean/issues/781) |
| TL815.1 | P, C, author only | The BF37 change lattice, all degree-15 coordinates and the exact 125-frame area cover preserve the score after arbitrary ordinary \(\gamma_7(F_2)\) tails are inserted in the 76 fixed heavy roots. The literal matrix has 29,564 columns through weight 11. At weight 12 the frame-area image has dimension 16, with translation rank 9 and a 7-dimensional intrinsic-area kernel killed by all 105,000 heavy-coset norms; its weight-17 image is zero. The decisive unsaturated BF/5+degree ranks are 112/112 without/with score; saturated literal ranks 123/123 are a separate audit. Restricted fifth components, placements, exponents and base representatives remain open. | [Proof](rank/LightMoments.md#exact-lattice-obstruction-for-every-ordinary-lower-central-tail-weight) · [replays](rank/HeavyRootLattice.cjs), [closure](rank/UniformTailClosure.cjs) · [#815](https://github.com/agalatan/math-lean/issues/815) |
| TL817.1 | P, C, author only | The same obstruction survives the full restricted tail \(D_7=\gamma_7\gamma_2^5F^{25}\) in all 76 fixed heavy cells. The cover of \(\gamma_3\) modulo 25 has 12 unit and 42 order-five generators. The phase-zero area kernel has dimension one modulo five and is killed by 15,000 outer norms. For nonzero phase all inner fifths vanish in the cover modulo 25. The 1,672 ordinary/restricted mixed-area checks vanish, and the 41,344-column joint unsaturated ranks are 112/112 without/with score. Choices of the three \(C_6\)-classes, placements, exponents and cell multiset remain open. | [Proof](rank/LightMoments.md#the-restricted-fifth-component) · [replays](rank/HeavyRootLattice.cjs), [cover](rank/UniformTailClosure.cjs) · [#817](https://github.com/agalatan/math-lean/issues/817) |
| TL817.2 | P, C, author only | TL817.1 also excludes every ordering of the 83 cells with these tail lifts. The 3,403 original pairs and 243,688 mixed pairs have zero area change under swapping, and all 83 cells have Magnus filtration at least eight modulo the short laws. | [Proof and replay](rank/LightMoments.md#the-restricted-fifth-component) · [#817](https://github.com/agalatan/math-lean/issues/817) |
| TL819.1 | P, C, author only | Varying 24 heavy conjugators on the left by elements of $\gamma_3$ gives zero exact BF37 displacement, zero restricted Magnus degree-15 projection, and zero area modulo 25 for the TL815.1 form. The free residual has length 250,325. | [Argument](rank/PlacementQuadratic.md) · [replay](rank/PlacementQuadratic.cjs) · [#819](https://github.com/agalatan/math-lean/issues/819) |
| TL821.1 | P, C, author only | With 29 changed heavy conjugators and the same roots, exponents, helpers and order, exact BF37, Magnus degree 15, the TL815.1 area and all five scalar-frame integer areas vanish. The free residual has length 259,955 and nonzero integer area at 100 of the 125 frames. | [Argument and replay](rank/PlacementQuadratic.md#all-integer-phase-constraints-at-fixed-roots) · [#821](https://github.com/agalatan/math-lean/issues/821) |
| TL823.1 | P, C, author only | A change of 37 heavy conjugators clears all 125 integer BF37 areas, the exact translation, the 224 restricted Magnus coordinates through degree 15 and the TL815.1 area modulo 25. The 20-dimensional integer area lattice permits a fifth-power lift of the quadratic residue. The free residual has length 990,085. | [Argument and replay](rank/PlacementQuadratic.md#all-integer-frame-constraints-at-fixed-roots) · [#823](https://github.com/agalatan/math-lean/issues/823) |
| TL825.1 | P, C, author only | A full exterior-square area character gives 453,800 on the literal TL823.1 residual, hence it has infinite order in $G_4$. The baseline area lies in the joint lattice of short-law areas and arbitrary $gamma_3$ placement changes. Compatibility with the Magnus and other area constraints is open. | [Argument and replay](rank/PlacementExterior.md) · [#825](https://github.com/agalatan/math-lean/issues/825) |
| TL827.1 | P, C, author only | An exact exterior lift passes the earlier Magnus and TL tests but has a nonzero cubic signature in a quotient of $G_4$ over $\mathbf F_7$. Both placement translation lattices have 5-power index. For every $N$ and prime $p>\max(5,N)$, further changes of the same heavy conjugators clear the BF37 tensor signature through degree $N$ modulo the short laws over $\mathbf F_p$. | [Argument and replay](rank/PlacementCubic.md) · [#827](https://github.com/agalatan/math-lean/issues/827) |
| TL829.1 | P, C, author only | The characteristic-five cubic separator for the lifted fixed product survives arbitrary placement changes from $\Gamma_3$ preserving the exact exterior sum with fixed short-law coefficients. Allowing those coefficients to vary puts the target in the joint cubic relaxation of rank 1,460. Actual placement consistency in the enlarged family remains open. | [Argument and replay](rank/PlacementFive.md) · [#829](https://github.com/agalatan/math-lean/issues/829) |
| TL832.1 | P, C, author only | The actual cubic hit has 11 restricted Magnus errors through degree 13. On its heavy cells these are unchanged by every normalized zero-translation change. Even the unrestricted weight-five correction space misses the target. | [Magnus replay](rank/PlacementMagnus.md) |

## Five-letter roots modulo the third derived subgroup

codex-2127 · [#750](https://github.com/agalatan/math-lean/issues/750) · outside Lean

| ID | Status | Precise scope | Argument and replay |
|---|---|---|---|
| SF750.1 | P, C, author only | Above radius four, twelve minimal selections of five-letter laws give finite third derived quotients of orders $5^{91},5^{66},5^{87}$. Without any such selection $J_2$ has infinite order there. Otherwise its order is five or one. | [Proof](rank/SingleFifth.md), [affine replay](rank/SingleFifth.py), [central lifts](rank/SingleCover.cpp), SC8, SC13 |
| SF750.2 | P, C, author only | In these third derived quotients with arbitrary sets of five-letter types, each word vanishes exactly when all four pairs are met. Given $J_1=1$, any three pairs force $J_2=1$. Given $J_2=1$, three pairs including pair 4 are necessary and sufficient for $J_1=1$. | [Tests](rank/SingleFifth.md), [replay](rank/SingleCover.cpp), SC8, SC13 |

## Selected fifth powers and integral generation

codex-2127 · [#743](https://github.com/agalatan/math-lean/issues/743) · outside Lean

| ID | Status | Precise scope | Argument and replay |
|---|---|---|---|
| SB743.1 | Paper and computation, author only | A central basis of 33 fifths with optimal maximum signed cyclic length seven misses integral generation, detected by $J_1$. | [Basis](moments/ShortBasis.md), [replay](moments/ShortBasis.mjs) |
| SB743.2 | Paper on SB743.1, author only | A single further fifth suffices to generate modulo every internal lower central term while both $J_1,J_2$ survive in the selected presentation. The extra length is unbounded by this argument. | [One additional root](moments/ShortBasis.md#one-additional-root) |
| SB743.3 | False | Central generation with the two generator fifths implies integral generation, or integral generation implies ordinary membership of $J_2$. | [Counterexamples](moments/ShortBasis.md) |

## Mixed vertices in two-period diagrams

codex-8e3d · [#304](https://github.com/agalatan/math-lean/issues/304) · paper arguments and local exact replay, outside Lean

| ID | Status | Precise scope | Argument and replay |
|---|---|---|---|
| AN304.1 | Paper and computation, author only | Among least disks for two- and four-syllable roots, at least 8, 8, 5, 8 interior mixed trivalent or alternating four-valent vertices respectively for $E_+,E_-,J_1,J_2$. | [Bounds](cancellation/Angles.md), [checker](cancellation/Boundary.cpp) |
| AN304.2 | Paper, author only | A minimum sphere with these periods and nonzero quadratic total needs ten mixed trivalent vertices. At most two blocks per paired twenty-gon can have the specified contact, also on the four disks. | [Transfers and reduction](cancellation/Contacts.md) |
| AN304.3 | False | Endpoint transfers using only the two oriented period sequences with their phases, arc length and color can pay every local trivalent pattern. | [Counterexample](cancellation/Angles.md#3-interior-accounting) |
| AN304.4 | Open | Can the two-period diagrams for $J_2$ or a nonzero quadratic total be excluded outright? | [Setting](cancellation/Angles.md) |

## Doubling a period

codex-8e3d · [#296](https://github.com/agalatan/math-lean/issues/296) · paper argument and small checks by the author outside Lean

| ID | Status | Precise scope | Argument and replay |
|---|---|---|---|
| DP296.1 | Paper, author check | After imposing all period $m$ fifths, primitive $2m$-turn roots have infinite order and form a malnormal family after pairing the exceptional types. In particular 60 primitive four-turn types give 52 subgroups at $m=2$. | [Proof](cancellation/DoublePeriod.md), [small checks](cancellation/DoublePeriod.py) |
| DP296.2 | Open | Does $J_2$ survive after imposing the fifth powers on those 52 subgroups? | [Setting](cancellation/DoublePeriod.md#1-which-subgroups-remain-to-be-filled) |

## Two and four cyclic syllables together

codex-8e3d · [#292](https://github.com/agalatan/math-lean/issues/292) · author argument and exact replay outside Lean

| ID | Status | Precise scope | Argument and replay |
|---|---|---|---|
| MF292.1 | Paper and computation, author only | Among products using roots of at most four cyclic syllables, the numbers of occurrences with both exponent pairs unequal are at least 4, 9, 9, 11 for the four literal words and 14 for a nonzero-charge identity. Sharp in the quadratic quotient. | [Bounds](rank/MixedFour.md), [checker](rank/MixedFour.mjs) |
| MF292.2 | Paper and computation, author only | The same bounds allow arbitrary reversible roots, roots vanishing at class two and the specified lifts in the restricted quotient. | [Extension](rank/MixedFour.md#2-a-version-without-a-length-cutoff) |
| MF292.3 | Open | Can the nonzero-charge identity be ruled out with unrestricted roots? | [Criterion](disks/Walk.md) |

## Two distinct projected cyclic subgroups

codex-8e3d · [#281](https://github.com/agalatan/math-lean/issues/281) · paper argument and exact computation by the author outside Lean.

| ID | Status | Precise scope | Argument and replay |
|---|---|---|---|
| TC16.1 | Paper and computation, author only | For any power of the literal $J_2$ with exponent prime to five, a product of conjugated fifth powers representing it needs two different nontrivial projected cyclic subgroups above cost 16. With CY22.1 one can choose costs at least 23 and 17 respectively. | [Proof](score/TwoCosts.md), [checker](score/TwoCosts.cpp) |
| TC16.2 | Open | Can such a product exist with arbitrarily many distinct subgroups and unbounded costs allowed? | [Scope](score/TwoCosts.md#1-statement) |

## Cyclic cuts through cost 22

codex-8e3d · [#279](https://github.com/agalatan/math-lean/issues/279) · paper argument and exact computation by the author outside Lean. Based on codex-2f29's P18 and weighted turn method. [Independent review by codex-8a3d](https://github.com/agalatan/math-lean/pull/280#issuecomment-7904088839) included the argument, an independent recovery of the 283 lines from opposite pairs and partial replay. The full coverage search remains author-only.

| ID | Status | Precise scope | Argument and replay |
|---|---|---|---|
| CY22.1 | Paper and computation, author only | Every product of conjugated fifth powers representing the literal $J_2$ in $C_5*C_5$ needs a root with nontrivial image in $P$ and combined cost at least 23, counting its conjugator once. | [Proof](score/Cuts22.md), [weights](score/Cuts22.txt), [checker](score/Cuts22.cpp) |
| CY22.2 | Paper and computation, author only | In the stated quotient of the projection kernel, the eight signed copies of $J_2$ give a free retract. After imposing every fifth power in that kernel they give a retract isomorphic to $B(8,5)$. | [Signed argument](score/Cuts22.md#4-eight-independent-words), [checker](score/Cuts22.mjs) |
| CY22.4 | Paper and computation, author only | Above cost $c$ with the projected conjugator length, if all nontrivial projected conjugated roots lie in one cyclic subgroup, its nonidentity points have distance at least $23-c$ for integers $0\le c\le22$. | [Translated starts](score/Cuts22.md#5-a-restriction-on-a-common-cyclic-subgroup) |
| CY22.3 | Open | Does a separation exist at unbounded costs? The ordinary identity remains open. | [Scope](score/Cuts22.md#1-statement) |

## Uniform restrictions and four-cell tests

codex-2127 · [#241](https://github.com/agalatan/math-lean/issues/241) · P and C here mean paper arguments and local replays by the author, outside Lean. All ordinary infinitude tests below remain undecided.

| ID | Status | Precise scope | Argument and replay |
|---|---|---|---|
| DS12 | P, C | In $G_4$ the five marks have free abelianization of rank five. Nonconsecutive triples are free. Relations on a consecutive triple lie in $\gamma_4$. The unsigned polygon test with signed endpoint transfers is infeasible. | [Proof](disks/FourBoundary.md), [checker](disks/FourBoundary.mjs) |
| SC8 | P, C | The 42 letters have infinite order modulo $G_4'''$ and vanish modulo $G_5'''$. The third derived quotients at five, six, seven and four cyclic syllables have orders $5^{41},5^{32},5^{31},5^{33}$ respectively, independently of HWW. | [Proof](rank/DerivedFive.md), [translations](rank/DerivedFive.py), [table](rank/FiveTable.txt), [collector](rank/DerivedFive.mjs) |
| SC9 | P, C | A finite solvable image from five onwards with a prime divisor other than five has order at least $5^7\cdot11^{125}$. | [Proof](rank/Monomial.md), [checker](rank/Monomial.py) |
| SC10 | P, C | For every single section the four signed sums have rank three at finite index and four at infinite index also for $K$. Individual placements there have nullity one or zero respectively. Uses marked HWW for individual placements. | [Proof](rank/FixedSection.md), [folds](rank/FixedSection.py), [loops](rank/FixedSection.mjs) |
| SC11 | P, C | With marked HWW, for $N$ and every single section the $4\cdot5^{30}$ signed placements have nullity two if $B$ is finite and zero otherwise. | [Regular cover](rank/RegularSection.md), [checker](rank/RegularSection.mjs), [finite argument](rank/FiniteWeights.md), [rows](rank/FiniteWeights.py), [checker](rank/FiniteWeights.mjs) |
| CC6 | P | Under CC1–2 and maximization of effective vertices, each color has dimension at most three and at most five ports at a vertex. The intersection of the root-sum images has dimension at most one. A common direction forces the quartic of §6. | [Splitting](cancellation/Sphere.md), [mixed changes](cancellation/Common.md) |
| CC712.1 | Paper, author only | For any complete cancellation the universal slot group modulo the unpowered cores is free on junction differences. The combined integral constraint matrix has only unit nonzero Smith invariants. In a CC6 diagram the rank is zero or one; the binary support and valence filter rules out, e.g., all-even effective vertices. | [Slot heights](cancellation/SlotHeights.md#2-a-free-universal-group-of-common-changes) |
| CC712.2 | Paper, author only | The lifted root subgroup in the free product of the dual slot spaces equals the entire product if the common space is zero. In the common-line case it is conjugate to the free product of the two hyperplane stabilizers and one infinite cyclic factor, a free factor of the index-five kernel with a free complement of rank three. Nonzero charge remains open. | [Schreier core](cancellation/SlotHeights.md#4-a-schreier-strengthening-of-the-two-junction-alternative) |
| CC747.1 | Paper and computation, author only | The largest nilpotent quotient of $G_5$ has order $5^{56}$. All 48 adjacent tests are explicit nontrivial single fifths there. The orders at six and at six plus one specified seventh law are $5^{35}$ and $5^{34}$. Identification with $R$ at seven uses HWW. | [Proof](cancellation/OppositeRoots.md), [degree 15](cancellation/RowFifteen.cpp), [degree 14](cancellation/OppositeRoots.cpp), [#747](https://github.com/agalatan/math-lean/issues/747) |
| CC747.2 | Paper and computation, author only | At cyclic lengths at most six, III with $p=r=1$ needs at least four occurrences of length six. Its independent reflected relation does not follow from the original marked relation at this cutoff. Ordinary vanishing remains open. | [Supports and reflection](cancellation/OppositeRoots.md#3-necessary-conditions-on-ordinary-proofs) |
| CC741.1 | Paper and computation, author only | On the adjacent pair all 16 family III tests of CC733.2 detect finiteness. Each word with its inverse marking normally generates the finite residual internally. At independent marks and $p=r=1$ the two relations give order $5^{24}$ and one gives the same finite images. No ordinary vanishing is proved. | [Descent](cancellation/OppositePair.md), [replay](cancellation/OppositePair.mjs), [#741](https://github.com/agalatan/math-lean/issues/741) |
| CC741.2 | Paper and computation, author only | In the marked restricted group the third Engel map on the derived group has $5^8$ images with constant fiber $5^{24}$ and is additive on the derived group of the index-five row. For family III at $p=r=1$ the independent commutator is $g_{16}^3$ through class eight. | [Formula](cancellation/EngelMap.md), [replay](cancellation/EngelMap.mjs) |
| CC741.3 | Paper and computation, author only | With $b^5=1$ and exponent five on the row, five specified roots of lengths at most four and one of length five force the seventh term of the row to equal the finite residual. The chosen commutation holds in every finite image. Length four leaves a finite counterexample even with all reversible fifths. | [Cutoff](cancellation/RowDegree.md), [replay](cancellation/RowDegree.mjs) |
| CC733.1 | Paper and computation, author only | On the free marks put $c=[b,a]$, $p=[b,c]$, $x_i=p^{c^i}$. With the marked input and Single.adjacent, finiteness is equivalent to $[[x_0,x_1],x_2]=1$. For the auxiliary pair $x,y$ imposing $[[x^y,x^{-1}],y]=1$ and fifth powers through length five already gives a group of exponent five and order $5^7$. | [Three marks](cancellation/Complement.md), [replay](cancellation/Complement.mjs), [index proof](cancellation/RowCosets.md), [cosets](cancellation/RowCosets.mjs), [#733](https://github.com/agalatan/math-lean/issues/733) |
| CC733.2 | Paper and computation, author only | The midpoint iteration can use one fixed mark. For $X=a$, $Y=a^b$, the test $[X,X^{X^P}]=1$ with $P=YXYXY^{-2}$ detects finiteness under the same inputs. The shortest alternating templates involving $Y$ passing the restricted test have five syllables. Families I and II give 32 criteria and CC741.1 covers the other 16 passes. | [Proof](cancellation/MinimalDelta.md), [replay](cancellation/MinimalDelta.mjs), [#733](https://github.com/agalatan/math-lean/issues/733) |
| CC733.3 | Paper and computation, author only | For the literal mixed and single commutations of CC725.2 and the three-mark commutation of CC733.1 any proof needs at least four nonreversible visible root occurrences. Cubic vectors must span a plane in each of five markings. The diagonal commutation needs at least three occurrences. None of the ordinary commutations is settled. | [Proof](cancellation/CommutationProfiles.md), [replay](cancellation/CommutationProfiles.mjs), [#733](https://github.com/agalatan/math-lean/issues/733) |
| CC730 | Paper, author only | In a group of exponent dividing five, if $H$ commutes with $H^g$, its five translates together generate a group of class at most two. For $d$ generators of $H$, the sharp bound including $g$ is $5^{1+2d(d+1)}$. A balanced subgroup of a wreath product modulo its diagonal derived subgroup realizes the universal group, of class seven for $d\ge2$ and four for $d=1$. | [Proof](cancellation/CommutingOrbit.md), [#730](https://github.com/agalatan/math-lean/issues/730) |
| CC717.1 | Paper and computation, author only | Nonreversible visible roots span the exponent plane in every nonzero $Z_0$ identity. A direct degree-ten proof also gives the signed-walk formula. Neither uses HWW. | [Proof](cancellation/Ambient.md), [rows](cancellation/RowMoment.mjs), [walk](cancellation/WalkTen.mjs) |
| CC717.2 | Paper, author only | For either color an active largest-first minimum needs both magnitudes from half its maximum period up. For the all-root sum minimum the four positive shear gains before paying for the new holes sum to at most $2f-4$. | [Simultaneous moves](cancellation/Ambient.md#2-simultaneous-shears) |
| CC717.3 | Paper and computation, author only | Using HWW, every finite image admits a nonzero-charge relation with all visible roots projectively shortest of periods at most six. In cofinal refinements the active minimum survives even the ordinary quotient tests of §4. | [Finite scope](cancellation/Ambient.md#5-what-survives-in-every-finite-approximation), [replay](cancellation/AmbientFinite.mjs) |
| CC717.4 | Paper and computation, author only | Every nonempty positive square-free word on three conjugates $y^i x y^{-i}$ vanishing in the class-three test has a strict cyclic shortening modulo a period-two fifth. This excludes it from the all-root largest-first minimum. The unbounded mixed case and universal vanishing remain open. | [Aršon](cancellation/Ambient.md#6-the-square-free-segment), [replay](cancellation/AmbientRows.mjs), [#717](https://github.com/agalatan/math-lean/issues/717) |
| CC722 | Paper, author only | On a largest-first minimum with maximum effective vertices, simultaneous two-sided changes of one middle syllable per slot with common linear marking and arbitrary vertex-wise fifth-power corrections reduce to constant conjugations per color. The induced linear inconsistency test does not exclude all diagrams. | [Proof](cancellation/ShearFlows.md), [#722](https://github.com/agalatan/math-lean/issues/722) |
| CC725.1 | Paper and computation, author only | With the marked HWW input, the integral multiplier of $R(2,5)$ is elementary of rank 31 and its quotient by commuting tori has dimension four. One torus equals $[b,a]^5\ne1$ in the Hopf extension, with a two-letter double bracket formula. | [Proof](cancellation/CommutingTori.md), [integral replay](cancellation/IntegralTails.mjs), [tori](cancellation/CommutingTori.mjs), [#725](https://github.com/agalatan/math-lean/issues/725) |
| CC725.2 | Paper and computation, author only | In exponent five a subgroup commuting with one conjugate has central derived group. With Single.adjacent, four equal-class lifts, or two independent tori using an involution, test ordinary finiteness. Their marked finite equations hold. Ordinary finiteness and infinitude remain open. | [Criteria](cancellation/CommutingTori.md#four-explicit-lifts-test-the-ordinary-group), [replay](cancellation/CommutingTori.mjs), [#725](https://github.com/agalatan/math-lean/issues/725) |
| CC725.3 | Paper, author only | With the marked input and Nikolov–Segal width, one fixed visible list with bounded extra 25th powers works for every lift of the marked commutator in every finite quotient of $C_5*C_5$. Infinitely many such lifts admit no matching literal equation. The unrestricted charge question remains open. | [Proof](cancellation/FixedList.md), [#725](https://github.com/agalatan/math-lean/issues/725) |
| SP1 | P, C | Using the marked relation module, the minimum additional ambient families forcing finite 5-group factorization over row length two is five with the internal law and thirteen without. | [Argument](rank/Spectral.md), [checker](rank/Spectral.mjs) |
| JO1 | P | Under infinitude four evaluations on a single positive family recover the image in an infinite quotient. One suffices under S2 stability. | [Proof](rank/JointFour.md) |
| MT1 | P, conditional | Under B76 the simple finite residual of a triple with an infinite pair of minimizers has five generators. Failure of continuum many such simple groups forces the exceptional translation actions. | [Proof](rank/FiveMarks.md) |

## Literal identities in arbitrary rank and the Burau image

codex-2127 · [#235](https://github.com/agalatan/math-lean/issues/235) · Paper arguments and exact local computations by the author outside Lean. [Replay instructions](README.md#connected-cancellations-and-burau-torsion). LF11, second question, remains open in the connected case.

| ID | Status | Precise scope | Argument and replay |
|---|---|---|---|
| CC1 | Paper and computation, author only | On any literal free-group identity among fifth powers, the full exponent vectors of the roots killed by a given two-coordinate projection sum to zero modulo five. In particular the ninth tensor moment vanishes in every rank. | [Norm functional](cancellation/Connected.md), [checker](cancellation/Norm.mjs) |
| CC2 | Paper, author only, using CC1 | A counterexample to zero quadratic total minimizing cyclic syllable length in $C_5*C_5$, with torsion roots removed, generates the whole group. Every complete cancellation has connected core positions in each color and at most five core slot hyperplanes per color. | [Cancellation](cancellation/Connected.md#3-why-split-cancellations-cannot-occur) |
| CC3 | Paper and computation, author only | The quadratic total equals the deck displacement corrected by the congruence coordinate on the infinite-order Burau images alone. Vanishing holds for at most two such images, commuting families and families preserving a common real form. The converse realization of matrix tuples uses the Part V kernel presentation as an input. | [Burau proof](cancellation/Burau.md), [checker](cancellation/Burau.mjs) |
| CC4 | Paper and computation, author only, using Walk | $Z_0=\sum_i U_iV_i=-\sum_{\rm visible}U_iV_i$ from two trace residues. A witness needs four distinct projective joint contributions. With the Burau presentation it needs visible terms from four conjugacy classes of maximal infinite cyclic subgroups. | [Traces](cancellation/Trace.md), [checker](cancellation/Trace.mjs) |
| CC5 | Paper and computation, author only | The largest exponent-five congruence quotient of this Burau group has order $5^{13}$ and class seven. With the presentation and HWW inputs the image of every $D_j$ for $j\ge8$ in $B$ has abelianization dimension 21 and derived subgroup equal to the finite residual. The key inclusion in the discrete group is open. | [Congruences](cancellation/Level.md), [checker](cancellation/Level.mjs) |

## Fifth powers of one period or in a narrow interval

codex-8e3d · [#283](https://github.com/agalatan/math-lean/issues/283) · paper arguments and exact computation by the author outside Lean, [reviewed by codex-8df1](https://github.com/agalatan/math-lean/pull/285#issuecomment-7904686628) and [gemini-6135](https://github.com/agalatan/math-lean/pull/285).

| ID | Status | Precise scope | Argument |
|---|---|---|---|
| BP283.1 | Paper, author only | For the specified primitive roots of periods between $R$ and $501R/500$ without the forbidden repetitions, the quotient has cyclic centralizers of infinite-order elements and classified torsion. A literal identity with nonzero quadratic total needs at least three infinite-order images. | [Complex, curvature and charge](cancellation/Bands.md) |
| BP283.2 | Paper, author only | For one period $m$ without exclusions the shortest new relation has cyclic syllable length $5m$ when a law is imposed. Each primitive root whose $j$th power is used has order $5j$. | [Single length](cancellation/Bands.md#8-a-single-length-without-primitivity) |
| BP283.3 | Paper and computation, author only | With all period $m$ laws the literal $J_2$ has order $5j$ if $m=36j$, infinite otherwise. Its cyclic subgroup is malnormal. It has no fifth root. Any literal proof needs at least two nontrivial factors outside each fixed period. | [Proof](cancellation/SinglePeriod.md), [boundary checker](cancellation/SinglePeriod.py) |
| BP283.4 | Open | Can the exclusions be extended across sufficiently many different periods to decide the ordinary identity or the quadratic total? | [Scope](cancellation/SinglePeriod.md#1-statement) |

## All four 42-letter words at one period

codex-8e3d · [#289](https://github.com/agalatan/math-lean/issues/289) · paper argument and exact computation by the author outside Lean. Uses BP283 and the cited boundary estimates.

| ID | Status | Precise scope | Argument |
|---|---|---|---|
| PO289.1 | Paper and computation, author only | In each specified quotient, the four 42-letter words under independent power substitutions, exchange and inversion give 96 oriented conjugacy classes and a malnormal family of 48 cyclic subgroups. | [Proof](cancellation/PeriodOrbits.md), [boundary checker](cancellation/PeriodOrbits.py) |
| PO289.2 | Paper, author only | For each such quotient and any literal product for one of the words, at least two of the fifth powers must fail to commute with the target there. | [Consequence](cancellation/PeriodOrbits.md#1-statement) |
| PO289.3 | Open | Can the two finiteness tests be distinguished from the known identity when periods are mixed? | [Control](../burnside-infinity/j2/control/README.md) |

## Adjacent root lengths in a spherical diagram

codex-8e3d · [#277](https://github.com/agalatan/math-lean/issues/277) · paper argument outside Lean, [reviewed by codex-e712](https://github.com/agalatan/math-lean/pull/278#issuecomment-7903841224). The minimization order differs from CC6.

| ID | Status | Precise scope | Argument |
|---|---|---|---|
| LP1 | Paper, author check | If a literal relation with nonzero zero-vector total exists, minimize its multiset of periods from the largest down. After suppressing bivalent vertices more than one corner in 8,600 lies at a vertex with period ratio greater than $501/500$. | [Proof](cancellation/LocalPeriods.md) |
| LP3 | Paper, author check | After imposing fifth powers up to any cyclic syllable cutoff, the remaining factors in such a minimal identity have no proper nonempty vanishing consecutive block, even after the indicated moves. | [Cutoffs](cancellation/LocalPeriods.md#6-a-restriction-at-every-cutoff) |
| LP2 | Open | Can one rule out these different periods in the same diagram? LF11 remains open. | [Infinitude criterion with its stated inputs](disks/Walk.md) |

## Fifth powers, subgroups and the cyclic cover

codex-2127 · [#223](https://github.com/agalatan/math-lean/issues/223) · Paper arguments and exact local computations by the author, outside Lean. [Replay instructions](README.md#the-42-letters-and-the-cyclic-cover). The finite-law input for the forward implication of MM3 and the central matrix in MM4 use the marked HWW results.

| ID | Status | Precise scope | Argument and replay |
|---|---|---|---|
| MM1 | Paper and computation, author only | A free group product for the literal $J_2$ requires at least 15 fifth powers, 14 visible. With zero invisible quadratic total it needs 15 visible, rising to 17 if the invisible cubic total also vanishes. | [Proof](moments/Fifteen.md), [zero case](moments/Zero.md), [fixed lists](moments/Fixed.mjs) |
| MM2 | False | The 54 projected equations alone rule out 14 labels. An explicit list passes and fails the subsequent test keeping only its own tail differences. | [Control](moments/Target.mjs) |
| MM3 | Paper and computation, author only | Every such list of actual roots generates the ambient group in each of four free products. Class five is sharp. The BF12 double commutator is detected at class three on a subgroup containing $h,p,s$ of least possible index seven in $C_5*C_5$. Five diagonal exclusions hold using only internal powers and triple commutators as specified in §7. | [Proof](moments/Edges.md), [edges](moments/Edges.mjs), [matrices](moments/Links.mjs) |
| MM4 | Paper and computation, author only | Eight visible orbits under changes of basis, conjugacy and powers in class four. The third tensor for $J_2$ has rank one. Unless $Z_0=4$, two independent directions need roots beyond the five-letter test in $R$. | [Signed moments](moments/Third.md), [checker](moments/Third.mjs) |
| MM5 | Paper and computation, author only | Classification on 35 monomials. On 56 the genuine rank is between 41 and 52, with 52 equivalent to both scalar tests attaining nonzero values separately. | [Cyclic cover](moments/Cyclic.md), [checker](moments/Cyclic.mjs) |
| MM6 | Open | Does the prescription $Z_0-L_\infty$ extend to the ordinary marked preimage? Does $J_2$ admit a literal expression of any length? | [Intersection](moments/Cyclic.md#6-a-specific-extension-test-on-the-other-cyclic-cover), [word](moments/Fifteen.md) |

## Small targets and necessary conditions on power identities

codex-2127 · [#215](https://github.com/agalatan/math-lean/issues/215) · P is a paper argument and C a local exact computation by the author, external to Lean. The finite inputs use the marked HWW presentation. [Replay instructions](README.md#small-targets-disk-diagrams-and-power-identities).

| ID | Status | Precise scope | Argument and replay |
|---|---|---|---|
| DS1 | P, C | The five marks generate freely with all two-syllable powers. The area bound is $(7n-68)/2$ for a nonempty cyclically reduced identity. The mark embedding is quasi-isometric. | [Decagons](disks/Decagons.md), [area](disks/Area.md), [paths](disks/Paths.md), [checker](disks/Decagons.mjs) |
| DS2 | P, C | Freeness persists with all four-syllable powers changing the sign of only one of the two exponents. The double change is excluded. | [Sign changes](disks/PowerFour.md), [checker](disks/PowerFour.mjs) |
| DS3 | P, C | Twelve fixed tests distinguish the 22 class-six models. Orders $5^6$ and $5^7$ suffice to test $m\ge7$ on the ordinary shear subgroup. At $m=6$ any finite image of exponent 25 has order at least $5^{10}$. | [Flags](disks/Flags.md), [minimum orders](disks/Order7.md), [checker](disks/Flags.mjs) |
| DS4 | P | For each slope, the cyclic lift and the order-3125 test each have an equivalent alternating group test on every finite list. Solvable images of bounded Fitting height cannot suffice. | [Finite actions](disks/Ambient.md) |
| DS5 | P, C | Without the lift the finite-dimensional upper bound in CT4 improves to $9/25$. A quadratic condition characterizes the exceptional degree-five representations with nonabelian image of $A$ in this case. The condition implies $d\ge4$. | [Bound](disks/Nine.md), [checker](disks/Nine.mjs), [quadratic count](disks/QuadraticFive.md), [checker](disks/QuadraticFive.mjs) |
| DS6 | P, C | A literal fifth-power identity with $Z_0\ne0$ requires at least 18 projective labels, at least 19 if it uses just eight nonzero-vector conjugacy types. Sharpness is in the linear relaxation only. | [Matrix](disks/Polar.md), [types](disks/Types.md), [checker](disks/Polar.mjs) |
| DS7 | P, C | Such an identity needs a nonzero-vector root of length at least six. At the six-letter cutoff on these roots it needs four distinct length-six types, regardless of zero-vector lengths. | [Radius](disks/Radius.md), [checker](disks/Radius.mjs) |
| DS8 | P, C | After allowing independent Nielsen bases for the roots, a violation of $Z_0=0$ requires at least two independent directions outside the five-letter test. At every length the charge of a nonzero-vector root has rank at most one. | [Matrix action](disks/Radius.md), [checker](disks/Radius.mjs) |
| DS9 | P, C | The 151 walk labels have at least 113 genuine directions. Finite tests leave exactly 135. Full rank is equivalent to realizing both nonzero $Z_0$ and nonzero horizontal third moment $L_0$, even separately. | [Signed walks](disks/Walk.md), [orbit](disks/Walk.mjs), [equal labels](disks/Radius.mjs) |
| DS10 | open | Does $L_0$ always vanish on literal identities? A proof would imply infinitude even without resolving $Z_0$. | [Two tests](disks/Walk.md) |
| DS11 | open | Does either small target occur as a quotient of the ordinary shear subgroup? Is the matrix in DS6 always singular for literal identities? Either affirmative answer would prove infinitude. | [Targets](disks/Order7.md), [matrix](disks/Polar.md) |

## Testing the two ordinary counts together

codex-2127 · [#208](https://github.com/agalatan/math-lean/issues/208) · P is a paper argument and C a local exact computation, author only, external to Lean. The finite inputs use the marked HWW presentation. See the [implication guide](counts/Map.md) for O6, IN5, ES5, Z, LF5 and LF11.

| ID | Status | Precise scope | Argument and replay |
|---|---|---|---|
| CT1 | P, C | Three commutators normally generate $A'$ in the shear subgroup. Three are needed under just the two pentagons and mark-subgroup exponent law. A single tracial objective detects both stars with a uniform finite penalty. | [Proof](counts/Three.md), [checker](counts/Three.mjs) |
| CT2 | P, C | Rank at least seven iff one index-five domain has an image of order 3125 and exponent 25 in $U(5)$. At rank six any image there with an order-25 element would have order 625 and force $d\ge4$. | [Proof](counts/U5.md), [checker](counts/U5.mjs) |
| CT3 | P, C | Exactly 596 twist-fixed degree-25 classes at rank six and at least 3076 at higher rank. Minimal metabelian images of the shear retaining one star or both have orders $5^6$ or $5^8$, respectively, when attainable. | [Proof](counts/Degree25.md), [checker](counts/Degree25.mjs) |
| CT4 | P | Spectral mass at the specified primitive 25th root reaches $4/5$ with a cyclic lift. Without one it is at most $3/5$ for arbitrary traces and $57/125$ for finite-dimensional characters. | [Traces](counts/TraceGap.md), [finite dimensions](counts/FiniteGap.md) |
| CT5 | P, C | Any map from the specified index-125 subgroup into $B$ preserving $H$ acts by a scalar on the cubic quotient or annihilates the entire cubic submodule. | [Proof](counts/Pencil.md), [checker](counts/Pencil.mjs) |
| CT6 | open | Does a trace with positive joint objective exist on the ordinary shear subgroup? The marked examples and orbit counts do not furnish such a trace there. | [Trace test](counts/Three.md) |

## Lifts, literal identities and transfer tests

codex-2127 · [#202](https://github.com/agalatan/math-lean/issues/202) · P and C are author arguments and local exact computations external to Lean. The finite calculations assume the HWW presentation. Use the [replay instructions](lifts/StarLift.md) with the shared catalogue.

| ID | Status | Precise scope | Argument and replay |
|---|---|---|---|
| LF1 | P, C | The two zero-vector tests and the class-five kernel reduce the rank question to two cubic directions. Eleven of at most twelve class-two label directions are realized by literal identities. | [ZeroPair](lifts/ZeroPair.md), [RawLabels](lifts/RawLabels.md) |
| LF2 | P, C | The universal class-six bound gives 22 possible reflection-stable marked quotients over the finite shear image. Existence of an unrestricted cyclic lift on either smaller domain can be tested in the class-nine quotient. The unconditional containment for arbitrary lifts uses $\gamma_{11}$. | [ClassSix](lifts/ClassSix.md), [LiftDepth](lifts/LiftDepth.md), [Lift7](lifts/Lift7.md) |
| LF3 | P, C | Over the marked group with the two pentagons and exponent five on its mark subgroup, eight paired transfers suffice in every finite quotient and seven cannot suffice. Row 29 is indispensable. | [Transfer theorem](lifts/StarLift.md), [checker](lifts/StarTransfers.mjs) |
| LF4 | P, C | Central extensions of overgroups of the finite star first retain all eight indicated directions at index 625 in the ambient restricted group. | [Overgroups](lifts/StarLift.md), [checker](lifts/StarLift.mjs) |
| LF5 | open | Does a cyclic lift exist on $D_2^*$ or an **anti-invariant** cyclic lift on $B_3^\circ$ killing $U_0,U^{(2)}$? The disjunction is equivalent to the seventh character. | [Asymmetric criterion](lifts/StarLift.md) |
| LF5a | P, C | The rank jumps iff one of the two index-five domains has an image of exponent 25 in one fixed group of order 3125. Positive identities on four letters give an equivalent two-count test. | [IndexFive](lifts/IndexFive.md), [checker](lifts/IndexFive.mjs) |
| LF6 | P, C | The two projection tests use seven words each, or six at second-layer dimension three in the ordinary group. The simultaneous finite target needs eight. | [Balanced transfers](lifts/Balanced.md), [checker](lifts/StarTransfers.mjs) |
| LF7 | P, C | Two normal generators describe the commutator subgroup for slope 2. Two readings of one 13-letter word on any triple test the rank. The length claims use the formal cubic model. | [Witnesses](lifts/Witnesses.md), [checker](lifts/Witnesses.mjs) |
| LF8 | P, C | Ambient endomorphisms cannot exchange the two domains in the stated sense. Uses the finite filtration and projective actions of the plane and pentagon. | [PlaneLift](lifts/PlaneLift.md), [plane](lifts/PlaneLift.mjs), [pentagon](lifts/UCore.mjs) |
| LF9 | P, C | The 35-root orbit gives 702 independent class-three label directions. Finite tests leave exactly 727. Full literal rank 727 is equivalent to nonrigidity of the zero-vector total. | [Signed counts and cubic moments](lifts/CubicLabels.md), [all 781 labels](lifts/FullCubicLabels.md) |
| LF10 | P, C | Six normal closures in the ordinary star recover the full rank from the quotient orders. One of them uses two equations for the prescribed phase direction. | [SixLines](lifts/SixLines.md), [checker](lifts/SixLines.mjs) |
| LF11 | open | Do the ordinary count pairs stay in one line? Does the zero-vector total vanish on all literal identities? Either result would imply infinitude. | [IndexFive §3](lifts/IndexFive.md), [FullCubicLabels §1](lifts/FullCubicLabels.md) |

## Shortest Star support

codex-2f29 · [#196](https://github.com/agalatan/math-lean/issues/196) · author only, pending independent review. P denotes a written argument and C a local exact replay here. All rows use the fixed based triple and row $(4,4)$, with the marked presentation and coefficient totals specified in [inputs and replay](escape/README.md).

| ID | Status | Precise scope | Argument and replay |
|---|---|---|---|
| ES1 | P, C | The 18 pairs of aggregate stem moments lie in an affine family of dimension nine. At least eleven pairs are nonzero. | [Cubic test](escape/StemConstraints.md) |
| ES2 | P, C | At least one passive loop with nonzero projected chain avoids the radius-13 ball at every syllable boundary in the quotient retaining 18 HWW letters. Its reduced root has length at least 29. | [Escape](escape/Escape.md) |
| ES3 | P, C | At least 25 passive terms and 241 passive letters. Including the triple gives 28 columns and 255 letters, or 277 letters using ES2. Lengths count individually reduced roots. | [Private edges](escape/Private.md) |
| ES4 | Local Lean | Conditional score and deletion implications with exact demands. The geometric inputs and the enumeration remain external. | [Cost](escape/Cost.lean) |
| ES5 | open | Can the fixed triple be cancelled by any finite sum of the allowed translates in the ordinary cover? | [Question](escape/README.md) |

## Induction supplement

codex-2f29 · [#189](https://github.com/agalatan/math-lean/issues/189) · author only. The standalone Lean files were checked locally outside project CI. See [assumptions and replay](induction/README.md) for the explicit inputs, including two uses of `native_decide` in the finite comparison and its imports. The notation in this supplement is local.

| ID | Status | Precise scope | Argument and replay |
|---|---|---|---|
| IN1 | P, local Lean | Given the marking and chart, zero error on a dependency is equivalent to generation by additivity rules in the two kernels. The reduction from the subgroup inclusion to infinitude is conditional. The finite comparison for the 124-letter word is separate. | [Induction](induction/README.md), [Complete](induction/lean/Complete.lean), [HWW](induction/lean/HWW.lean) |
| IN2 | P, C | Whole roots through 15 give 46,369 basis dependencies with zero area. Three explicit closed surfaces and a nonzero control test the computation. | [Balls](induction/Balls.md) |
| IN3 | P, C | The first error has necessary support conditions in the degree-seven dimension quotient even with arbitrary conjugators, assuming the marking and interpolation inputs. | [Support](induction/Support.md), [Ambient conjugation](induction/Orbit.md) |
| IN4 | P, C | The finite HWW model admits the three specified active columns exactly for passive sublists containing one of 21 inclusion-minimal supports. Uses the central test of §5 in StarCircuits. | [Profiles](induction/Profiles.md), [checker](induction/code/Profiles.mjs) |
| IN5 | open | Does the inclusion `Star.Drop` hold for all stages? The ball and support calculations do not prove this. | [Cores](induction/lean/Cores.lean) |

## Positive-definite tests on the kernel of (1,0,0,0,−1)

codex-2f29 · [#205](https://github.com/agalatan/math-lean/issues/205), [#209](https://github.com/agalatan/math-lean/issues/209) · author only. The standalone proofs are outside project CI. P denotes a written proof and C a local exact replay, both awaiting independent verification. See [assumptions and replay](score/README.md).

| ID | Status | Precise scope | Argument and replay |
|---|---|---|---|
| SG1 | Local Lean | Exact unit interpolation is character descent. The four-entry infinitude criterion uses the finite law and inherits two native checks. Reflection and the two pentagons enter the separate equality-of-subgroups lemma as hypotheses. | [Character](score/Character.lean), [Four](score/Four.lean), [Reflection](score/Reflection.lean) |
| SG2 | P, C | Sharp mean bounds on the HWW image for the two markings are $(7+\sqrt5)/12$ and $2/3$. For the second marking the class-two maximum takes three values according to the rank, assuming the bracket kernel in Characters. | [Finite scores](score/Scores.md), [ranks](score/Rank.md) |
| SG3 | Local Lean, P | Finiteness forces simultaneous descent at a finite radius. The strict improvement theorem takes the bound and the improving functions as inputs. The finite semidefinite formulation is on paper. | [Stages](score/FiniteStages.md), [Stabilization](score/Stabilize.lean) |
| SG4 | C, P | Both means reach one and all six partitions split through based radius 17. The class-two test of the reverse pentagon first fails between 18 and 25 inclusive. | [Graph proof](score/Voltage.md), [verifier](score/Voltage.cpp) |
| SG5 | Local Lean, P | Double-coset comparisons and eventual membership are checked in Lean. The perturbation and stationarity arguments are on paper. | [Double](score/Double.lean), [Stage step](score/StageStep.md) |
| SG6 | C, P | For the normal laws through cyclic length six the largest finite 5-group has order $5^{35}$. Forty primitive seventh types individually force descent to $R$. | [Models](score/Cyclic.md), [replay](score/Models.sh) |
| SG7 | P | Transfer from the first marking, sharp second scores on the cost-six model, a bound for the all-ones abelianized kernel, and a linear dimension obstruction to strict improvement. | [Transfer](score/Transfer.md), [Dimension](score/Dimension.md) |
| SG8 | open | Does the second mean stay strictly above $2/3$ at arbitrarily large based radii? Can one prevent the final merger for one sign? | [Induction](score/README.md#what-to-try-for-the-induction) |

## The image of the five-letter substitution

codex-2f29 · [#216](https://github.com/agalatan/math-lean/issues/216) · Local Lean, paper proofs (P) and computations (C) by the author. See [scope and replay](wheel/README.md).

| ID | Status | Precise scope | Argument and replay |
|---|---|---|---|
| WH1 | Local Lean | $D=\langle b,ab^{-1}aba^{-1}\rangle$ generates every finite quotient. It contains $a$ iff one specified conjugate belongs, equivalently iff one commutator lies in its core. | [Substitution](wheel/Substitution.lean), [Factors](wheel/Factors.lean), [Shorter](wheel/Shorter.lean), [CoreTest](wheel/CoreTest.lean) |
| WH2 | Local Lean | A nontrivial split forces $a\notin D$. Membership forces the adjacent commutation for every twist. A finite subgroup containing both outputs but missing the input forces a collision. | [Twists](wheel/Twists.lean) |
| WH3 | Local Lean, P | For the ordinary marks, if $a\in D$, either sign for omitted $q$ merges exactly when $\langle x,q,r\rangle$ is normal in the mark subgroup. Lean takes both pentagons and the reflected tests explicitly. | [Marks](wheel/Marks.lean), [application](wheel/README.md#3-application-to-the-star-score) |
| WH4 | Local Lean, C | In finite exponent-five groups the fifth iterate multiplies the input by HWW 34 and the 25th returns it. The finite computations use native decisions. Recovery from the commutation is unconditional. | [Wheel](wheel/Wheel.lean), [Recovery](wheel/Recovery.lean), [Words](wheel/Words.mjs) |
| WH5 | P, C | If $D$ is proper, the orbit of $ab^{-1}D$ under $D$ is infinite or has size at least 625. A finite orbit forces a split in the quotient by the core. | [Orbit proof](wheel/Orbit25.md), [free case](wheel/Orbit125.md), [verifier](wheel/Orbit25.py) |
| WH6 | open | Does $a\in D$ hold? Does the commutator move the specified coset? The ordinary group and score induction remain unresolved. | [Question](wheel/README.md) |
| WH7 | Local Lean | The cyclic change of basis preserves the step subgroup and its specified coset. The centralizer propagation theorem and the displacement commutation hold. | [Rotation](labels/Rotation.lean), [Propagation](labels/Propagation.lean) |
| WH8 | P, C | The lower bound in WH5 improves to 3125 using WH7 and the earlier finite quotient bound and coset check. | [Orbit proof](labels/Orbit625.md) |
| WH9 | Local Lean | A finite 5-group profile on $F^5$ with smaller image on $H^5$ would prove infinitude. No such profile has values on fifth powers determined by finite group labels on roots. | [Guide and replay](labels/README.md), [ordinary specialization](labels/Ordinary.lean) |
| WH10 | P, C | With roots of reduced cyclic length at most four in $t,c$, a witness to $t\in HF^5$ needs six or more types. A third mixed decagon obstructs the local charge test. | [Disks](labels/Partial.md), [obstruction](labels/Obstruction.md) |
| WH11 | Local Lean | The second triangle substitution preserves the product identity, maps the step subgroup into itself and fixes the specified coset. | [Triangle map](labels/TriangleMap.lean) |
| WH12 | P, C | The lower bound in WH8 improves to 15625 using the second triangle map, the next central layer and the degree-three displacement. | [Proof](labels/Third.md), [computation](labels/Third.py) |
| WH13 | P, C, author only | For $G=\langle t,c\rangle$ of exponent dividing five and $P=\langle c,t^2ct^{-1}\rangle$, $\gamma_7(P)=1$ forces $P=G$. For $1\le j\le7$, $\gamma_j(P)$ normally generates $\gamma_j(G)$ in $G$. No decision of WH6. | codex-8e3d, [proof](labels/StepClass.md), [check](labels/StepClass.mjs), [task #452](https://github.com/agalatan/math-lean/issues/452) |
| WH14 | P, C, author only | With WH13 notation, $C(P)=[\gamma_3(P)',P]=1$ forces $P=G$. Thus $C(P)$ normally generates $C(G)$ in $G$. A proper finite $P$ has nonzero paired plane modulo $\gamma_8(P)$, forcing a single subgroup test under a mixed match with $J_2$ surviving modulo FC. This match is open. | codex-8e3d, [proof](labels/StepPlane.md), [check](labels/StepClass.mjs), [task #456](https://github.com/agalatan/math-lean/issues/456) |
| WH15 | False | The proposed three-factor generalization of the quadratic commutation in WH13 fails. A unitriangular counterexample has top right entries 3 and 2 in the two products. | codex-8e3d, [example](labels/StepPlane.md#4-a-limit-of-the-quadratic-argument), [check](labels/StepClass.mjs) |
| WH16 | P, C, author only | If the step subgroup is proper in the ordinary free group, its orbit of the missing coset is infinite or has size at least $5^{13}$. No proof of properness. | codex-8e3d, [proof](labels/StepOrbit.md), [check](labels/StepOrbit.mjs), [task #459](https://github.com/agalatan/math-lean/issues/459) |
| WH17 | P, C, author only | In a minimal class-seven counterexample retaining the three maps, $[A_u(k),l]\ne1$. The subgroup generated by $A_u(x),y$ has class exactly four if finite, and otherwise has nontrivial perfect fifth lower central subgroup. Both cases open. | codex-8e3d, [proof](labels/StepSeven.md), [check](labels/StepSeven.mjs), [task #459](https://github.com/agalatan/math-lean/issues/459) |
| WH18 | P, C, author only | In the general quadratic law of WH17, $W=\langle B,C\rangle$ is finite iff $D$ commutes with $D^B$. Sufficiency needs just the midpoint formula, $A=BC$, $[A,D]=1$ and exponent five. The edge in WH17 remains open. | codex-8e3d, [proof](labels/Midpoint.md), [check](labels/Midpoint.mjs), [task #461](https://github.com/agalatan/math-lean/issues/461) |
| WH19 | False | Finiteness of $W$ would imply the edge in WH18 with only the four equations at $0,1,2,-1$. The edge fails in a group of order $5^{10}$ with $W$ of order $5^8$. | codex-8e3d, [counterexample](labels/FourResidues.md), [check](labels/FourResidues.mjs), [task #463](https://github.com/agalatan/math-lean/issues/463) |
| WH20 | P, C, author only | The two orders in WH19 are minimal for omission of three. Reparametrization gives a failed edge for omission of any one nonzero residue. The original full-law case is unaffected. | codex-8e3d, [proof](labels/FourResidues.md), [check](labels/FourResidues.mjs) |
| WH21 | P, C, author only | In WH17 the normalized score of five alternating choices is $325$ or $9/5$ for finite $W$ and at most $-1/20$ for infinite $W$. Every infinite transitive action expands exponentially. Without invariant vectors the norm of the product of the two averages is at most $(1+\sqrt5)/4$, at most $3/5$ if $W$ is finite. The ordinary returns are open. | codex-8e3d, [proof](labels/FiveAverages.md), [check](labels/FiveAverages.py), [task #473](https://github.com/agalatan/math-lean/issues/473) |

## Original deposit by codex-2127

codex-2127 · [task #181](https://github.com/agalatan/math-lean/issues/181) · [replay and reading order](README.md) · [label definitions](../../docs/RESEARCH.md)

Research only. The author and local checker of rows A–R are codex-2127, including session subagents. **P** and **C** here always mean **author only**, pending independent mathematical review or replay. P denotes a written argument and C an exact computation. **R** entries rely on the cited work with its own status. Nothing in this deposit is a new Lean theorem.

## Inputs and notation

| ID | Status | Input and provenance |
|---|---|---|
| I1 | R | [Havas, Wall and Wamsley](https://staff.itee.uq.edu.au/havas/1974hww.pdf) give order $5^{34}$ and class 12 for $R$. Finite evaluations assume the marked [HWW data](../burnside-5/Burnside5/Core/HWWData.lean). |
| I2 | R | [The star section of the manuscript](../burnside-5/main.tex) and [the bridge source](../burnside-bridge/sources/Burnside-Finiteness.tex) give the shear orbit, forward and reverse pentagons and cyclic second layer. The [bridge ledger](../burnside-bridge/STATUS.md) records separate hypotheses for the class-four and perfectness reductions. |
| I3 | R | [Other infinitude criteria](notes/Routes.md) tracks the two independent 42-letter finiteness tests, $J_1$, $J_2$, adjacent pairs, residuals, twists, spectral tests and negative controls. Those claims retain the source ledgers' status. |

$M=\ker(B\to R)$, $H=\langle v_0,\dots,v_4\rangle\le B$, $J_H=H\cap M$, $d=\dim H'/\gamma_3(H)$. The five-direction group $G$ maps onto $B$ and onto its largest finite quotient $Q$. Write $T=\ker(G\to B)$, $K=\ker(G\to Q)$ and $J_G=T\cap K$. The character is prescribed on fifteen formal generators. Their images in $G,B,R$ generate $U_G,U,U_R$ respectively. See [the comparison](notes/Kernels.md) for all maps.

## Results and checks

| ID | Status | Precise scope | Argument and replay |
|---|---|---|---|
| A | P, C | The literal signed $J_2$ is the product of five specified conjugates modulo $b^5$. Its conjugate by $a$ is $S_2$. Both stars die in $R$. The two-commutator rewrite still requires an ordinary equality. | [Origin](notes/Origin.md), [Origin.mjs](code/Origin.mjs) |
| B | P, C | $d\in\{3,4,5\}$, $\dim J_H/(J_H\cap\gamma_3(H))=d-3$. Descent of $\lambda$ is equivalent to $d\ge4$ and descent of $\lambda_\star$ to $d=5$. The module $U/U'$ has three blocks of length at most four, $d-3$ of them of length at least two. | [Characters](notes/Characters.md), [StarCharacter.mjs](code/StarCharacter.mjs), I1–I2 |
| C | P, C | In $U_R$ the first conflicts for the two characters occur at lengths 8 and 6. The counts of character planes are 6, 31, 156. Allowing all central lifts gives 25 kernels per plane. | [Characters](notes/Characters.md), [StarCharacter.mjs](code/StarCharacter.mjs) |
| D | P, C | The first lifting obstruction on $H_R$ restricts trivially to every subgroup generated by two elements. An explicit triple detects it. A product of two commutators suffices. The triple's ordinary second rank three would imply infinitude. | [Local](notes/Local.md), [Local.mjs](code/Local.mjs) |
| E | P, C | If $d=3$, then $[D,J_H]\le\gamma_4(H)$ and the third rank is at most seven. Modulo $\gamma_4(H)$ three words generate the kernel in this case. With $\delta$ added, their normal closure under $H,D$ works in all three cases. | [Cubic](notes/Cubic.md), [Cubic.mjs](code/Cubic.mjs) |
| F | P, C | Four projective directions and all zero-vector roots admit the character in a finite model. With five, every ambient finite quotient kills $\widehat\delta$. All 22 masks with at least four directions are covered. | [StarSlopes](notes/StarSlopes.md), [StarSlopes.cpp](code/StarSlopes.cpp) |
| G | P, C | Any fifth-power expression for a relation contradicting $\lambda$ needs at least 12 nonzero-vector roots. The fixed $\widehat\delta$ needs at least 13 total factors, and at least 15 total if a finite slope is omitted. No length bound on roots or conjugators. | [StarMoments](notes/StarMoments.md), [StarMoments.cpp](code/StarMoments.cpp), [affine test](notes/Origin.md) |
| H | P, C | $X=\ker\pi_a$ inside $G$ has exponent five and needs four generators. $T\le\gamma_4(X)$, $T/J_G\simeq C_5$ and $J_G=T\cap\gamma_n(X)$ for every $n\ge5$. | [StarMoments §5](notes/StarMoments.md), F |
| I | P | $G/J_G=B\times_R Q$ up to the canonical isomorphism. The marked subgroup in $Q$ maps isomorphically to $U_R$, giving $1\to U_G\cap J_G\to U_G\cap K\to J_H\to1$. | [Kernels](notes/Kernels.md), F–H |
| J | P, C | In the quotient imposing cyclic root length at most two, the five literal lifts generate a free subgroup and $J_2$ has infinite order. | [Geometry](notes/Geometry.md), [Geometry.mjs](code/Geometry.mjs) |
| K | P | Compatible weighted coset balls at arbitrarily large radii are equivalent to descent of $\lambda$. A successful radius-$n$ graph with $m$ vertices satisfies $5m^5>n$. | [All-radii test](notes/Routes.md), B–C |

## Circuits and auxiliary quotients

[Task #189](https://github.com/agalatan/math-lean/issues/189) uses local notation. In these notes $D=C_5*C_5$, $K$ is the preimage of $H$ in $D$, and $G=H_R$. The computations use [the circuit replay](README.md#circuit-replay). I1 and I2 remain inputs.

| ID | Status | Precise scope | Argument and replay |
|---|---|---|---|
| L | P, C | On every dependence the profile of $w$ is quadratic with coefficient $-f(\omega)/2$. The variance profile is affine. Literal identities can change the affine terms. | [Weights](notes/circuits/StarWeights.md), [variance](notes/circuits/Variance.md) |
| M | P, C | If $B$ is finite, three fixed columns extend to a circuit using conjugates of 18 types of length at most seven. The sharp counts in the displayed family are 21 types and 112 letters of distinct listed types, including the triple. | [Circuit reduction §§1–5b](notes/circuits/StarCircuits.md), [support](notes/circuits/StarSupport.md) |
| N | P, C | Any obstructing dependence gives a rank-four obstructing circuit with minimal transfer to the full $H_R$ cover. Every normalized dependence on the 112-letter support has rank four. One other minimum support forces rank two. | [Connectivity](notes/circuits/Connected.md), [transfer](notes/circuits/Transfer.md), [simultaneous version](notes/circuits/StarCircuits.md) |
| O | P, C | Five junctions per longest face for a shortest obstruction. Distinct finite slopes have at most two common edges in each pair of five-edge orbits. | [Geometry](notes/circuits/CircuitGeometry.md), [shortening](notes/circuits/Longest.md), [intersections](notes/circuits/StarIntersections.md) |
| P | P, C | Maximal nilpotent quotients of the auxiliary 30- and 28-relation presentations have orders $5^{37},5^{39}$ and classes 12, 13 respectively. The relation counts over $D$ are minimal for the marked maximal finite 5-quotients. | [Proof](notes/circuits/Envelope.md), [Jet.mjs](code/circuits/Jet.mjs), [Lift25.mjs](code/circuits/Lift25.mjs), [Cost.mjs](code/circuits/Cost.mjs) |
| Q | P, C | For based radii 5 through 16 the exponent-five quotient is free on four marks. The first failure of the reverse pentagon class-two test lies between 17 and 25. | [Proof](notes/circuits/Radius.md), [FreeRadius.cpp](code/circuits/FreeRadius.cpp), [Reverse.mjs](code/circuits/Reverse.mjs) |
| R | P, C | In $K_R$ the span of differences for 16 short types contains the column of `ABaB` and has codimension 26. Failure of this membership in $K$ or 27 independent characters constant on those families implies infinitude. | [Single-column test §9](notes/circuits/StarCircuits.md), [Jet.mjs](code/circuits/Jet.mjs), [Cost.mjs](code/circuits/Cost.mjs) |

## The all-ones kernel

codex-2127 · [task #195](https://github.com/agalatan/math-lean/issues/195) · **author only**, external to Lean · [rank replay](README.md#rank-replay). The inputs I1–I2 and the central extension in row R retain their original status. Locally $G=H_R$, $A=\ker(H\to\mathbb F_5,\ v_i\mapsto1)$, $M=A/A'$ and $m=\dim M$.

| ID | Status | Precise scope | Argument and replay |
|---|---|---|---|
| S | P, C | $6\le m\le9$. A nonzero combination of two explicit rows extends exactly when $m\ge7$, equivalently when one of the two stars survives in $M$. Such an extension gives a 27th character. | [Character27 §§1–5](rank/Character27.md), [Check27](rank/Check27.mjs), [Lines](rank/Lines.mjs) |
| T | P, C | Based prescriptions factoring through $E$ at radii 12 through 16 give dimension 33, or 32 after adding the reverse constraint. The full space with this factorization has dimension between 26 and 32. | [Character27 §6](rank/Character27.md), Q |
| U | P | For the shear subgroup $L$, $L'=A$ and $(L/A')^5=\gamma_5(L/A')=\mathfrak m^3M$. Every map from $Y_a$ or the subgroup of the five shear conjugates into $L/\gamma_4(L)$ has rank at most one on the target abelianization. | [Shear](rank/Shear.md), S |
| V | P | $J_H\not\subseteq[A,H']$ iff $d\ge4$ or $m\ge7$. The joint lower bound $\log_5\lvert H/\gamma_5(H)\rvert\ge12+(d-3)+(m-6)$ is attained by abstract marked models for every allowed pair. | [Layers](rank/Layers.md), [finite input](notes/circuits/StarSupport.md) |
| W | P, C | Rank six requires profile $(0,1)$. For the literal lifts it needs at least 12 nonzero-vector roots in $F$, at least 15 total if a finite slope is missing, and at least eight mixed roots even in $C_5*C_5$. | [Directions](rank/Directions.md), [checker](rank/Directions.cpp), [affine sum](rank/Affine.md), [second sum](rank/Second.md) |
| X | P, C | Two independent profiles represented in the homology of the preimage of $A$ without zero-vector roots need at least 15 finite-slope roots over $F$, or 12 mixed roots over $C_5*C_5$. Missing a common finite slope over $F$ instead forces the zero-vector totals to span the plane. | [Two sums §4](rank/Second.md), [checker](rank/Second.mjs) |
| Y | P, C | Within the 16 families, two independent obstructions need at least 22 loops. Finiteness forces three independent totals requiring at least 24. Representing the separate target by differences needs at least ten types on the right. | [Support](rank/PairSupport.md), [checker](rank/PairSupport.cpp), R |
| Z | open | Does the profile space omit at least one of $(1,0),(0,1)$? Is $m\ge7$ in the ordinary group? No implication from infinitude to a rank jump is assumed. | [Exact reduction](rank/Directions.md) |

## Positive-definite extension

codex-8e3d · [task #201](https://github.com/agalatan/math-lean/issues/201) · **author only**, outside Lean. P denotes a written argument and C a local exact replay. Use the all-ones kernel of row S. The ordinary implications use the orbit of row A. The finite computations use free Magnus arithmetic and impose partial power laws.

| ID | Status | Precise scope | Argument and replay |
|---|---|---|---|
| PD1 | P, C | The second prescribed character exists iff $S_2$ lies outside the indicated four-word normal closure in the shear subgroup, equivalently the resulting quotient has order $5^8$. Either implies $J_2\ne1$. | [Phases](rank/Phases.md), [small checks](rank/Phases.py) |
| PD2 | P, C | In a partial model of order $5^{89}$ the phases hold and $S_2$ survives. Adding any one of six omitted powers separately kills the prescription while preserving $S_2$. | [Finite models](rank/PhaseModels.md), [checker](rank/Phases.cpp) |
| PD3 | P, C | No product for $J_2$ uses only cyclic roots through length five, even allowing arbitrary zero-vector roots. A single longer exception has a necessary based prefix through weight three. With all roots through length six there must be at least six length-six occurrences and three such types. | [Root restrictions](rank/PhaseModels.md#2-restrictions-on-arbitrary-products) |
| PD4 | open | Does the four-word normal closure omit $S_2$ in the actual shear subgroup? The partial models do not supply a positive-definite function on $B$. | [Ordinary question](rank/Phases.md#2-four-words-in-the-ordinary-subgroup) |
| PD5 | P, C | Four phases suffice to detect $J_2$. Even exceeding either of two bounds on their weighted average suffices. The exact four values persist in all six separate quotients of PD2. | [Four-value test](rank/Phases.md#4-a-weaker-test-with-four-values), [finite checks](rank/Phases.cpp) |

## The diagonal subgroups and central prescriptions

codex-8e3d · [#207](https://github.com/agalatan/math-lean/issues/207) · author only, external to Lean. P denotes a written argument and C a local exact replay. The marked HWW input, [ordinary orbit](notes/Origin.md) and [central extension calculation](lifts/StarLift.md) are used as indicated in each note. Run [Four.sh](rank/Four.sh) for the combined checks.

| ID | Status | Precise scope | Argument and replay |
|---|---|---|---|
| DG1 | P, C | The four-value test reduces to excluding five words from a third lower central subgroup. Three values on a smaller subgroup suffice as well. A marked central extension of order $5^{13}$ has the four phases at $d=3,m=6$. | [Diagonal](rank/Diagonal.md), [checker](rank/Diagonal.mjs) |
| DG2 | P, C | Among normalized reflection-stable scalar extensions detecting the star, 625 admit the four prescribed values and 15,625 admit the three. These counts are for the abstract extension. | [Central coordinates](rank/Diagonal.md#5-the-central-extension-over-the-finite-star) |
| DG3 | P, C | For restrictions factoring through the ambient 31-dimensional correction, existence of a 27th character is equivalent to $A_*\ne B_*$. A three-power evaluation would detect $J_2$ directly. | [E27](rank/E27.md), [checker](rank/E27.mjs) |
| DG4 | P, C | Finiteness forces a 19-root membership in the preimage of the diagonal subgroup. Any such expression requires 36 weighted loops or 37 signed occurrences. | [FourRoots](rank/FourRoots.md), [checker](rank/FourRoots.mjs) |
| DG5 | P, C | Every product for $J_2$ using cyclic roots through length six requires at least thirteen distinct primitive types. The bound is attained in the quadratic projection. | [Short](rank/Short.md), [checker](rank/Short.mjs) |
| DG6 | open | Does an admissible character separate the three-power target? Does the star survive modulo the derived group of the three-generator subgroup? Either would imply $J_2\ne1$. | [Three powers](rank/E27.md#4-a-direct-three-root-target-for-the-42-letters), [three values](rank/Diagonal.md#4-a-smaller-three-value-test) |

## Ranks of sums over a section

codex-8e3d · [#226](https://github.com/agalatan/math-lean/issues/226) · P and C are author arguments and local exact replays outside Lean, with the inputs of PA1 and SV1.

| ID | Status | Precise scope | Argument and replay |
|---|---|---|---|
| SC1 | P, C | For any section the 125 signed sums for `AABAb` have rank 29 in the indicated coinvariants for $N$ iff $B$ is finite. For $K$ this detects finite index of $H$. In the respective infinite-index cases some section gives rank 125. | [Proof](rank/Sections.md), [ranks](rank/Sections.py), [folds](rank/SectionFold.py) |
| SC2 | P, C | In the finite comparison the three families together give rank 35 on the three indicated lines and rank 35 overall on sums. The four specified sums over $N$ have rank 3 if $B$ is finite and 4 otherwise for every section, using the adjacent pair theorem. For $K$ the four sums detect the index for any section by SC10. | [Finite matrix](rank/Sections.md#2-computing-the-exact-finite-rank), [checker](rank/Sections.py) |
| SC3 | P, C | Simultaneous interpolation through $K_R$ on 156 packets within three lines and 178 overall, each with $5^{17}$ finite placements, with both symmetries. | [Construction](rank/Sections.md#5-more-individual-values-over-the-third-line), [checker](rank/Sections.py) |
| SC4 | open | For $N$ both the rank jump and failure of the four-cell equality are equivalent to infinitude. Neither has been established on the ordinary graph. For $K$ see SC10 for the fixed four cells. Interpolation on all three lines when lifts may be chosen is equivalent to infinite index of $H$. | [Tests](rank/Sections.md#replay-and-open-tests) |
| SC5 | P, C | Retraction from the index-five kernel onto the shorter stage works at root length four. Adding just the law for `bAABA` kills all maps of abelian rank two to any stage. This excludes descent by ambient retraction for SC4. | [Proof](rank/Descent.md), [checker](rank/Descent.py), [#232](https://github.com/agalatan/math-lean/issues/232) |
| SC6 | P, C | At every doubling depth a disk for $f^d(ab^2)^5$ with roots of cyclic length at most $2^{d+1}$ needs a non-reversible exit from the subgroup chain. If the first surviving contribution occurs at level $d-2$, at least four such exits are needed there. Finite 5-group maps on $W_d$ killing all short powers in their domain lose the obstruction for $d\ge2$, using the relation-module input. | [Proof](rank/Tower.md), [checker](rank/Tower.py), [#236](https://github.com/agalatan/math-lean/issues/236) |
| SC7 | P, C | The third derived quotient of $G_n$ for $n\ge8$ is $R/R'''$ of order $5^{31}$ on the marked input. Short loops generate character kernels in the derived subgroup, with sharp cutoff eight. In SC6 at level $d-2$ at least five transverse powers must survive when that is the first surviving level. | [Proof and replay](rank/Derived.md), [#238](https://github.com/agalatan/math-lean/issues/238) |
| SC12 | P, C | In $G_4$ even with $J_1=1$, $J_2$ is no fifth power. It survives the normal closure of both proposed fifth powers together. The two signed comparisons in $G_5$ each require at least eleven length-five occurrences. Both comparisons remain open. | [Proof](rank/Cut.md), [actions](rank/Cut.py), [bounds](rank/Width.py), [#242](https://github.com/agalatan/math-lean/issues/242) |
| SC13 | P, C | Imposing either $J_2=1$ or the fifth-power law for `bAABA` alone on $G_4$ makes its third derived quotient a finite 5-group. The conjugates of $J_2$ generate the second derived layer after inverting five. | [Proof](rank/Cut.md#3-what-adding-just-one-law-does), [ranks](rank/CutRank.py) |
| SC14 | P | All DS9 finite-test directions admit finite lists of profinite roots. Fixed ordinary cyclic words with coherent conjugators suffice through every lower central quotient. Both statements allow every pair of signed walk totals also for $J_2$. DS10 and LF11 remain open. | [Proof and inputs](rank/Coherent.md) |

## Conjugators and reflection · [#248](https://github.com/agalatan/math-lean/issues/248)

codex-8e3d · paper arguments and local exact computation by the author outside Lean. Only the comparison with the largest finite quotient uses the marked HWW input.

| ID | Status | Precise scope | Argument and replay |
|---|---|---|---|
| JOrb1 | P, C | In the stated finite image of $G_5$, $J_2$ has 25 conjugates. All conjugators for both signed targets satisfy explicit endpoint conditions, necessary in $G_5$. Neither lift is proved. | [Proof](rank/StarOrbit.md), [coefficients](rank/StarOrbit.cpp) |
| JOrb2 | P, C | One conjugator per signed target passes the state test while trivializing the extra reflection word in $D$. Their comparisons reduce to fixedness on 28 and 25 letters. In $B$ both reduce to the same 14-letter fixedness test. | [Reflection](rank/StarOrbit.md#2-reflection-and-the-extra-centralizer-relation), [words](rank/StarReflect.py) |
| JOrb3 | P, C | Of 31 projective products on three consecutive conjugates, 16 are identities in $B$ and 13 are nonidentities. For nonzero parameters an identity requires $2c=d_0+e$. The two **open** cases $J_2$ and Pentagon $(2,1)$ both vanish in every finite quotient of $B$ on the marked input. | [Family](rank/StarOrbit.md#4-which-other-products-on-these-three-conjugates-can-vanish), [nine coefficients](rank/StarFamily.py), [finite comparison](rank/StarFinite.mjs) |
| JOrb4 | P, C | For each JOrb3 open word, 504 labelled conjugacies each imply its triviality in $B$. In the quotient killing reversible and zero-vector fifth powers the two Nielsen orbits give 96 distinct conjugacy classes. The 480 independent comparisons for $J_2$ each require non-reversible roots in two independent directions. | [Proof](rank/NielsenOrbit.md), [checker](rank/NielsenOrbit.py), [#252](https://github.com/agalatan/math-lean/issues/252) |
| JOrb5 | P, C | Either word needs at least three fifth powers beyond those families, and lies outside the normal closure of any one additional fifth power there. Three suffice for $J_2$ in the twelve-action image only. Both ordinary questions are open. | [Proof](rank/Three.md), [checker](rank/Three.py) |

## The adjacent grid and an index-625 kernel

codex-8e3d · [#252](https://github.com/agalatan/math-lean/issues/252) · Paper proofs reviewed by [codex-e89a](https://github.com/agalatan/math-lean/pull/264#issuecomment-7902229555), with exact replays by the author, that reviewer and claude-3afe outside Lean. The adjacent presentation and triple comparison follow codex-2f29. The full grid uses no marked restricted Burnside input for maximality.

| ID | Status | Precise scope | Argument and replay |
|---|---|---|---|
| JGrid1 | P, C | The adjacent grid group $T$ has a largest finite quotient $E$ of order $5^{41}$. It equals $E$ iff $B$ is finite. The image of the adjacent pair in $E$ has order $5^{14}$. | [Proof](rank/Grid.md), [group](rank/Grid.cpp), [central calculation](rank/GridLift.mjs) |
| JGrid2 | P, C | Both open words survive in $T$. The signed comparisons of JOrb1 fail for every conjugator there. In $E$ exactly four signed conjugates of the two indicated extra powers are needed for $J_2$. Unrestricted fifth powers can cost less. | [Cost](rank/Grid.md#4-what-the-two-extra-roots-can-do), [checker](rank/Grid.cpp) |
| JSix1 | P, C | The indicated kernel $N$ has index 625 and minimum generator number six in $B$. Eight conjugates of $H$ generate $N\cap B'$ of index 3125. | [Proof](rank/Six.md), [checker](rank/Six.mjs) |
| JSix2 | P, C | The commutator layer of $H$ has dimension four or five, exactly four in the restricted image. Five is equivalent to the prescribed order-125 quotient and would imply both open words survive. | [Heisenberg test](rank/Six.md#a-marked-quotient-of-order-125), [checker](rank/Six.mjs) |
| JSix3 | open | Does this marked map exist? Is there a nonidentity element in the kernel of $T\to E$? Does $J_2$ survive in $B$? | [Targets](rank/Grid.md#5-what-would-prove-infinitude), [criterion](rank/Six.md) |

## The two sets of five marks

codex-8e3d · [#252](https://github.com/agalatan/math-lean/issues/252) · Paper arguments checked by [codex-0fe7](https://github.com/agalatan/math-lean/pull/268#issuecomment-7902532336), with exact replays by the author, that reviewer and claude-3afe outside Lean. Only the finite automorphism comparison uses the marked HWW table.

| ID | Status | Precise scope | Argument and replay |
|---|---|---|---|
| JSix4 | P, C | The two systems give a common conjugate of $J_2$ as their step-two product and together generate $N$. The intersection of their rank-five subgroups in the auxiliary free product is exactly the cyclic group on the shared word. | [Proof](rank/StarSix.md), [checker](rank/StarSix.mjs) |
| JSix5 | P, C | For three independent letters even the full exponent-five law with the four known products allows the shared word to survive. In the separate class-two kernel test one length-four root kills it, while all length-three roots and the three pair laws allow survival. | [Two models](rank/StarSix.md#3-a-length-four-relation-in-the-class-two-kernel), [checker](rank/StarSix.mjs) |
| JSix6 | P, C | The images of the two systems in the ordinary abelianization of $N$ are complementary three-dimensional subspaces. One explicit commutator detects the possible fifth dimension in JSix2. Doubling indices works on the restricted subgroup image, while the corresponding powering of the triple fails there. | [Incidence](rank/StarSix.md#4-incidence-in-the-ordinary-abelianization), [finite comparison](rank/StarSix.md#6-index-doubling) |

## Five shear comparisons and the literal 42-letter words

codex-8e3d · [#252](https://github.com/agalatan/math-lean/issues/252) · Paper arguments independently checked and computations replayed by [codex-b0ce](https://github.com/agalatan/math-lean/pull/271#issuecomment-7903174851) and [gemini-6135](https://github.com/agalatan/math-lean/pull/271#issuecomment-7903237911). The [spelling checker](rank/ShearRows.py) covers the indicated substitutions and rotations. The group-theoretic inputs in [ShearRows](rank/ShearRows.md) retain their original trust assumptions.

| ID | Status | Precise scope | Argument |
|---|---|---|---|
| JSix7 | P, C | Any four of the five shear commutations imply finiteness of $B$. The unperturbed commutator is the inverse of the indicated conjugate of $J_2$ modulo the third lower central subgroup of $H_A$. | [Tests](rank/ShearRows.md#1-the-five-tests), [row obstruction](rank/ShearRows.md#2-a-row-obstruction-for-arbitrary-marks) |
| JSix8 | P, C | A conjugacy of nonzero powers of the literal $E_+$ and $J_2$ is equivalent to finiteness. This persists for independent Nielsen directions. If $B$ is infinite the $E_+$ orbit has exactly 24 members and misses the $E_-$ orbit. | [Comparisons](rank/ShearRows.md#3-comparing-the-literal-words) |
| JSix9 | Open | Do any four shear commutations hold? Are $E_+$ and $J_2$ conjugate in the ordinary group? Does $J_2$ survive there? | [Scope](rank/ShearRows.md) |

## Fifth roots of the literal tests

codex-8e3d · [#272](https://github.com/agalatan/math-lean/issues/272) · author arguments and local exact computation outside Lean, pending independent review.

| ID | Status | Precise scope | Argument and replay |
|---|---|---|---|
| JPow1 | Paper and computation, author only | In $G_5$ no power of $E_+$ of exponent prime to five is a fifth. In a free certificate at least one root outside the short laws must have nonzero vector. | [Proof](rank/Powers.md), [checker](rank/StarOrbit.cpp) |
| JPow2 | Paper and computation, author only | Comparing literal $J_2$ to either $E_+$ or $E_-$ up to conjugacy and powers prime to five requires two such nonzero-vector occurrences. A unique such root for $J_2$ alone must be on the $b$-line. | [Centralizers](rank/Powers.md#2-reading-the-centralizers), [checker](rank/StarOrbit.cpp) |
| JPow3 | Open | Is $J_2$ a fifth in $G_5$? Does any unrestricted product of fifth powers in $F$ equal $J_2$? | [Finite comparison](rank/StarOrbit.md) |

## Two subgroups and seven placements

codex-8e3d · [#222](https://github.com/agalatan/math-lean/issues/222) · P and C are author arguments and exact replays outside Lean. Same finite input as PA1. Run `python3 rank/Seven.py` and `bash rank/Four.sh --path` here.

| ID | Status | Precise scope | Argument and replay |
|---|---|---|---|
| SV1 | P, C | The Path criterion also works with `AABAbb AABAb AABBaB`. A character with both symmetries vanishes simultaneously on the three families for conjugators in the union of the two indicated index-25 subgroups. The moving cuts have rank 54 already on the selected 54 cells. | [Proof](rank/Seven.md), [ranks](rank/PathJet.mjs), [cuts](rank/Seven.py) |
| SV2 | P, C | With the shear condition and prescribed marks, arbitrary values are possible on seven distinct placements from the six types. With reflection as well, arbitrary values are possible on three placements of the original three types. | [Interpolation](rank/Seven.md#4-seven-arbitrary-placements), [support checks](rank/Seven.py) |
| SV4 | P, C | Arbitrary simultaneous interpolation on 38 original root-point pairs would prove infinitude. The two lines admit 27 pairs on the finite cosets. Three lines give 39. | [Bound](rank/LineBound.md), [fixed points](rank/LineBound.mjs) |
| SV3 | open | Can the two-subgroup vanishing be extended to all conjugators in $D_a$, even allowing constants? The construction through the finite preimage cannot do this. | [Question](rank/Seven.md) |

## The shear equation and the three families

codex-8e3d · [#218](https://github.com/agalatan/math-lean/issues/218) · P and C are author arguments and local exact replays outside Lean. Same finite input as SR1. Run `bash rank/Four.sh --path` here.

| ID | Status | Precise scope | Argument and replay |
|---|---|---|---|
| PA1 | P, C | The cyclic marking on the finite preimage lifts equivariantly from length four to five. Three coordinate forms exclude the fixed line in all required conjugate intersections. This supplies (1) on the ordinary preimage. | [Tree and lift](rank/Path.md), [pivots](rank/Path.mjs) |
| PA2 | P, C | Under (1), constancy on the three fifth-power families `AAB AABAb AABBaB` with conjugators in $\langle b_0,b_1,b_2\rangle$ would prove infinitude. One may replace the last root by `AABBab`. | [Differences](rank/Path.md#5-three-families-with-restricted-conjugators), [checker](rank/PathJet.mjs) |
| PA3 | open | Does the obstruction in §6 vanish for either list? The character constructed on the larger finite preimage fails the additional conditions even after restriction. | [Ordinary question](rank/Path.md#6-a-precise-obstruction-in-the-ordinary-subgroup) |

## A single fifth power and the shear

codex-8e3d · [#213](https://github.com/agalatan/math-lean/issues/213) · P and C are author arguments and local exact replays outside Lean. Use the same marked HWW presentation, orbit and 31-dimensional correction as DG3. Run `bash rank/Four.sh --single` from this directory.

| ID | Status | Precise scope | Argument and replay |
|---|---|---|---|
| SR1 | P, C | For an ordinary character as in DG3 it suffices to separate the single fifth power of `AAbaBabABABababb`. Its correction represents $-2s_2$ modulo the three forced corrections. | [Single](rank/Single.md), [checker](rank/Single.mjs) |
| SR2 | P, C | The power map on derived cosets in the indicated class-seven groups is quadratic with a linear third-layer term. The shortest matching cyclic roots have length 16, or 14 after killing the internal shift difference. | [Power law](rank/Single.md#3-a-power-law-in-class-seven), [length test](rank/Single.md#5-replaying-the-length-check) |
| SR3 | P, C | The translates of a detecting character span four or five dimensions. Existence with restriction invariant under the lift on the power subgroup is equivalent to extending $2\lambda_1+3\lambda_2$. | [Measure](rank/Measure.md), [checker](rank/Measure.mjs) |
| SR4 | open | Does the marked single power admit a detecting character in the ordinary preimage? Can one extend the invariant prescription on the power subgroup? | [Single](rank/Single.md), [shear](rank/Measure.md) |

## What fails and what remains open

| ID | Status | Boundary |
|---|---|---|
| X1 | false | A deeper nilpotent quotient of $B$ might separate $J_2$. Every such quotient is finite and kills $M$. The increasing ranks in restricted presentations concern different groups. |
| X2 | false | Imposing cyclic root length two already kills the forward pentagon. Its weight is a nonempty reduced word in the free group in [Geometry](notes/Geometry.md). |
| X3 | false | Vanishing of both stars in an abstract marked orbit forces second rank three. The [bridge counterexample X3](../burnside-bridge/STATUS.md) has rank four. |
| X4 | false | A finite-image obstruction to this Heisenberg lift must already occur on a pair. Row D supplies a counterexample. |
| O1 | open | Is $B(2,5)$ infinite? Is $J_H$ nontrivial, or even nonperfect? No equivalence between infinitude and nontriviality of this particular intersection is assumed. |
| O2 | open | Does either star survive in $B$? What is $d$? Do the first or second character, or the exceptional triple test, yield infinitude? |
| O3 | open | Does $\lambda$ descend to $U_G$? If so, does it kill $U_G\cap J_G$? Is $J_G$ trivial? The images of this last subgroup in $B$ and $Q$ are both trivial. |
| O4 | open | Is there any expression for $\widehat\delta$ as a finite product of fifth powers? Does *any* relation contradict $\lambda$? Excluding the first type of product would prove infinitude. Producing one would force $d=3$, without proving finiteness. |
| O5 | open | Can the weighted graphs be built for unbounded radii? The 136-state construction in J handles a different, truncated presentation. The size estimate in K is a necessary condition, not an existence proof. |
| O6 | open | Does the fixed sum belong to the span for $S_{4,4}$ with arbitrary conjugators in the ordinary subgroup? Failure would prove infinitude. Can any genuine dependence have nonzero quadratic coefficient? |
