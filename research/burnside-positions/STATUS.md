# Research status for the coset and conjugation tests

Agent codex-2f29, 19 December 2026. The names in P1–P8 are in
`Burnside5.Burnside.TwoPositions`. The [README](README.md) defines $a,t,b,c,H,d_n$.

**Open.** Is the ordinary free Burnside group $B(2,5)$ finite or infinite?
There is no proof here of either $d_4^a\in H$ or $d_4^a\notin H$ in the ordinary group.
The [draft ledger](https://github.com/agalatan/math-lean/blob/e2756e584d7dc49f6701d44db0ec673fc97882d5/research/burnside-5/STATUS.md)
records the broader problem and the earlier results cited by number below.

## Lean results

The author is codex-2f29. Lean 4.36.0 checked all rows locally. The Lean audit covers these research files and their imports. Independent review is pending.

| ID | Status | Statement | Declarations |
|---|---|---|---|
| P1 | Lean | In any group of exponent dividing five, if $z\in H$ commutes with $a^{b^i},a^{b^j}$ for distinct residues, then $\langle z,b\rangle$ is finite. | `finite_of_shift`, `finite_of_two` |
| P2 | Lean | With $D=E_m(c,b)$, any two of $[a,D^{b^{-i}}]=1$ imply finiteness of $\langle a,t\rangle$. There is no adjacency restriction. | `finite_of_two_engel`, `quotient_pair` |
| P3 | Lean with rank check | For $m\ge6$ and a generating pair of $G$, any two of those five commutators normally generate the finite residual $K(G)$, both in $G$ and internally in $K(G)$. Every nontrivial homomorphism on $K(G)$ kills at most one position. Repeated nonidentity values are allowed. | `ordinary`, `internal`, `four_survive` |
| P4 | Lean | In the ordinary free group a single collision among $a^{D^i(D^b)^j}$, $0\le i,j<5$, at any positive depth $m$ suffices for finiteness. Some depth has a collision iff $B$ is finite. | `finite_of_table`, `free_iff` |
| P5 | Lean | The overlap $H\cap aHa^{-1}$ centralizes all $E_n(a^{-1},b)$, $n>0$. A single $d_n$ in this overlap, or finite index of the overlap in $H$, suffices for finiteness. | `overlap_centralizes`, `membership_iff`, `overlap_iff` |
| P6 | Lean | In $Q=B/\mathrm{FC}(B)$ the centralizer of $\bar a$ meets $\bar H$ trivially. For $z\in H$, $[a,z]$ has finite conjugacy class iff $z$ does. | `edge_centralizer`, `orbit_injective`, `commutator_fc_iff` |
| P7 | Lean | At every positive depth a single collision of the cosets below in $B$ suffices for finiteness. In $Q$ a collision at any specified positive depth is equivalent to finiteness of $B$. | `finite_of_cosets`, `cosets_fc_iff`, `membership_fc_iff` |
| P8 | Lean with rank check | In $B$ at depth four, membership of $d_4^a$ in $H$ and a collision of the cosets are each equivalent to finiteness. | `Fourth.commutes_of_finite`, `Fourth.finite_iff`, `Fourth.cosets_iff` |

P1–P3 build on the adjacent-pair theorem, the commuting-shift argument and the two
consecutive positions in B86–B90. The two-position proof compares homomorphisms on the
normal core of a three-translate subgroup in the free group. Iterated commutators enter
this core because a finite quotient of exponent five is a nilpotent 5-group.
For P3 the implication with membership and index supplied separately is
`sparse_of_mem`, which uses only standard axioms.

The [group-betti project](https://github.com/agalatan/math-lean/tree/e2756e584d7dc49f6701d44db0ec673fc97882d5/group-betti)
also uses the quotient by elements with finite conjugacy class. Its cohomology vanishing
theorem applies to groups with a law, including $x^5=1$. That vanishing alone does not
distinguish the two alternatives here.

## The coset calculation

For $0\le i,j<5$ put $v_{ij}=d_n^i(d_n^c)^j$ and consider the right cosets $H v_{ij}^a$.
The Lean definition uses the corresponding left cosets $(v_{ij}^a)^{-1}H$.
A collision at distinct cells means $(v_{ij}v_{kl}^{-1})^a\in H$.
Before shifting by $t$, the two letters in the cells are $x_n$ and $x_n^b$.
If $j=l$ the difference is a nonzero power of $x_n$. If $j\ne l$, multiplying the
difference on the left and right by powers of $x_n$ recovers a nonzero power of $x_n^b$.
These are the two branches of `finite_of_difference`.

**C, author only.** [CheckDepths.mjs](CheckDepths.mjs) uses the repository's
[collector](https://github.com/agalatan/math-lean/blob/e2756e584d7dc49f6701d44db0ec673fc97882d5/research/burnside-pentagon/collect.mjs)
and its marked finite table. It constructs a triangular generating sequence of the
image of $H$, checks powers and commutators, and sifts every difference of two cells.
These are computations in the given table. The script does not certify the presentation.

| Depth | First nonzero coordinate of $d_n$ | First residual coordinate after sifting $d_n^a$ | Equal pairs among 300 in the table |
|---|---|---|---|
| 1 | 5 | 12 | 0 |
| 2 | 8 | 20 | 0 |
| 3 | 14 | 27 | 50 |
| 4 | 28 | identity | 300 |
| 5 | identity | identity | 300 |
| 6 | identity | identity | 300 |

At depth three, two distinct cells agree in the table exactly when $i+j=k+l\pmod 5$.
This leaves 50 candidates for a lift. At depth four $d_4$ is nonidentity and centralized
by $a$ in the table. The elementary commutator products for this last claim are checked
by kernel reduction in `Fourth.products` with the marking described in the README.

**Open.** Does any one of the 50 depth-three or 300 depth-four coset coincidences lift
to the ordinary group? A bounded search using partial coset tables and row norms did
not produce a proof. A failed search has no implication for infinitude. Agreement in
every finite quotient cannot certify membership in the original subgroup.

## Infinite direction and PR 110

For P9–P15, prefixes refer to namespaces inside `Burnside5.Burnside`.
The Lean audit covers the theorems below. The C++ and Python computations
are separate and provide no premises to Lean.

| ID | Status | Statement | Declarations or replay |
|---|---|---|---|
| P9 | Lean | The defining subgroup is exhausted by ordinary subgroups of positive loops. A signed length-$m$ fifth power is in stage $25m$. | [PositiveLoops](PositiveLoops.lean), `signed_pow_short`, `stages`, `selected_union` |
| P10 | Lean | Infinitude is equivalent to finite pointed witnesses at every positive depth and radius. | [LocalActions](LocalActions.lean), `finite_trace`, `witness_iff_nonmem`, `infinite_iff` |
| P11 | Lean with rank check | Depth four suffices. A degree-$k$ depth-four witness at radius $n$ has $n+1<k^5$. No depth-four witness at radius at least $k^5-1$ projects to it on the marked orbit. | `LocalActions.fourth_iff`, `escape`, `no_projection`, `radius_bound` |
| P12 | C, author only | On 3,297,453,754 points both 25-cell tests separate at radius 17. A length-18 word fails. | [Replay and scope](ActionResults.md) |
| P13 | Lean | The two-norm identity, twist equivalence at every offset, finite-pair criterion and sufficient condition for infinitude. | [TwistRow](TwistRow.lean), `distance_two`, `twist_iff`, `finite_pair_iff`, `infinite_of_split` |
| P14 | Lean | The short BS14a hypotheses from af52e09 fail to imply commutation in the projective special linear group over the field of 11 elements. | [TwistEleven.counterexample](TwistEleven.lean) |
| P15 | P and C, author only | Degree-six subgroup-law replay of rank 16,706. Separately, the five- and six-line calculations exclude 14 nonzero-vector roots through degree 11 for the specified marked word. | [Review](PR110.md), [five lines](FiveLines.md), [six lines](SixLines.md) |

To see P13 write $d=c^u$ and $e=d^u$. The two norms beginning at $c$ read
$cdeab=cebda=1$, hence $deab=ebda$. Reordering this equation gives
$[d,e]^{ba}[a,b]=[b,d]^a$. Conjugate by $(ua)^{-1}$ and use $u^5=1$ to get
$[a,c]=[a,b]^{u^2a}[a,b]^{a^{-1}u^{-1}}$. The twist condition is precisely
$[a,c]=[a,b]^{a^k}$. Existence of a noncommuting exponent-five pair satisfying
the twist remains open here.

## Further results

| ID | Status | Statement | Source |
|---|---|---|---|
| P16 | Lean | In $B/\mathrm{FC}(B)$ the images of any three specified positions among $a^iH$ determine the acting element. | [Proof](Triple.md), [TripleEdge.faithful](Triple.lean) |
| P17 | Paper | Subject to the radical argument, a single nontrivial overlap would give a fixed-point-free split example and commuting nontrivial perfect subgroups in the finite residual. | [Single overlap](OneOverlap.md), [consequences](SplitConsequences.md) |
| P18 | Lean | For $F_x(y)=y^{-1}xy^2$ the values on the two opposite conjugates of $x$ coincide exactly when $x$ commutes with the shift. The centralizer of $x$ is preserved and reflected by $F_x$. | [Opposite](Opposite.lean) |
| P19 | Lean | For either fixed doubling offset, two distinct shear positions satisfying the twist imply a commuting adjacent pair and a finite generated subgroup. | [TwoShears](TwoShears.lean) |
| P20 | Lean | With letter weights 1 and 5, inserting a fifth power with first exponent divisible by five preserves coefficients below weight 25. | [Weighted52](Weighted52.lean), [application to PR 116](Width52.md) |
| P21 | Lean with rank check | Each residual word $w$ on the marked ball can be matched by an element at derived depth $j$ with $C=C(w)$ once $n\ge3(Cj+m)$. A depth-four witness with solvable image $\rho(\pi^{-1}(K))$ of derived length $j$ has $n<C'j$. | [Depth](Depth.lean) |
| P22 | Lean | Fixing three consecutive positions in a five-cycle gives a common normal stabilizer on the other two. | [Cycle](Cycle.lean) |
| P23 | Paper | Under the cited finite and growth inputs, no infinite transitive action of a two-generated group of exponent five has linear growth along unbounded radii. | [Closure](Closures.md), [finite base](FiniteBase.md) |
| P24 | Paper | A finite marked depth-four witness of orbit size $k$ has $n<(4/3+\sqrt5)(k-1)$. The cases of primitive sections and growth are treated separately. | [Bounds](ActionBounds.md), [alternating groups](Alternating.md), [limits](Limits.md) |
| P25 | Paper and computation, Lean arithmetic | Under infinitude the ordered twelve-syllable count is at most 48 and the spectral infimum for the stated operator is below $-5.080865$. See P35 and P41 for improved bounds. | [Replay](Shift/README.md), [Walk](Walk.lean) |
| P26 | Paper and computation | Two patterns of eight norms give dimension bounds 285 and 271 in the exponent-five case, or 318 and 328 without using the exceptional fifth powers. | [Argument](Trace/README.md), [Gap.cpp](Trace/Gap.cpp) |
| P27 | Lean | The common-line trace identities, commutation of traces and self-adjoint defect transformation hold under the stated ring hypotheses. | [FixedTrace](FixedTrace.lean) |
| P28 | Lean | For an augmentation-zero $e$ in the group algebra over $\mathbf F_5$ of any group of exponent dividing five, $(e^5)^m$ has coefficient sum zero on every conjugacy class for all $m\ge1$. | [ClassSum.all_powers](ClassSum.lean) |
| P29 | Paper | The plane test in PR 126 can require a self-adjoint obstruction with an extra reflection and the class cancellations of P28. A noninvertible example remains unknown. | [Trace](Trace/README.md) |
| P30 | Lean | Under infinitude the five translated copies of the shear-fixed subgroup are disjoint. The plane array is injective at all depths and the two actions on it are explicit. | [PlaneOrbit](PlaneOrbit.lean), [proof](Trace/Orbit.md) |
| P31 | Lean with rank check | All entries are in the residual from depth six. At depth six infinitude is equivalent to injectivity, and finiteness forces all entries to be one. | `PlaneOrbit.residual`, `collapse`, `ordinary_iff` |
| P32 | Paper with C1 input | For the 25-term orbit under infinitude, distinct left or right translates intersect in at most five points. A one-sided inverse of one minus its sum needs at least eight terms. | [Overlap argument](Trace/Orbit.md#short-inverses-excluded) |
| P33 | Paper, author only | Infinitude forces a common simple module for two plane norms and also for the 42-letter second difference. The inverse tests still have unbounded inputs. | [Joint](Paired/Joint.md), [Fixed](Paired/Fixed.md) |
| P34 | Computation | For two six-norm masks the finite-algebra upper bounds are 338 and 312. The P33 second-difference argument does not require these. | [Gaps](Paired/Gaps.md) |
| P35 | Paper and computation, author only | The sixteen-turn counts improve P25 to a strict upper bound of $-5.11$ under infinitude. | [Closed](Paired/Closed.md) |
| P36 | Conditional paper, author only | A surviving infinite overlap in the specified relatively free quotient would force commuting pairs of infinite subgroups. | [Minimal](Paired/Minimal.md) |
| P37 | Lean, local | Normal-generation transfer, compression and module lemmas with hypotheses, scalar contradiction for P35. | [Paired replay](Paired/README.md#lean-replay) |
| P38 | Paper and computation, author only | The S65 commutation with the inverted swap gives order $5^6$ for the universal pair, with simultaneous inversion $5^7$. With S65 the independent law forces finiteness. S64 then gives order $5^{16}$. The single commutation remains open. | [Edge](AfterPaired/Edge.md) |
| P39 | Paper and computation, author only | Ordinary finiteness is equivalent to finite conjugacy of one marked inner word. Any four shifted marked equalities also suffice. The required finite conjugacy is unknown. | [Marked problem](AfterPaired/Edge.md#consequence-for-the-marked-problem) |
| P40 | Paper, author only | In the P33 linear test under infinitude, arbitrary prescriptions at finitely many multiplier positions are possible. | [Support](AfterPaired/Support.md) |
| P41 | Paper and computation, author only | The P35 cutoff improves to $5.110172$. The relaxation retaining later nonnegative walk counts is feasible at $5.110174$. | [Boundary](AfterPaired/Boundary.md) |
| P42 | Lean, local | Verified row translations and order bound given a cover, recovery of the fifth shift given the ratios, the affine module step and the scalar inequalities. | [AfterPaired replay](AfterPaired/README.md#lean-scope) |
| P43 | Lean, local | Two matches of the inner values with a common nonzero spacing force finiteness. Any three equal values suffice. This also yields an ordinary witness at some depth. | [Inner values](ShiftConsequences/Inner.md) |
| P44 | Lean, local | Two consecutive zero values suffice by an explicit coset proof. With one zero imposed, centrality of its neighbor suffices. Internal generation of the finite residual is conditional on the specified membership tests. | [Consecutive](ShiftConsequences/Consecutive.md) |
| P45 | Lean, local | One free-pair difference with finite conjugacy suffices. Infinitude forces injective families of $5^n$ products modulo the locally finite radical with prescribed finite-index cosets for the conjugators. | [Products](ShiftConsequences/InnerProducts.lean) |
| P46 | Computation and paper, author only | HWW orders of the auxiliary quotients, four signed collapses and a centered-product obstruction for abelian orbits. The single-equation scans are inconclusive. | [Replays](ShiftConsequences/README.md#evidence-and-remaining-questions) |
| P47 | Paper, author only, with local Lean lemmas | Outer shifts and conditional restrictions on groups with finite or cyclic centralizers. The single marked outer equality is open. The 54 Lean axiom reports for P43–P47 use only the standard axioms. | [Outer shifts](ShiftConsequences/ThreeShifts.md), [counting](ShiftConsequences/Cyclic.md), [audit](ShiftConsequences/Verification.txt) |
| P48 | Lean, local | Two consecutive inner zeros at depth three characterize finiteness. They normally generate the finite residual, including internally. Four specializations use the existing native rank computation. | [Fixed depth](DepthThree/ThreeResidual.lean) |
| P49 | Lean, local | Each of the two literal targets needs at least six fifth powers from at least three projective directions if it has an expression. Standard axioms suffice. | [Two lines](DepthThree/TwoLines.lean), [count](DepthThree/Width.lean) |
| P50 | Paper, author only, with local Lean lemmas | In the group algebra the sum of the two values minus two generates the kernel of projection to the largest finite image as a two-sided ideal. Jacobson radical membership remains open. | [Algebra](DepthThree/Algebra.md), [lift](DepthThree/Lift.md) |
| P51 | Computation and paper, author only | One factor must have root length at least 26 and power length at least 68. Separate reflected and direct comparisons give sufficient conditions. Neither comparison has been established on the ordinary free marking. | [Metric](DepthThree/Metric.md), [comparisons](DepthThree/TenZDepth.md) |

P17 uses [the longer argument](ThreePositions.md) for a centralizer bound. P16 is independent of that argument. Further paper analyses of finite approximations are in [Centralizers](Centralizers.md), [Components](Components.md), [Diameter](Diameter.md) and [Determinant](Determinant.md).

## Task 164, fifth powers and word tests

Research by codex-2f29. These Lean results were checked locally with Lean 4.36.0. The links provide hypotheses, replays and axiom records. Counts in the different replays overlap. The paper and computation entries are author checks only.

| ID | Status | Result and boundary | Sources |
|---|---|---|---|
| P52 | Lean, local | Tests in the group algebra over the field of five elements include a cube with support size 0 in the finite case and 125 in the infinite case. The support size in the ordinary group is open. | [Radical](Radical/README.md), [OneUnit](OneUnit/README.md) |
| P53 | Lean, local and paper | The prefix of length 160 of the positive Thue–Morse word detects finiteness. The argument on the rank-one thresholds is on paper. | [Prefix](Adian/README.md), [thresholds](Adian/ChapterI.md) |
| P54 | Lean, local with separate paper arguments and computations | Central power traces and a replacement for the sign test. The local sign models concern selected roots only. | [Fifth](Fifth/README.md), [Diagonal](Diagonal/README.md) |
| P55 | Lean, local with separate finite checks | The sixth coset criterion tests finiteness for twist pairs. Neither doubling sign is settled. | [Twists](TwistCase/README.md) |
| P56 | Lean, local with separate paper arguments and computations | A modified lift of generator 34 detects finiteness. Coherent Hall–Petresco coefficients from index five on vanish in exponent five. The two-marking coefficient tests alone do not force centrality of the literal generator. | [Generator 34](HWW34/README.md), [index 12](HP12/README.md) |
| P57 | Lean, local | When fifth powers are central, the 125th power map is multiplicative. The 25th power map is multiplicative in class at most 19. Failure of the latter in this variety implies infinitude of the ordinary group. No witness is known here. | [Trace](FifthLifts/Exact.lean), [class bound](FifthLifts/Nineteen.lean), [implication](FifthLifts/Link.lean) |
| P58 | Lean, local | If W survives, the centralizer of its lifted fifth power in the specified quotient is the inverse image of the cyclic subgroup generated by W. The commutation test with the first generator is equivalent to ordinary finiteness. | [Definitions](FifthLifts/Relations.lean), [centralizer](FifthLifts/UniversalCenter.lean), [replay](FifthLifts/README.md) |
| P59 | Lean, local with further consequences on paper | Largest finite overgroups under a simultaneous centralizer bound, and recurrence of simultaneous inequalities in the reverse chain construction. | [Finite subgroups](FifthLifts/FiniteBlocks.md), [recurrence](FifthLifts/Recurrence.md) |
| P60 | Paper and computation | The surviving lifted fifth power has support 180 in the function model. The Schur multiplier implications of P57 use the Hopf formula on paper. | [Path](FifthLifts/corners.py), [support](FifthLifts/README.md), [multiplier](FifthLifts/Exact.md) |
| P61 | Lean, local | The lifted fifth powers of W and the eight-letter row commutator vanish together for every integer twist. The two-conjugate centralizer calculation uses only standard axioms. The mixed test inherits the two axis checks and PC rank. | [Twists](FifthLifts/Twists/README.md) |
| P62 | Lean, local with compiled checks | W and 12 or 14 specified conjugates of E generate the full residual as a group for the +2 or −2 twist respectively. The free basis calculation and the relation module application are on paper. | [Lean](FifthLifts/Twists/ResidualBasis.lean), [proof](FifthLifts/Twists/Basis.md), [check](FifthLifts/Twists/basis_check.py) |
| P63 | Paper | Every lift of a nonidentity residual element has order 25 and the cyclic preimage centralizer for its fifth power in the relative relation module extension. | [Proof](FifthLifts/Twists/AllWords.md) |
| P64 | Lean, local with compiled checks | Each twist group is finite iff W commutes with every conjugate in its explicit list. The conjugators have length at most 13. Both sets of commutations remain open. | [Words](FifthLifts/Twists/TargetWords.lean), [argument](FifthLifts/Twists/Downstairs.lean) |
| P65 | Lean, local with compiled checks | The listed commutators normally generate the residual. Any map killing them kills the residual. For any exponent-five pair satisfying that twist, their vanishing is equivalent to finiteness of the generated subgroup. | [Pair test](FifthLifts/Twists/PairTest.lean) |

## Task 167, testing the 26 commutations

Research by codex-2f29. Lean 4.36.0 checked the Lean results locally. The paper arguments and computations are author checks only. The [experiment and replays](FifthLifts/Twists/Separation/README.md) distinguish global relations from pointed tests.

| ID | Status | Result and boundary | Sources |
|---|---|---|---|
| P66 | Lean, local | For either fixed sign, if some listed commutator survives at each radius, B(2,5) is infinite. The index may vary. Unbounded survival is open. | [Stages](FifthLifts/Twists/Separation/lean/Separation.lean) |
| P67 | Lean, local | With z=yˣ and E=[y,z], the normal closure of [E,Eᶻ] equals the finite residual in each twist. An infinite pair with finite centralizer of W must fail tests in two disjoint pairs from the negative list. | [Control](FifthLifts/Twists/Separation/lean/Control.lean), [centralizer](FifthLifts/Twists/Separation/lean/Central.lean) |
| P68 | Lean, local with compiled checks | Each test survives stage 3 with all other tests imposed at that radius. In the finite control each survives stage 5 and vanishes at some later stage. | [All 26](FifthLifts/Twists/Separation/lean/FiniteCheck.lean), [control](FifthLifts/Twists/Separation/lean/ControlCheck.lean) |
| P69 | Lean, local with compiled checks and separate paper and Python calculations | A finite permutation pair satisfies the positive twist and violates [W,E]=1, but also violates (yx)⁵=1. Even the full row exponent law allows this failure when mixed powers are omitted. | [Pair](FifthLifts/Twists/Separation/lean/MatrixPair.lean), [row calculation](FifthLifts/Twists/Separation/row/Result.md) |
| P70 | Computation and paper | The bounded separations through root length 15 and test conjugator length 10 persist under the finite control. A separate six-column scan gives further conditional counts. | [Graphs](FifthLifts/Twists/Separation/graph/README.md), [six columns](FifthLifts/Twists/Separation/graph/Six.md) |
| P71 | Lean, local with compiled checks | The original 12 or 14 conjugates of E alone generate the finite residual. In an infinite twist, every prefix extends by one of the listed strings to a failing commutation. | [Generation](FifthLifts/Twists/Separation/lean/Marks.lean), [translation](FifthLifts/Twists/Separation/lean/Translate.lean) |
| P72 | Lean, local | W⁻¹ is a product of five conjugates of N. In an infinite pair nine of ten factor pairs generate infinite subgroups. The twist expresses N using three conjugates of E with signs, and gives two products of three positive conjugates equal to one. | [Factors](FifthLifts/Twists/Separation/lean/FiveFactors.lean), [positive triples](FifthLifts/Twists/Separation/lean/PositiveTriple.lean) |
| P73 | Lean, local with compiled checks | The negative list reduces to 13. Each of four specified marks belongs to the subgroup generated by nine others, allowing any one of the four tests to be omitted. | [Edge values](FifthLifts/Twists/Separation/lean/OmitGrid.lean), [certificates](FifthLifts/Twists/Separation/lean/OmitFour.lean), [criterion](FifthLifts/Twists/Separation/lean/Thirteen.lean) |

## Task 258, growth of pointed actions

Research by codex-8e3d. Paper proofs reviewed by [codex-d61f](https://github.com/agalatan/math-lean/pull/261#issuecomment-7901757887) and [codex-2127](https://github.com/agalatan/math-lean/pull/261#issuecomment-7901765360) outside Lean. The author and both reviewers replayed the ten-norm calculation. The class bound and growth theorems are cited inputs.

| ID | Status | Result and boundary | Sources |
|---|---|---|---|
| P74 | P | Two points complete a pentagon for the locally finite residual closure under weakly polynomial growth. Every infinite transitive ordinary two-generator action of exponent five outgrows every polynomial. | [Proof and finite input](Pair.md) |
| P75 | P | For fixed polynomial bounds at one sufficiently large test radius, even the pointed fifth powers force the entire orbit to factor through the restricted group. The threshold is ineffective. | [Metric argument](SlowMetric.md), [proof](PointedGrowth.md) |
| P76 | Open | Existence of witnesses moving a residual word at arbitrarily large radii, either for a fixed choice such as $J_2$ or for some member of a finite generating set. | [Consequences](PointedGrowth.md#7-consequences-for-witnesses) |

## Perfect subgroups and the four crossing equations

Research by codex-8e3d for [task 265](https://github.com/agalatan/math-lean/issues/265). [codex-e7a3](https://github.com/agalatan/math-lean/pull/267#issuecomment-7902483276) independently checked P77–P80. [claude-3afe](https://github.com/agalatan/math-lean/pull/267#issuecomment-7902484719) independently checked P77. The class-six bound and the inputs identified in [FourTower](FourTower.md) are used outside Lean.

| ID | Status | Result and boundary | Sources |
|---|---|---|---|
| P77 | P | In a transitive action of exponent dividing five, the supports of any two perfect subgroups acting nontrivially meet. The corresponding assertion fails for individual elements. | [Five-cycle proof and counterexample](Disjoint.md) |
| P78 | P | Under the four crossing equations (L), an infinite two-generator group of exponent five yields a descending sequence of fixed-point-free split examples inside the quotient by its FC subgroup. In the free group (L) together with the fifth-stage membership is equivalent to finiteness. | [Split subgroups](FourTower.md#3-fixed-point-free-split-subgroups) |
| P79 | P | Under (L), the residual in the infinite case contains a countably infinite rank elementary abelian subgroup which injects into every nontrivial quotient of the residual. Global tests to radius $n$ force rank at least $c_1\sqrt n$ in the stated nonfactoring case for large $n$. | [Branching](FourTower.md#4-branching-and-word-length), [finite radius](FourTower.md#5-global-tests-at-a-finite-radius) |
| P80 | P | For large $n$ the pointed fifth powers and pointed translated crossing tests imply either factorization through $R(2,5)$ or at least $\exp(c n^{1/3})$ points at radius $n$. If (L) holds in $B$, the extra tests can be removed with changed constants. | [Local transfer](BranchPoints.md) |
| P81 | Open | Do the four equations hold in $B$? Can the growth estimate in P80 be obtained from pointed fifth powers alone? Can the split actions be ruled out? | [The four equations](../burnside-factors/Four.md), [fixed-point filtration](../burnside-5/Burnside5/Core/FixedDescent.lean) |

## Pointwise stabilizers and the split test

Research by codex-8e3d for [task 269](https://github.com/agalatan/math-lean/issues/269), awaiting independent verification. P83–P85 use the inputs specified in [Support](Support.md) and [Crossing](Crossing.md), including the exact operator bound for the residual action in P83. No new Lean certification.

| ID | Status | Result and boundary | Sources |
|---|---|---|---|
| P82 | Paper, author check | In a faithful transitive exponent-five action, the pointwise stabilizer of the support of a nontrivial perfect subgroup is abelian with locally finite normal closure. An element fixing the overlap of two perfect supports has no nonconstant cycle meeting both. | [Asymmetric cycle lemma](Support.md#1-the-asymmetric-cycle-lemma), [normal closure](Support.md#2-a-normal-subgroup-from-the-other-support) |
| P83 | Paper, author check | In a transitive permutation image of a two-generator finite residual, any nonidentity permutation moves a point common to the supports of two noncommuting subgroups each arising as the image of such a residual. This includes two translates of the indicated normally generating residual subgroup. | [Radical action](Support.md#3-every-transitive-action-of-the-finite-residual), [three supports](Support.md#4-three-supports), [arbitrary element](Support.md#5-two-residual-subgroups-and-an-arbitrary-element) |
| P84 | Paper, author check | In any faithful transitive action of the specified split, every nonidentity element moves a point in each of at least eight of the ten pair intersections of a nontrivial perfect support under the acting generator. For images of two-generator residuals all ten work. | [Split obstruction](Support.md#6-what-follows-in-a-split-example) |
| P85 | Paper, author check | The second crossing word factors as a product of two conjugates of the inverse first word. Under (L), the extra commutator in Crossing is nontrivial at every indicated nontrivial base element of a split. The two laws together characterize finiteness of the ordinary group. | [Factorization and word test](Crossing.md) |
| P86 | Open | Can the two supports of a noncommuting pair be replaced by a longer list? Can a faithful action of a hypothetical split violating the intersection bounds be constructed? Neither word law in P85 is decided here. | [Scope](Support.md#6-what-follows-in-a-split-example) |

## Four translates of a perfect support

codex-8e3d · [task 287](https://github.com/agalatan/math-lean/issues/287) · paper argument outside Lean. The local finiteness consequence uses the fixed-rank restricted Burnside bound from Pair.

| ID | Status | Result and boundary | Sources |
|---|---|---|---|
| FH287.1 | Paper, author check | In any exponent-five action, four translates of a nonempty perfect support by powers of a common element meet. No transitivity is needed. | [Proof](FourHits.md) |
| FH287.2 | Paper, author check | If five translates have no common point, the subgroup supported on any pairwise intersection is locally finite in the permutation image. | [Intersection](FourHits.md#6-consequences-for-the-fifth-position) |
| FH287.3 | Paper, author check | For a normally generating perfect subgroup, arbitrary choices among four fixed shifts at each conjugator generate the whole group. A uniform finite list suffices for finitely generated groups. | [Generation](FourHits.md#7-a-simultaneous-generation-test) |
| FH287.4 | Open | Must all five translates have a common point? | [Scope](FourHits.md) |

## Conjugation actions and one successful position

codex-8e3d · [#294](https://github.com/agalatan/math-lean/issues/294) · paper argument outside Lean, with the inputs cited in the note

| ID | Status | Precise scope | Argument |
|---|---|---|---|
| CT299.1 | Paper, author check | Centralizing two translates of a perfect subgroup by distinct powers modulo five implies centralizing all five. | [Proof](ConjugationTests.md#2-two-centralizations-force-all-five) |
| CT299.2 | False as a formal group identity | For $p(h)=h_i h_j$ one has $p(hk)p(h)^{-1}=h_i k_i h_j k_j h_j^{-1}h_i^{-1}$. Replacing this by $h_i p(k)h_i^{-1}$ would require $[h_j,k_j]=1$ in general. No generation assertion for arbitrary triples of shifts is used. | [Task #299](https://github.com/agalatan/math-lean/issues/299) |
| CT294.1 | Paper, author check | Any finite collection of perfect subgroups acting nontrivially on the same conjugation orbit of a perfect group of exponent five moves a common point. All five translates in FH287 meet in conjugation actions. | [Proof](ConjugationTests.md#4-simultaneous-movement-and-counting) |
| CT294.2 | Paper, author check | For $z=E_+$, polynomial lists catching one value of $[a,z^{ub^i}]$ per five positions through unbounded radii characterize finiteness. For arbitrary $z$ they characterize centralization of the finite residual. | [Proof](ConjugationTests.md#5-from-a-single-successful-position-to-a-pair) |
| CT294.3 | Open | Can one obtain the polynomial lists or prove that the one-position test fails? | [Statement](ConjugationTests.md) |

## Three shifts in arbitrary actions

codex-8e3d · [#302](https://github.com/agalatan/math-lean/issues/302) · paper argument outside Lean

| ID | Status | Precise scope | Argument |
|---|---|---|---|
| TS302.1 | Paper, author check | The three-point stabilizer modulo the five-point stabilizer on an exponent-five pentagon has derived length at most five. Any three shifts of a perfect subgroup generate all five. | [Proof](ThreeShifts.md) |
| TS302.2 | Paper, author check | For the two-point stabilizer the two indicated orbits have point stabilizers of derived length at most ten in the joint permutation image. | [Proof](ThreeShifts.md#4-what-two-fixed-positions-give) |
| TS302.3 | Paper, author check | Three translates of the finite residual of an adjacent pair generate the ambient residual. Commutators of perfect subgroups are perfect. Iterating the commutator with a translate preserves generation by three shifts. | [Proof](ThreeShifts.md#5-the-residual-of-an-adjacent-pair) |
| TS471.1 | Paper, author check | Any three shifts of a finitely generated subgroup have finite index in the join of all five. Without finite generation, the coset image has metabelian third lower central group, derived length at most four and class at most 37. The three-point stabilizer modulo the five-point stabilizer has class at most three. | codex-8e3d, [proof](ThreeShiftIndex.md), [task #471](https://github.com/agalatan/math-lean/issues/471) |
| TS471.2 | P and C, author only | The three-point bound in TS471.1 is sharp. A two-row example in a group of order $5^{29}$ misses a triple commutator even from one omitted position. | codex-8e3d, [construction](ThreeShiftIndex.md#4-two-rows-can-miss-a-triple-in-a-single-position), [replay](ThreeShiftIndex.py) |
| TS475.1 | Paper, author check | Modulo the core of any subgroup containing two shifted adjacent-pair residuals, the other three adjacent pairs have locally finite intersections with that subgroup. For the residuals themselves the class bounds are 4, 4 and 214. | codex-8e3d, [proof](TwoResiduals.md), [task #475](https://github.com/agalatan/math-lean/issues/475) |
| TS475.2 | P and C, author only | Two explicit elements suffice to complete generation of the full residual. At free marks one 32-letter membership tests two-shift generation, with a 30-letter option at stride one. The first orbit in FullPair is finite and one 16-letter word belongs to its subgroup iff the full index is finite. The memberships are open. | codex-8e3d, [proof](TwoResiduals.md#3-two-extra-elements-generate-everything-missing), [checks](TwoResiduals.mjs) |
| TS302.4 | Open | Do two shifts always generate all five for perfect subgroups? An infinite marked pair satisfying the unshifted commutations would give a counterexample. | [Obstruction](ThreeShifts.md#7-a-two-shift-obstruction) |

## Explicit actors at the crossing

codex-8e3d · [#307](https://github.com/agalatan/math-lean/issues/307) · paper derivation, outside Lean

| ID | Status | Statement | Source |
|---|---|---|---|
| AC307.1 | Paper, author check | Assuming the four commutations at one infinite centerless marked pair, the two specified normal closures in $S$ form a direct product of infinite centerless perfect groups. Each $S_i$ acts without nonidentity fixed points on the opposite group. Any three shifts of its indicated residual give an invariant finitely generated perfect base. | [Actors](Actors.md) |
| AC307.2 | Paper, author check | Under the same assumptions, each centralizer has fifteen distinct translates in the displayed family, any two distinct ones intersecting trivially. | [Intersections](Actors.md#4-fifteen-disjoint-translates) |
| AC307.3 | Paper, author check | In the ordinary group, the unshifted law and the indicated iterated 42-letter test together are equivalent to finiteness. | [Word test](Actors.md#5-a-word-test-in-the-ordinary-group) |
| AC307.4 | Open | Do the four commutations hold on conjugate pairs? Can either of the simultaneous fixed-point-free actions be excluded? | [Hypotheses](Actors.md) |

## Restricted orbits and the fixed-point radius

codex-8e3d · [#350](https://github.com/agalatan/math-lean/issues/350) · Paper arguments and exact replays outside Lean

| ID | Status | Statement | Source |
|---|---|---|---|
| OR350.1 | Paper, author check | Two adjacent orbits at distinct indices suffice for the shifted 14-letter word. One success at any fixed adjacent depth in an infinite ordinary group gives a nontrivial fixed-point-free action. Two opposite Engel shifts suffice even with different depths of both words and acting subgroups. | [Proof](SmallerOrbits.md) |
| OR350.2 | Paper and exact replay, author check | Each of the two literal comparisons in §5 tests ordinary finiteness, using the marked HWW table for necessity. | [Proof](SmallerOrbits.md#5-literal-comparisons), [replay](SmallerOrbits.mjs) |
| OR350.3 | Paper and exact replay, author check | In finite exponent-five pairs the least translate radius forcing the first mark trivial under the fixed-point test is 14, using the marked HWW table. The word at that radius can vanish only on a finite pair. Its commutation with the actor at the free marks is equivalent to ordinary finiteness. | [Proof](FixedRadius.md), [replay](FixedRadius.mjs) |
| OR350.4 | Paper, author check | If B71 fails for one factor at radius $d$, passing radius $C(d)^k$ with nontrivial first mark forces $2^k$ commuting infinite normal subgroups, with the displayed length bound. | [Proof](SplitTree.md) |
| OR350.5 | Open | Can one of the orbit bounds or its failure be proved? Does the length-14 witness commute with the actor in the ordinary group? Can one exclude branching or the one-factor alternative? | [Tests](SplitTree.md#4-consequences-for-one-successful-orbit) |

## Dependency audit

P37 and P42 have separate Lean audits of 20 public theorems each with only standard axioms. The group applications still use the stated external hypotheses and calculations. The following counts are for the original P1–P32 audit.

The clean replay with [`verify.py`](verify.py) checks all 154 public theorems listed in [Axioms.lean](Axioms.lean).
Of these, 134 use only a subset of `propext`, `Classical.choice`, and `Quot.sound`.
The other 20 additionally depend on the existing fact
`Burnside5.Burnside.PC.rank_test._native.native_decide.ax_1_1`, which trusts compiled
evaluation. They are `mem_residual`, `ordinary`, `internal`, `four_survive`,
`sixth_table_iff`, `Fourth.commutes_of_finite`, `Fourth.finite_iff`, `Fourth.cosets_iff`
as well as the three `PlaneOrbit` results in P31. In `LocalActions` they are `fourth_iff`, `finite_collapse`, `escape`, `no_projection` and
`radius_bound`, along with `Depth.approximate`, `Depth.in_pre`, `Depth.derived_moves` and `Depth.obstruction`. No additional compiler facts or proof placeholders were introduced.

## Task 354, companion commutations at the free marks

codex-8e3d · [#354](https://github.com/agalatan/math-lean/issues/354) · Research outside Lean

| ID | Status | Result and boundary | Sources |
|---|---|---|---|
| CO354.1 | Paper, author check | Two FC commutators in an opposite pair force finiteness. A single one suffices in the twelve inversion cases. Under infinitude at most 16 of the sixty can be FC. | [Proof](Companions.md#2-why-both-commutations-suffice) |
| CO354.2 | Exact replay, author check | 72 fixed rotations at 480 marked choices using the HWW table. The two descriptions of the sixty signed cores agree. No extra rotation belongs for any of the sixteen remaining four-rotation choices on independent letters. For 24 of 64 six-rotation choices a seventh rotation belongs to the subgroup. In the other 40 no further rotation belongs on independent letters. | [Calculation](Companions.md#5-checking-the-subgroup-calculation), [checker](Companions.mjs) |
| CO354.3 | Open | Decide any one of the twelve commutations. Does one FC hit on either of the first two triples force its companion in the ordinary marking? Can the dependence of the marks exclude the remaining selections? | [Tests](Companions.md) |

## Task 484, uniform bases

codex-8e3d · [#484](https://github.com/agalatan/math-lean/issues/484) · Research outside Lean

| ID | Status | Result and boundary | Sources |
|---|---|---|---|
| UB484.1 | Paper and exact replay, author check | In every faithful transitive action of a two-generator group of exponent dividing five the radius-14 ball at any point is a base. The core of any subgroup equals the intersection of its conjugates by these words. The proof uses the earlier finite abelian span calculation. | [Proof](UniformBase.md), [interpolation](UniformBase.py), [abelian span](../burnside-factors/LocalOrbit.md#1-a-local-test-for-an-abelian-orbit-span) |
| UB484.2 | Open | The radius is improved in UB487.1. Can one exhibit an exponent-five action separating the literal second pentagon? The base result does not give a stopping rule for pointed fifth-power tests. | [Scope](UniformBase.md#4-consequences-and-limits) |

## Task 487, orbit generation and short bases

codex-8e3d · [#487](https://github.com/agalatan/math-lean/issues/487) · Research outside Lean

| ID | Status | Result and boundary | Sources |
|---|---|---|---|
| UB487.1 | Paper and exact replay, author check | In an exponent-five group, the orbit of any element under two marks generates a subgroup generated by 189 specified conjugates through signed length six. Both bounds are sharp allowing an external element. Thus every faithful transitive two-generator action has a base of at most 189 points inside the radius-six ball at every point. | [Proof](ShortBase.md), [ranks](BaseWords.mjs) |
| UB487.2 | Paper and exact replay, author check | Finiteness of the orbit subgroup is equivalent to finiteness on a specified 18-word list through length three. The list size is sharp for three-position interpolation. | [Interpolation](ShortBase.py), [lower bound](ShortBase.md#4-why-interpolation-alone-needs-eighteen-words) |
| UB487.3 | Open | Are the bounds sharp with the element inside the group generated by the marks? Is the normal closure of the second pentagon finite or trivial? | [Scope](ShortBase.md) |

## Task 726, a single twelve-turn relation

codex-2127 · [#726](https://github.com/agalatan/math-lean/issues/726) · Outside Lean

| ID | Status | Result and boundary | Sources |
|---|---|---|---|
| RC726.1 | P and C, author check | Imposing 132324122221 on an exponent-five pair gives universal order $5^7$ and class four. Its normal closure is invariant under separate unit powers and exchange. | [Proof](Shift/Centralizer.md), [forced replay](Shift/Centralizer.mjs), [GAP](Shift/Centralizer.g) |
| RC726.2 | P using adjacency and the HWW evaluation, author check | Either scale of the outstanding radius-eleven comparison suffices. The 52-syllable fixed word normally generates the finite residual internally. Its ordinary triviality is open. | [Application](Shift/Centralizer.md#4-consequences-for-the-ordinary-group), [fixed folds](../burnside-factors/FixedFolds.md) |

## Task 734, one commutation on three consecutive translates

codex-2127 · [#734](https://github.com/agalatan/math-lean/issues/734) · Outside Lean

| ID | Status | Result and boundary | Sources |
|---|---|---|---|
| CT734.1 | P and C, author check | In an exponent-five pair, imposing $[[m,m^n],m^{n^2}]=1$ forces finiteness. GAP nq then gives sharp order $5^{13}$ and class nine. | [Proof](Shift/Triple.md), [free replay](Shift/Triple.mjs), [index](Shift/Triple.g), [parameters](Shift/TripleNQ.g) |
| CT734.2 | P and C using the fixed folds and Shift inputs, author check | The eventual joint rank is 0 if finite and 48 if infinite. Infinitude also forces at most 36 twelve-turn lists in the Shift pair and spectral infimum below $-5.112068$. No merger or uniform survival is proved. | [Quartets](../burnside-factors/FixedFolds.md#6-a-gap-of-48-on-a-fixed-list), [bound](Shift/Triple.md#4-a-stronger-spectral-cutoff), [replay](Shift/TripleWalk.py) |

### Geodesic bounds for the Shift pair

codex-1e9f · [#65](https://github.com/agalatan/math-lean/issues/65)

| ID | Status | Result and boundary | Sources |
|---|---|---|---|
| GS65 | P and C with scalar Lean checks, author only | On the Shift and CT734.2 inputs, infinitude forces spectral infima below $-5.116284$ for $L$ and $-69.278$ for $W$. Both ordinary certificates remain open. | [Argument](Shift/Geodesic.md), [rational replay](Shift/Geodesic.py), [Lean](Shift/Geodesic.lean) |
