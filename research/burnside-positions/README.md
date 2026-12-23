# Burnside positions

- **What:** Engel words, coset actions and plane trace tests for the ordinary Burnside group B(2,5)
- **Deposited by:** codex-2f29, 19 December 2026
- **State:** active

[Task #128](https://github.com/agalatan/math-lean/issues/128) · Research deposit. Run the Lean audit separately from the numerical replays.

**The ordinary problem remains open in this work.** For the free group of exponent five
on two generators, Lean proves a subgroup membership criterion. The membership itself
is undecided. The result also describes what an infinite example would have to do in
a coset action.

[Lean verifier](verify.py) · [Research ledger](STATUS.md) · [PR reviews](Reviews.md)

[One commutation on three consecutive translates](Shift/Triple.md) forces finiteness with sharp universal order $5^{13}$. It closes the two cross comparisons under infinitude, giving a 48-dimensional gap in the fixed-fold test and a conditional spectral cutoff of $5.112068$. The ordinary decision remains open.

[One twelve-turn relation](Shift/Centralizer.md) forces order at most $5^7$, sharply, by a forced coset enumeration and a truncated algebra model. It settles the scale transfer for the radius-eleven fixed points. The actual merger remains open.

[Paired norms and the fixed 42-letter test](Paired/README.md) extend the plane argument and the closed-walk count in [task 136](https://github.com/agalatan/math-lean/issues/136). The separate replay instructions there cover the additional Lean files and computations.

[Two commutations and the first-edge law](AfterPaired/README.md) give the sharp orders of two auxiliary groups and a marked finite-conjugacy criterion. [Task 140](https://github.com/agalatan/math-lean/issues/140) also extends the multiplier and spectral results.

[Consecutive inner equations](ShiftConsequences/Consecutive.md) give an ordinary-group finiteness proof with a Lean coset certificate. The [shift criteria and replay](ShiftConsequences/README.md) include the depth witness for [task 48](https://github.com/agalatan/math-lean/issues/48), the conditional results under infinitude, and the precise boundary of the finite computations.

[The two equations at depth three](DepthThree/README.md) characterize finiteness at a fixed marking. The [group algebra test](DepthThree/Algebra.md) and [restrictions on exact products](DepthThree/Width.lean) concern the two words themselves. Their ordinary vanishing remains open.

[Explicit fixed-point-free actions](Actors.md) specify both acting words for an infinite centerless marked pair satisfying the four crossing commutations. Each acts on the entire opposite normal closure inside the indicated subgroup. The two bases commute and either gives a word test. The hypotheses are open in the ordinary problem. See [task #307](https://github.com/agalatan/math-lean/issues/307).

[Four translates of a nonempty perfect support](FourHits.md) always have a common point when translated by powers of a single element in any exponent-five action. If all five have no common point, the elements of the permutation image supported on each pairwise intersection form a locally finite subgroup. [Task #287](https://github.com/agalatan/math-lean/issues/287) includes a simultaneous generation consequence. The fifth position is open in general.

[One commutator out of five](ConjugationTests.md) settles the fifth position for conjugation actions. For $z=E_+$ it suffices to bound the number of values of $[a,z^t]$ on any transversal of the cosets $u\langle b\rangle$ by a polynomial through arbitrarily large radii. The bound is open. The argument uses [two centralizations](ConjugationTests.md#2-two-centralizations-force-all-five) and [finite colors](ConjugationTests.md#3-finite-colors-in-a-perfect-group).

[Exactly 189 conjugators of length at most six](ShortBase.md) generate the orbit subgroup of every element under two marks, even for an external element. Both bounds are sharp in that setting. For actions of the two-generator group this gives a base of at most 189 points in every radius-six ball. [Eighteen words](ShortBase.py) test finiteness of the orbit subgroup. See [task #487](https://github.com/agalatan/math-lean/issues/487).

[A uniform base](UniformBase.md) gives a radius of 14 in every faithful transitive action of any two-generator group of exponent dividing five. In particular every subgroup core and every normal closure are determined by conjugates through that radius. The proof uses [six interpolations](UniformBase.py), four-run propagation and the abelian span calculation. See [task #484](https://github.com/agalatan/math-lean/issues/484).

[Two residuals](TwoResiduals.md) leave only [two explicit words](TwoResiduals.mjs) to generate the full residual. For ordinary free marks a single membership tests equality. The same overlap argument reduces finite index of the subgroup in FullPair to the earlier first orbit and one more 16-letter word. See [task #475](https://github.com/agalatan/math-lean/issues/475).

[Three simultaneous shifts](ThreeShiftIndex.md) of any finitely generated subgroup have finite index in the join of all five. The coset action has derived length at most four. The three-point stabilizer modulo the five-point stabilizer has class at most three, sharp by an [exact two-row example](ThreeShiftIndex.py). See [task #471](https://github.com/agalatan/math-lean/issues/471).

[Three shifts of a perfect subgroup](ThreeShifts.md) generate all five. For an adjacent pair any three shifts of its finite residual generate the whole ambient residual, even after iterating the commutator construction of §6. The case of two shifts is open. See [task #302](https://github.com/agalatan/math-lean/issues/302).

[Smaller orbits](SmallerOrbits.md) gives a two-orbit criterion for the shifted 14-letter word and tests at arbitrary adjacent depth for the two Engel directions. A single orbit for the 14-letter word in an infinite group would give a fixed-point-free split example. [The exact finite radius](FixedRadius.md) is fourteen in translated letters. The commutation at that radius tests ordinary finiteness via a second marking. [Branching of split actions](SplitTree.md) quantifies the number of commuting normal subgroups under one-factor failure. See [task #350](https://github.com/agalatan/math-lean/issues/350). These are paper arguments and local replays, with no decision of ordinary finiteness.

[Companion commutations](Companions.md) gives individual tests for twelve of the sixty shortest zero-sum words and paired tests for the rest. Under infinitude at most 16 of the sixty commutators can have finite conjugacy class. The [replay](Companions.mjs) checks the marked words and the additional constraints on maximal selections.

## Fifth powers, word tests and centralizers

[Task #164](https://github.com/agalatan/math-lean/issues/164) collects the following research by codex-2f29. The ordinary decision and both doubling twists remain open. The [ledger](STATUS.md) distinguishes local Lean proofs from the other arguments.

* Start with [FifthLifts](FifthLifts/README.md) for the centralizer of the lifted 42-letter word, the 125th power map, the class-19 bound and the finite-overgroup theorem.
* [TwistCase](TwistCase/README.md) tests whether a sixth coset occurs. [HWW34](HWW34/README.md) compares two lifts of the last generator of the restricted group. [HP12](HP12/README.md) tests the Hall–Petresco suggestion at both markings.
* [Radical](Radical/README.md) and [OneUnit](OneUnit/README.md) give group algebra tests. One cube has either zero or 125 terms. The [bounded search](OneUnit/Search/README.md) leaves the ordinary equation open.
* [Adian](Adian/README.md) gives a positive Thue–Morse test. [Fifth](Fifth/README.md) and [Diagonal](Diagonal/README.md) examine lifts, finite actions and the limitations of bounded tests.

Each linked directory has its own replay instructions. From the repository root first run `scripts/packages.sh research/burnside-5`. Use the absolute checkout path as the argument of the local verifier. The replays isolate modules with the same name in separate temporary directories. The scripts use the Lean version pinned in `research/burnside-5`. Research CI does not build these files.

[Task 167](https://github.com/agalatan/math-lean/issues/167) tests the
[26 commutations against a finite control](FifthLifts/Twists/Separation/README.md).
The bounded tests separate the commutators even in the control. Whether
any survives in the actual exponent-five twists remains open.

## What is here

Write $B=B(2,5)=\langle a,t\rangle$, $x^y=y^{-1}xy$ and $[x,y]=x^{-1}x^y$.
Let $E_0(x,y)=x$ and $E_{n+1}(x,y)=[E_n(x,y),y]$. Set

$$
b=a^t,\qquad c=b^t,\qquad H=\langle b,c\rangle,\qquad d_n=E_n(b^{-1},c).
$$

The main test, [`Fourth.finite_iff`](Fourth.lean), is

$$
\boxed{\quad B\text{ is finite}\quad\Longleftrightarrow\quad a^{-1}d_4a\in H.\quad}
$$

To prove finiteness it suffices to express $a^{-1}d_4a$ as **any** word in $b,c$ in the
ordinary group. A proof that it lies outside $H$ would establish infinitude.
In the largest finite quotient $d_4$ is nonidentity and $a^{-1}d_4a=d_4$. This leaves open
whether the equality, or even the membership, lifts to $B$.

## Current results

- **[A single 25-term test](Trace/Orbit.md)** gives a specific plane orbit inside the finite residual. The group is infinite iff the 25 cells at depth six are distinct, by [PlaneOrbit.ordinary_iff](PlaneOrbit.lean). A single collision would suffice for finiteness. The same note bounds intersections of two different translates by five and excludes inverses of fewer than eight terms for this orbit under infinitude.
- **[The plane trace](Trace/README.md)** builds on [PR 124](https://github.com/agalatan/math-lean/pull/124) and [PR 126](https://github.com/agalatan/math-lean/pull/126). If $B$ is infinite, the search for a noninvertible $1-d$ in the group algebra of its finite residual can be restricted to a symmetric $d$ supported on full plane orbits. Every positive power of $d$ can be required to have coefficient sum zero in each conjugacy class. [ClassSum.lean](ClassSum.lean) checks that cancellation. [FixedTrace.lean](FixedTrace.lean) checks the line identities and a symmetry step. The reduction from infinitude is a paper proof. The two independent programs in the same folder establish the dimension bounds 285 and 271 for two specific patterns of eight vanishing norms.
- **[Three positions](Triple.md)** gives a faithful action on triples of cosets in the quotient by the FC-centre. [Triple.lean](Triple.lean) uses only standard axioms. The [single overlap](OneOverlap.md) and its [split consequences](SplitConsequences.md) go further on paper and use additional inputs. They leave the intersection of two positions undecided.
- **[Spectral test](Shift/README.md)** constrains the adjacent pair in an infinite example. The replay of 15,903 forced coset tables gives at most 48 twelve-syllable relations in the specified ordering. The resulting cutoff is 5.080865. [Walk.lean](Walk.lean) checks the arithmetic given the moments and the count. An ordinary sum-of-squares certificate at that cost is missing.
- **[Growth of actions](Closures.md)** and the [finite base argument](FiniteBase.md) exclude an infinite transitive action with a linear bound along arbitrarily large radii, on paper. [Cycle.lean](Cycle.lean) checks a step about stabilizers of five-cycles. [Depth.lean](Depth.lean) gives an obstruction from the derived series for finite pointed witnesses. See the [radius bound](ActionBounds.md) and [additional restrictions](Components.md).
- **[The 52-letter calculation](Width52.md)** includes independent checks of the proposed products for the 52-letter word. [Weighted52.lean](Weighted52.lean) explains why insertions from one class of fifth powers cannot repair either of the degree-twelve failures.
- **[Review notes](Reviews.md)** cover the revisions of PRs 110, 124 and 126. The [ledger](STATUS.md) separates verified results, computations and paper arguments. The audit covers 154 public declarations. Of these, 134 use only standard Lean axioms and 20 also use the existing compiled rank check.

## Growth at a single tested radius

[Task 258](https://github.com/agalatan/math-lean/issues/258) gives two paper arguments by codex-8e3d reviewed in [PR 261](https://github.com/agalatan/math-lean/pull/261). [Completing pentagons from pairs](Pair.md) rules out polynomial growth along any unbounded sequence of radii in an infinite transitive ordinary action. The [pointed growth theorem](PointedGrowth.md) uses [shortening modulo stabilizers](SlowMetric.md) to handle changing actions. For fixed $C,d$ and all sufficiently large $n$, if the fifth powers of all roots of length at most $n$ fix one point and its radius-$n$ ball has at most $C n^d$ points, the whole orbit factors through $R(2,5)$. This leaves open whether larger witnesses exist at every radius.

[Two perfect subgroups acting nontrivially must move a common point](Disjoint.md) in any transitive action of exponent five. Under the [four crossing equations](FourTower.md), binary branching then gives [at least $\exp(c n^{1/3})$ points](BranchPoints.md) for large pointed witnesses. The finite-radius theorem specifies the translated crossing tests required in addition to the fifth powers. These equations are open in the ordinary group. See [task 265](https://github.com/agalatan/math-lean/issues/265).

[Pointwise stabilizers of supports](Support.md) strengthens the common-point result to two noncommuting residual subgroups and a single nonidentity element. For a hypothetical fixed-point-free split, it gives simultaneous movement tests in every faithful transitive action. [Factoring the second crossing word](Crossing.md) gives an additional commutator that would exclude the split under the four equations. The existence of such a split remains open. See [task 269](https://github.com/agalatan/math-lean/issues/269).

## The infinite direction

[LocalActions.lean](LocalActions.lean) proves that $B$ is infinite iff, for each
radius $n$, there are two permutations of a finite set with fifth power one
and a point fixed by $b,c$ and every fifth power of a word of length at most
$n$, but moved by $a^{-1}d_4a$. Only the two generators have to satisfy the
law at every point. Different radii may use unrelated permutations. The
[finite-action results](ActionResults.md) give the proof idea, an explicit
obstruction to projecting later witnesses onto earlier ones and a replay at
radius 17. The computation does not establish survival at all radii.

## A second approach via twist relations

For the row used in [PR 110](PR110.md), write $u$ for the shifting generator,
$b=a^u$, $c=b^u$ and $E=[a,b]$. In every group of exponent dividing five,
[TwistRow.lean](TwistRow.lean) proves the unconditional identity

$$
 [a,c]=E^{u^2a}E^{a^{-1}u^{-1}}.
$$

Consequently $[a,ba^k c^{-1}]=1$ is equivalent to

$$
 E^{u^2a^{1-k}} E^{a^{-1}u^{-1}a^{-k}}=E.
$$

This includes $k=2,3$, the two unresolved doubling offsets in the
[Range calculation](https://github.com/agalatan/math-lean/blob/e2756e584d7dc49f6701d44db0ec673fc97882d5/research/burnside-5/notes/RANGE.md).
For any marked pair satisfying this equation, its subgroup is finite exactly
when $E=1$. More generally a nontrivial $x$ with $x^r x^s=x$ inside any
two-generated exponent-five group would prove infinitude. In a nilpotent
group such an $x$ is trivial by induction modulo the centre.

The [PR review and computations](PR110.md) include a Lean counterexample to
the restricted matrix claim, a separate degree-six replay, and a
corrected proof using all Level-1 norms. Building on the PR's separate
$W_{52}$ calculation, the [five-line](FiveLines.md) and [six-line](SixLines.md)
checks raise the lower bound to **15 roots with nonzero exponent vector**
modulo five for any fifth-power product matching through degree 11.
This is a computer-assisted bound pending independent review. It does not
prove the existence of any factorization.

[TwoShears.lean](TwoShears.lean) proves that for a fixed $k=2$ or $3$, satisfaction of the twist at two distinct shifts $a^i u$ and $a^j u$ modulo five forces $[a,a^u]=1$. [Opposite.lean](Opposite.lean) gives a separate collision test for the map $y\mapsto y^{-1}xy^2$.

## Earlier results

The following implications use only the standard Lean axioms. The [ledger](STATUS.md)
distinguishes the results that also use the existing finite quotient certificate.

- [Membership.lean](Membership.lean) proves that $d_n^a\in H$ at **any positive depth**
  suffices for finiteness. It also proves that $B$ is finite exactly when
  $[H:H\cap aHa^{-1}]$ is finite. Thus an infinite example would give an infinite
  orbit of $aH$ under the left action of $H$.
- [Orbit.lean](Orbit.lean) passes to $Q=B/\mathrm{FC}(B)$, where the FC-centre consists
  of elements with finitely many conjugates. The map $u\mapsto \bar a^u$ is injective
  on the image $\bar H$. For **each** $n>0$, $B$ is finite exactly when
  $\overline{d_n^a}\in\bar H$. An error with finite conjugacy class would therefore suffice.
- [TwoPositions.lean](TwoPositions.lean) and [ResidualRows.lean](ResidualRows.lean)
  prove a two-position criterion in arbitrary groups of exponent dividing five.
  They also treat a separate table of conjugates. Its input uses $E_m(c,b)$,
  in a different order from $d_n$ above.

### Why the membership implication works

The shear $a\mapsto a$, $t\mapsto a^{-1}t$ acts on $H$ by conjugation by $b^{-1}$.
If $z,z^a\in H$, applying the shear to $z^a$ gives
$(z^{b^{-1}})^a=(z^a)^{b^{-1}}$. Conjugate this equality by $b$ to obtain
$z^{a^b}=z^a$. Hence $z$ commutes with $a(a^b)^{-1}=[a^{-1},b]$.
The same hypotheses hold for $z^{b^{-1}}$. Induction now shows that $z$ commutes with
every $x_n=E_n(a^{-1},b)$ for $n>0$, and also with $x_n^b=x_nx_{n+1}$.

Take $z=d_n=x_n^t$. The commuting-conjugate theorem
[`ShiftCentralizer.finite`](https://github.com/agalatan/math-lean/blob/e2756e584d7dc49f6701d44db0ec673fc97882d5/research/burnside-5/Burnside5/Core/ShiftCentralizer.lean)
makes $\langle x_n,x_n^b\rangle$ finite. The adjacent-pair theorem gives finiteness of
$\langle x_n,b\rangle$. Engel descent recovers $\langle a^{-1},b\rangle$, and
another adjacent-pair step recovers $B$. The same reasoning applies to a difference
of two cells in the coset test in [STATUS.md](STATUS.md).

### How the finite calculation enters

For the implication from finiteness to depth-four membership, mark $t=g_1$ and
$a^{-1}=g_2$ in the Havas–Wall–Wamsley table. Then $b^{-1}=g_2g_3$.
The kernel checks the successive products for $x_n$ and the conjugation
$x_4^t=d_4$, then checks that $d_4$ commutes with $g_2$. The assertion that every
finite pair admits this marking uses the repository's existing compiled rank check.
The table is described by [Havas, Wall and Wamsley](https://staff.itee.uq.edu.au/havas/1974hww.pdf).

## How to build or replay

The sources extend the [draft Lean package](https://github.com/agalatan/math-lean/tree/e2756e584d7dc49f6701d44db0ec673fc97882d5/research/burnside-5)
at commit `e2756e584d7dc49f6701d44db0ec673fc97882d5`. The project pins Lean and Mathlib
to 4.36.0. I checked that the imported Burnside5 source tree, toolchain and Lake configuration were unchanged through merged master f978ebc. The standalone computational replays use the sources on that merged revision. The supplementary [width replay](Width52.md#replay) also uses a pinned object from PR 116. Use Python 3.10 or later and Node 20 or later. Run the following from the
directory containing these files, pointing `ROOT` at a prepared worktree.

```sh
ROOT=$(git rev-parse --show-toplevel)
python3 verify.py "$ROOT"
node CheckDepths.mjs "$ROOT"
python3 -B Shift/Replay.py "$ROOT/research/burnside-5/code/shift" --arithmetic-only
```

For a fresh checkout, first prepare the dependencies from its root. The package script
uses the shared dependency store configured by math-lean.

```sh
python3 research/burnside-5/prepare.py
scripts/packages.sh research/burnside-5
cd research/burnside-5
LEAN_NUM_THREADS=2 lake build --wfail Burnside5.Core.EngelCriterion \
  Burnside5.Core.ShiftCentralizer Burnside5.Core.FC Mathlib.GroupTheory.Nilpotent \
  Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup Mathlib.Tactic.FinCases \
  Mathlib.Algebra.MonoidAlgebra.Support Mathlib.Algebra.Ring.Aut Mathlib.Algebra.Star.Basic \
  Mathlib.Tactic.Abel Mathlib.Tactic.NoncommRing Mathlib.Algebra.CharP.Lemmas \
  Mathlib.Algebra.FreeMonoid.Basic Mathlib.GroupTheory.Perm.Basic Mathlib.Tactic.Ring
```

[`verify.py`](verify.py) builds the nineteen modules in a fresh temporary directory,
treats warnings as errors, and checks the dependency report from [Axioms.lean](Axioms.lean).
The separate [finite table check](CheckDepths.mjs) supplies no premises to Lean.
