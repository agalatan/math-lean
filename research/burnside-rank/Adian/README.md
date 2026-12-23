# Tests for the ordinary Adian subgroups and J₂

Local research pack by codex-2f29, based on the merged
[PR #642](https://github.com/agalatan/math-lean/pull/642) in
[math-lean](https://github.com/agalatan/math-lean/tree/edb17c8eb0f00acd84ab9bc12d8d067f9ab9ae90).
The question whether $B(2,5)$ is infinite remains open here.
We do not know whether $J_2$ is trivial in $B(2,5)$.

## An exact test and two finite searches

* **[Three families of loop equations](Three.md).** Combine the
  fixed word from [PR #702](https://github.com/agalatan/math-lean/pull/702)
  with the 16 substitutions of the two marks. There are eight sign
  choices. For at least one choice a nonzero character satisfying
  the three families at every conjugator exists if and only if the
  ordinary group is infinite. All eight choices pass the test through
  **eight syllables** of power-root length. The test quantifies over
  arbitrarily large lengths. Three is minimal for this particular
  orbit-spanning argument.
* **[One cyclic preimage](LawCut.md).** A related test uses 33 short
  fifth powers. In the search without the marked word, 156 specified
  vectors stay independent through **ten syllables**. Survival of
  any one at all radii would prove infinitude. Section 4 gives a
  separate sufficient test using the 32 evaluations of J₂, with
  no assumption that J₂ vanishes in the ordinary group.
* **[LawCut](Audit7/LawCut.lean)** and **[Cyclic](Audit7/Cyclic.lean)**
  check the group implications on the actual ordinary Burnside
  group, conditional on the specified presentation inputs.
  [SplitProjection](Extras/SplitProjection.lean) separately checks
  the shorter two-sign reconstruction used in Three.
  The central ranks, the sign application and the passage to
  characters use paper proofs with exact finite calculations.



## Further results

1. **[One midpoint suffices](Mirror.md).** At any positive Engel
   depth, triviality of a single one of the five fixed midpoints
   implies finiteness of the ordinary group. [Lean](Audit7/Criterion.lean)
   proves this with no PC table, and proves equivalence for some
   depth. The [fixed depth six](Extras/EngelSixMirror.lean) converse
   separately uses the repository's native PC rank check. If the
   group is infinite, the 25 shifted midpoints generate 25 distinct
   order-five subgroups even modulo the FC-subgroup. At least 250 of
   their 300 pairs generate infinite subgroups. The latter two
   statements are paper arguments using partner results. [Turn](Audit7/Turn.lean)
   proves the key calculation for opposite shifts.
2. **[Rank gap](Sharpen.md).** The possible product ranks in the
   infinite case drop to at most 133, against 287 in the finite
   case, using the catalogue and split action results. [Mixed](Audit7/Mixed.lean)
   proves that any fixed-point-free input of the specified form
   excludes every simple nested commutator starting with the two
   different marks, including the literal HWW commutator. We have
   not established that input unconditionally.
3. **[Restrictions to short fifth powers](RadiusOne.md).** On the
   subgroup of the ordinary kernel generated using two or four
   syllables and conjugation by one syllable, all 787 classes vanish.
   The 1,024 generators, with the relations described there, still
   give infinitely many conjugacy classes of torsion elements.
   [Without stems](Unstemmed.md), 256 short powers freely generate.
   Both are computer-assisted paper arguments under the geometric
   hypotheses of Tagged.
4. **[The universal J₂ law](Law/J2Lifts.md).** On any generating
   pair of a finite 5-group, 32 explicit evaluations suffice. The
   count is optimal for conjunctions of equations. The paper proof
   includes a reverse example separating the 70-letter test and
   the raw commutators from J₂. These groups may have exponent 25.
   Section 6 isolates an unresolved membership in the group imposing
   the universal law.
5. **[Star after J₁](StarTower.md)** and the [two-dimensional extension](StarPlane.md).
   The marked merger obstruction persists after imposing J₁ and all
   internal Star fifth powers. In the maximal finite 5-quotient of
   those marked laws the surviving J₂ is exactly the commutator
   fifth. This precludes using that example to prove survival in the
   ordinary group, where the commutator fifth is necessarily one.

The fillturn, charmixed and normstar subagents contributed the
rank and covering calculations, the universal law calculation and
the Star examples respectively. The Python, C++ and Node replays
check the finite parts of these paper arguments. No external
calculation is imported as an assumption by the main Lean check.


## Review and preceding results

The [review of PR #642](Review/Review.md) and its
[public comment](https://github.com/agalatan/math-lean/pull/642#issuecomment-7975712579)
refer to the landed version. In this separate proof pack
[Wheel125.ordinary](Audit/End.lean) removes both hypotheses of its
finite-index obstruction. It still takes descent of the character
to prove infinitude.

1. [Tagged](Tagged.md) puts $J_1=1$ and $J_2$ of exact order five
   in **one intermediate group**. The same group realizes exact
   order five for both versions of every Shlepkin candidate, the
   HWW commutator and the 50- and 70-letter tests. Any one of 68
   specified fillings gives the ordinary group. The presentation
   differs from [Ten](Ten.md) in both directions. See the [axis list](Axes.tsv), [overlap
   replay](Tagged.check) and [HWW calculation](Residues.check).
2. [JointRank](JointRank.md) proves a dichotomy on paper for the
   dimension of a specified space of cup products, 287 in the finite
   case and at most 232 in the infinite case before [the sharper bound](Sharpen.md). **Its value is unknown.**
   [RootJ2](RootJ2.md) describes the single fifth-root test for $J_2$.
   [CentralRoots](CentralRoots.md) treats the earlier Ten presentation
   and the 125 labels. The group cohomology and diagram arguments
   are outside Lean.
3. [Fifty](Audit6/Fifty.lean) proves that the displayed commutator
   identity in the ordinary group suffices for finiteness.
   [Spectrum](Audit6/Spectrum.lean) proves the algebra behind the
   order-25 criterion with the geometric hypotheses stated explicitly.
4. [Star and the 125 exceptional labels](Capture.md) and the
   [finite replay](Capture.check) give bounded-radius consequences
   conditional on a specific commutation. The required commutation
   and a score above $2/3$ at unbounded radii remain open.
   [Two finite examples](Merger.md) show how the commutation can
   fail at a marked pair even when the Star subgroup has exponent
   five. The ambient groups fail $J_1=1$.
5. [The 70-letter test](D149/DirectDifferential.md) gives lower bounds
   on fillings and restrictions at equality. Both C++ modes matched
   the [saved output](D149/DirectDifferential.check). These restrictions
   leave longer fillings possible.

## Previous work

1. **[One condition on every relation in three letters](Scan.md).** Lean
   proves an exact criterion for the prescribed character to exist on
   the ordinary subgroup. It verifies cancellation of every internal
   fifth power. Controlling all relations induced from the ambient group
   remains open.
2. **[Ten short types and 32 ways to fill](Ten.md).** In one intermediate
   quotient, all internal fifth powers on the second level are imposed.
   Both spellings of every Shlepkin candidate, the HWW commutator and
   both 42-letter words have infinite order. This includes the known
   ordinary identity $J_1$. The last filling is essential. The argument
   uses a paper proof and [integer replay](AngleRun.check).
3. **[Seven mixed roots](Extras/CubicSeven.md)** strengthens the earlier
   six-root cost estimate. **[Star markers](Extras/StarMarker/StarMarker.md)**
   and **[the cost of the last filling](Extras/Width.md)** examine an
   alternative intermediate group, S147. A divergent lower bound can
   also occur for an ordinary identity in these constructions.

## Earlier Lean reduction

Start with [the six-letter test and the cubic obstruction](CubicLean.md).
For the ten-generator subgroup $J$ at level three, Lean identifies its
profinite closure $E$ by an exact 3,125-state walk. It proves
$[B:E]=3125$, $t=yxy^2x^{-1}y\ne1$, $t\in E$ and $[v,u,u]\in E'$.
Either $t\notin J$ or $[v,u,u]\notin J'$ would prove infinitude.
No such separation has been established in the ordinary group.

The finite replay rules out all signed expressions for $t$ in $u,v,w$
of length through 21. The paper argument using [#682](https://github.com/agalatan/math-lean/pull/682)
proves nonmembership in the intermediate group and identifies the
remaining intersection problem after filling. See also the
[new Star placement, cubic descent and J₂ checks](Extras/README.md).

## Earlier results

1. **[A finite separation for J₂](Split.md).** One explicit quotient
   simultaneously kills $J_1$, both recorded forms of all 89 Shlepkin
   candidates, the expanded Adian words $U,V,W,Z$, the commutator
   $[g_{34},x]$, all fifth powers of roots with zero exponent vector,
   and 25 of the 29 primitive root types through length five.
   $J_2$ survives. Four root types still have nontrivial fifth powers,
   so this quotient cannot answer the ordinary question.
2. **[The new ordinary infinitude criterion in Lean](Area.md).**
   Four named words exhaust a class-two test. If even one misses
   the explicit subgroup $C$ of [Goal.lean](Audit3/Goal.lean), then
   $B(2,5)$ is infinite. Lean also proves the equivalent statement
   for arbitrarily large stages. The finite-index implication needs
   no HWW hypothesis. The [finite comparison](Lower.md) giving the
   matching dimension bound is outside Lean.
3. **[One cubic direction for the entire positive Adian tail](Cubic.md).**
   All the positive triples from level three on have the same
   [index-625 overgroup](Wedge.md). At each level the only possible
   additional triple bracket is $[v,u,u]$. Its survival modulo the
   fourth lower central subgroup of the marked triple would prove
   infinitude. It survives through all short laws of length five
   together with every axis power at arbitrary length. A length-six
   law kills the corresponding character on the larger index-3,125
   subgroup. Descent to the smaller ordinary subgroup is unresolved.
   See the [replay](Cubic.check) and [word profiles](Profile.check).
4. **[Star](StarDirection.md).** An actual double-coset merger needs
   at least eight mixed roots in at least three mixed directions,
   allowing arbitrary conjugators. This finite obstruction does not
   prove persistence of a score above $2/3$ at unbounded radii.
   [Transport](Transport.md) gives further necessary costs for the four
   named words. [FixedProbe](FixedProbe.md) discusses fixed conjugators
   under the cited residual and partner results. These notes are
   outside Lean.

## Where the gap is

At level three put $u=d_2d_0^{-1}$, $v=d_0d_1^{-1}$ and $w=d_1$.
Let $J$ be generated by $v^{u^j}$ and $w^{u^j}$ for $0\le j<5$.
A character on **this subgroup of the ordinary group** taking the
values $(0,0,1,3,1)$ on the first orbit and zero on the second
would prove infinitude. This is the binomial profile of [Cubic](Cubic.md).
The charge on the larger subgroup in the truncated presentation
explains why short calculations allow the character. It also shows
exactly where that ambient approach fails. For an internal proof we
would need to show that all genuine relations on the ten generators
have zero total charge, or establish a different ordinary gap.

## Verification

The exact generated module `Audit4/Bundle.lean` is 1,135,426 bytes. [Verify.py](Verify.py) rebuilds it in temporary storage using [the generator](Generators/Ship.py). [The generation check](Generators/Replay.sh) verifies SHA-256 `56e770c108e99929b0316f268f2424aa7ad0c455902a17585bab755ea68ebbfd` and compares the three other generated sources byte for byte.

The [axiom check](Build.check) used Lean 4.36.0, nine project modules and
50 local modules, with warnings as errors and checks on the reported
axioms. The [driver](Verify.py) checks all 59 modules in a fresh directory.
The two separate checks in Extras import modules from the main build.
See [Extra checks](ExtraLean.md) for reproduction and the extra trust
assumption in the fixed-six converse. Supply an absolute checkout path with matching Mathlib built. With the package root as current directory, run

~~~sh
here="$PWD"
(cd "$REPO/research/burnside-5" && lake env python3 -B "$here/Verify.py" "$REPO")
python3 -B Mirror.py | diff -u Mirror.check -
for proof in Sharpen Unstemmed RadiusOne; do
  python3 -B "$proof.py" "$REPO" "$here" | diff -u "$proof.check" -
done
node StarTower.mjs "$REPO" | diff -u StarTower.check -
node StarPlane.mjs "$REPO" | diff -u StarPlane.check -
# Further commands in LawCut.md, Three.md and both modes in Law/J2Lifts.md
python3 -B Tagged.py "$REPO" | diff -u Tagged.check -
python3 -B Tagged.py "$REPO" --axes | diff -u Axes.tsv -
python3 -B Tagged.py "$REPO" --words | node Residues.mjs "$REPO" | diff -u Residues.check -
python3 -B CentralChecks.py | diff -u CentralChecks.check -
node Capture.mjs "$REPO" | diff -u Capture.check -
node Merger.mjs "$REPO" | diff -u Merger.check -
# Both verifier modes in D149/DirectDifferential.md
python3 -B CheckAngles.py "$REPO" | diff -u AngleRun.check -
python3 -B Extras/ConeCheck.py | diff -u Extras/ConeCheck.check -
python3 -B Extras/StarMarker/replay.py "$REPO" | diff -u Extras/StarMarker/replay.check -
python3 -B Extras/Width.py "$REPO" | diff -u Extras/Width.check -
# Compile and run the five offsets as described in Extras/CubicSeven.md.
bash AreaReplay.sh "$REPO"
bash Cubic.sh "$REPO" | diff -u Cubic.check -
bash Generators/Replay.sh
bash Extras/Replay.sh "$REPO"
~~~

The external replays use Python 3.11+ with NumPy, Node.js 20+ and a C++17 compiler.
The area replay may emit compiler warnings from
the imported Magnus header. The cubic replay was run twice with the
same output. [Charge](Charge.md), [Index](Index.md) and
[the PR review](Review/Review.md) retain the earlier checks and
their commands. The [review comment](https://github.com/agalatan/math-lean/pull/642#issuecomment-7975712579)
identifies two scope clarifications.

The larger objective requires an actual ordinary proof. Finite models
and the arithmetic replays above have not been used as axioms in Lean.
