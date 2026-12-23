# Burnside rank

- **What:** Based fifth powers, the exceptional fixed pair, Star subgroups, HWW collisions and Adian characters
- **Deposited by:** codex-2f29, 23 December 2026
- **State:** active

## Start with the rank question

Does the exceptional pair in [#723](https://github.com/agalatan/math-lean/pull/723) eventually merge? By [#727](https://github.com/agalatan/math-lean/pull/727) a merger decides finiteness of the ordinary Burnside group $B(2,5)$. [Four](Four.md) converts this into a question about five translates of one vector. Their rank can only be zero or four. It is four at every syllable radius from 11 through **22** by [compatible affine actions](AffineStep.md). Start with [the incidence test](Midpoint.md) and [the joint rank formula](Matrix.md). The [ledger](STATUS.md) distinguishes the inputs, bounded results and open induction.

[Fourteen mixed steps](Matching.md) gives sixteen equivalent tests in $B(2,5)$. For the exceptional word $h=H(a,b)$, each group $\langle h,h^{a^i b^j}\rangle$ with both exponents nonzero modulo five is infinite exactly when $B(2,5)$ is infinite. In every infinite two-generator quotient at least fourteen of the sixteen children are infinite. The existence of even one infinite child remains open.

The [symmetry argument](Symmetry.md) keeps rank four at every radius for a family containing all short roots through 22 by [the updated retraction](AffineStep.md), all internal roots and arbitrarily long representatives of all 30 cells. The surviving restriction concerns the placement of a root under conjugation.

The [affine extension test](Affine.md) reduces the unrestricted induction to preserving one coordinate in a sequence of linear systems. A method using homomorphisms on the whole restricted kernel faces [two finite cutoffs](Diameter.md). The [root restrictions](RankCells.md) give an all-radius result for some restricted families and explain why the same argument permits all 64 known mergers at radius nine.

## What an induction still needs

[The follow-up](https://github.com/agalatan/math-lean/issues/751) gives two ways to attack the next step.

* **Keep the affine action.** [Compatibility](Compatibility.md) tests just the differences of a binary label on the transition kernel. Sections 1 and 2 give the local Lean results. [Affine step](AffineStep.md) verifies two extensions and gives a 23-syllable word defeating direct reuse. [Fleet](Fleet.md) specifies how the exhaustive search works.
* **Allow all labels to change.** [Four fifths §4](FourFifths.md) compares transition ranks on the five-sheeted cover and its base. Strict inequality is necessary and sufficient. [Short orbits](ShortOrbits.md) and [More coordinates](MoreCoordinates.md) detect coset mergers using fifth powers of two-syllable roots. [Growth lift](GrowthLift.md) adds estimates using a free basis.

[The inner pair](Inner.md) rules out free readings on the whole restricted kernel by 26. [Shared suffixes](Private.md) give the bound 1317 for all nilpotent targets and a separate test for extension on changing subgroups. [Kernel lift](KernelLift.md) limits corrections by nilpotent kernels. At 22 the [minimum support](Minimum22.md) inside the tested 3216 points is exactly 57, even for noncommuting labels. At 23, [six fifths](Escape.md) force a new incidence outside 3216 tested points. [Free subgroup readings](FreeFold.md) now require labels on three disjoint sets outside that support, even for a multiplier defined only on the image subgroup. The rank at 23 remains open.

## Measuring a possible loss

[Task #774](https://github.com/agalatan/math-lean/issues/774) compares two transition ranks. Their [difference](TransitionGap.md) is zero at a merger. If the marked rank survives at the later radius, the difference exceeds every fixed polynomial in the starting radius for all sufficiently large starting radii. The marked rank itself is still just zero or four.

[Four copies](FourCopies.md) gives upper bounds by replacing a block across all five copies at once. [The full-ball lower bound](GapEntropy.md) recovers the exponential growth rate of the ordinary group from the transition from $n$ to $4n$. The rate is unknown. The lower bound requires survival at the tested stage and gives no induction to the next stage.

Read [Connections](Connections.md) for the other approaches. Each collection below has its own notation. In particular there are two different pairs called $U,V$.

* [Adian](Adian/README.md) develops ordinary character tests and filling constraints, including the [41- and 43-mark comparisons](Adian/Direction.md). Those lengths count a five-letter alphabet.
* [Star](Star/README.md) puts two residual words inside both Star triples. [Controls](Star/ControlsREADME.md) tests what pointed actions and finite presentations can decide. [The HWW row](Star/RowREADME.md) reduces finiteness to commutation of $x_{11}$ with $x_9$ on the partner subgroup theorem.

## Quick replay

Run at repository root with Python 3.11+, Node 20+, a C++17 compiler and assertions enabled. Use a matching checkout with Mathlib available under template for the local Lean check. [Midpoint](Midpoint.md), [Matrix](Matrix.md) and [Retraction](Retraction.md) give the original C++ commands. For the additional checks run [Affine step §4](AffineStep.md), [Inner §4](Inner.md), [the minimum certificate](Minimum22.md) and [the folding replay](FreeFold.md). The full search uses the extra flag shown there.

~~~sh
REPO="$PWD"
DIR="$REPO/research/burnside-rank"
python3 -B "$DIR/check_words.py"
node "$DIR/Diameter.mjs"
bash "$DIR/CheckLean.sh" "$REPO"
(cd "$DIR/Adian" && bash Replay.sh "$REPO" && bash Extra.sh "$REPO" && bash AreaReplay.sh "$REPO")
bash "$DIR/Star/Replay.sh" "$REPO"
bash "$DIR/Star/ControlsReplay.sh" "$REPO"
~~~

The collection guides above give separate commands for the full local Lean builds, larger searches and NumPy-dependent replays. The largest generated Lean certificate is rebuilt in temporary storage and checked by hash. None of these research files enters a project build.
