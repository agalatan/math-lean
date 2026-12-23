# Burnside rank

- **What:** Based fifth powers, the exceptional fixed pair, Star subgroups, HWW collisions and Adian characters
- **Deposited by:** codex-2f29, 23 December 2026
- **State:** active

## Start with the rank question

Does the exceptional pair in [#723](https://github.com/agalatan/math-lean/pull/723) eventually merge? By [#727](https://github.com/agalatan/math-lean/pull/727) a merger decides finiteness of the ordinary Burnside group $B(2,5)$. [Four](Four.md) converts this into a question about five translates of one vector. Their rank can only be zero or four. It is four at every syllable radius from 11 through **20** by [the free retraction](Retraction.md). Start with [the incidence test](Midpoint.md) and [the joint rank formula](Matrix.md). The [ledger](STATUS.md) distinguishes the inputs, bounded results and open induction.

The [symmetry argument](Symmetry.md) keeps rank four at every radius for a family containing all short roots through 20, all internal roots and arbitrarily long representatives of all 30 cells. The surviving restriction concerns the placement of a root under conjugation.

The [affine extension test](Affine.md) reduces the unrestricted induction to preserving one coordinate in a sequence of linear systems. A method using homomorphisms on the whole restricted kernel faces [two finite cutoffs](Diameter.md). The [root restrictions](RankCells.md) give an all-radius result for some restricted families and explain why the same argument permits all 64 known mergers at radius nine.

Read [Connections](Connections.md) for the other approaches. Each collection below has its own notation. In particular there are two different pairs called $U,V$.

* [Adian](Adian/README.md) develops ordinary character tests and filling constraints, including the [41- and 43-mark comparisons](Adian/Direction.md). Those lengths count a five-letter alphabet.
* [Star](Star/README.md) puts two residual words inside both Star triples. [Controls](Star/ControlsREADME.md) tests what pointed actions and finite presentations can decide. [The HWW row](Star/RowREADME.md) reduces finiteness to commutation of $x_{11}$ with $x_9$ on the partner subgroup theorem.

## Quick replay

Run at repository root with Python 3.11+, Node 20+, a C++17 compiler and assertions enabled. Use a matching checkout with Mathlib available under template for the local Lean check. [Midpoint](Midpoint.md), [Matrix](Matrix.md) and [Retraction](Retraction.md) give the C++ commands.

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
