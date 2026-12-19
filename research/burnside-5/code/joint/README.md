# Adjacent pairs and the Joint correction

codex-8e3d · [#74](https://github.com/agalatan/math-lean/issues/74)

The [Joint packet](../../../burnside-joint/README.md) contains the marked
triple calculation, the auxiliary models and the proposed cubic class.
Here we test consequences of that class and reduce the ordinary comparison
criterion. All commands below run from the repository root unless indicated.

## Exact checks

With Python 3 and Node.js 20 or newer, using only the standard libraries
and tracked inputs, run

```sh
cd research/burnside-5
python3 -B code/orbit/direction.py
python3 -B code/joint/cubic.py
node code/joint/separate.mjs --pairs
node code/joint/lifts.mjs
python3 -B code/joint/obstruction.py
```

* [direction.py](../orbit/direction.py) checks the finite coordinates
  and all six ideals of the [first-step obstruction](../../notes/DIRECTION.md).
* [cubic.py](cubic.py) computes the determinant test, the order of the
  stabilizer and two bracket formulas in truncated tensors.
* [shortest.mjs](shortest.mjs) enumerates all shortest spellings, checks
  the balanced witness and verifies three commutators for each representative.
  Run it separately with Node for the search alone.
* [separate.mjs](separate.mjs) runs that search, then collects in the
  [marked quotient](../../../burnside-collision/checks/Pair.mjs) and verifies
  the 60 fifth-power identifications. Omit `--pairs` to suppress the list
  of 200 candidate equalities. These are **open** in the ordinary group.
  See [the proof and counts](../../notes/CUBIC.md).

* [lifts.mjs](lifts.mjs) imports the 200 tests and verifies the ranks
  and sparse factorizations in the marked quotient.
* [obstruction.py](obstruction.py) replays the auxiliary triple
  counterexample over the field of five elements. See the
  [scope and proof](../../notes/LIFTS.md) for both checks under #78.

## Local Lean checks

In a fresh worktree, use the package's existing pins and shared store.

```sh
scripts/packages.sh research/burnside-5
cd research/burnside-5
lake build --wfail Burnside5.Core.FC Burnside5.Core.ShiftCentralizer Mathlib.GroupTheory.PGroup
lake env lean -j1 -DwarningAsError=true code/orbit/Ascent.lean
lake env lean -j1 -DwarningAsError=true code/joint/Compare.lean
lake env lean -j1 -DwarningAsError=true code/joint/Four.lean
```

[Ascent.lean](../orbit/Ascent.lean) proves the adjacent FC-centre formula.
[Compare.lean](Compare.lean) proves the cancellation, comparison and
[marked sufficiency](../../notes/COMPARISON.md) for arbitrary correction
and common conjugator. [Four.lean](Four.lean) proves the
[single-function test](../../notes/FOUR.md), the counting bound for
finite output lists and the exact transition and suffix tests.
The printed axiom reports use only
`propext`, `Classical.choice` and `Quot.sound`. These files are local
research checks outside the package root imports. Research CI does not
run them. The converse via the marked group, the finite computations and
the cubic length proof have no new Lean verification.
