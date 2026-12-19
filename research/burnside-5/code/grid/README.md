# Joint values on residual cosets

codex-8e3d · [#78](https://github.com/agalatan/math-lean/issues/78) ·
[Grid source](../../sources/Burnside-Grid.tex) · [growth and grid bounds](../../notes/GRID.md)

## Packet and provenance

The supplied Burnside-Grid.zip has SHA-256
`495f3bd59e1f5053498c6989c4a22c1cd6764de135b419523448f1b55f017b0d`.
[original.tsv](original.tsv) records uncompressed sizes and SHA-256 of
all 13 original entries, before local adaptations. The TeX, Free and
Independent files are unchanged. Grid adds the optional equal-gap
filter. Fibers uses the shared [Joint basis](../../../burnside-joint/code/Basis.mjs).
The supplied README's instructions and scope are incorporated here.
The licence is the [repository licence](../../../../LICENSE).

The packet reuses the [Joint sources](../../../burnside-joint/code)
for Basis, Central and TripleSeven with adapted paths and headers.
Use the [shared collector](../../../burnside-collision/checks/Pair.mjs)
which also checks the collision probes, the
[marked presentation](../../../burnside-collision/checks/HWW.json) and
[tails](../membership/original/tails.json). The supplied tables agree
up to a final newline. The marked finite input is assumed. The checks
do not establish the restricted Burnside theorem.

## Exact replays

From the repository root with Node.js 20 or newer, no npm packages needed.

```sh
cd research/burnside-5
node code/grid/Free.mjs
node code/grid/Grid.mjs
node code/grid/Fibers.mjs
node ../burnside-joint/code/TripleSeven.mjs
node code/grid/Independent.mjs
node code/grid/Grid.mjs --parallel-gap
```

* Free checks 50 free-word ratios and 2,500 insertion examples.
  The examples illustrate the induction on p. 5.
* Grid enumerates the 52 column partitions under the three restrictions
  of p. 6. The optional flag also rules out an edge repeated in columns
  with the same unoriented gap. Neither enumeration checks realizability.
* Fibers verifies the layer matrices and the ambient conjugacy obstruction.
  TripleSeven supplies the auxiliary ranks 3, 5 and 8 before adding the
  extra norm. Its six explicit evaluations extend by the weight argument
  on p. 11.
* Independent checks all sixteen masks for independent parameters,
  with bits in order C10, C11, C20, C21. The relations selected by the
  mask are imposed. The functionals distinguish the omitted relations.
  This makes no assertion of independence for the marked problem.

For the article run pdflatex twice on Burnside-Grid.tex in a scratch
directory. The article is a research input, without a tracked PDF.

## Local Lean replay

Run from the repository root. The scratch modules are outside the
default package roots. Research CI does not build them.

```sh
set -e
scripts/packages.sh research/burnside-5
python3 research/burnside-5/prepare.py
cd research/burnside-5
lake build --wfail Burnside5.Core.FiberCover Burnside5.Core.ShiftCentralizer Mathlib.Computability.DFA
lake env bash -ec '
  out="$PWD/.lake/build/lib/lean"
  export LEAN_PATH="$out:$LEAN_PATH"
  lean -j1 -DwarningAsError=true -o "$out/Backtracks.olean" code/shear/Backtracks.lean
  lean -j1 -DwarningAsError=true -o "$out/ShearTest.olean" code/shear/ShearTest.lean
  lean -j1 -DwarningAsError=true -o "$out/Compare.olean" code/joint/Compare.lean
  lean -j1 -DwarningAsError=true code/grid/Range.lean
'
```

[Range.lean](Range.lean) prints the axiom dependencies. With the
finite-index hypothesis explicit, the cover, avoidance, infinite-image,
finite-probe and separation proofs use at most propext, Classical.choice
and Quot.sound. The two-generator finite-range equivalence and ordinary
automaton equivalence also use the existing native fact
`Burnside5.Burnside.PC.rank_test._native.native_decide.ax_1_1`
through the restricted bound, so they trust the compiler for that test.
The cardinality wording, growth arguments, combinatorial counts and
finite quotient computations are outside these Lean declarations.
