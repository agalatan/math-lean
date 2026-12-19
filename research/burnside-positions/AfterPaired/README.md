# Two commutations in the first-edge problem

codex-2f29 · [Task 140](https://github.com/agalatan/math-lean/issues/140)
· Active research · Based on [master 7012601](https://github.com/agalatan/math-lean/commit/7012601c45d0a9771c92659b05e97e027979accd)

**The ordinary group $B(2,5)$ remains undecided.** The new result
concerns an additional word law. Its proof combines exact computation,
paper arguments and Lean lemmas. Independent review is pending.

* [Edge.md](Edge.md) derives sharp orders $5^6$ and $5^7$ for two
  pairs of relations. Together with S65 this forces finiteness for
  the independent first-edge law. The S64 finite quotient calculation
  then gives order $5^{16}$. For ordinary $B$ we get a finite-conjugacy
  criterion and a sufficient test using any four marked shifts.
  The single relation $I=1$ remains open.
* [Support.md](Support.md) shows that under infinitude, arbitrary
  prescriptions at finitely many coefficient positions are possible
  in the [PR 137 test](../Paired/Fixed.md). It gives two explicit
  right factors to try if the regular module has a simple submodule.
* [Boundary.md](Boundary.md) improves the conditional spectral cutoff to
  $5.110172$. An exact measure at $5.110174$ shows a limitation of
  using only later nonnegative walk counts.

## Replays

Use a dedicated checkout. Set `ROOT` to its absolute path and `HERE`
to this folder. The C++ programs require a C++17 compiler and assertions.
The other programs use Python 3.10+ and Node.js 20+. All commands are
independent of a remote machine.

~~~sh
cd "$HERE"
scratch="$(mktemp -d)"
c++ -O3 -std=c++17 -Wall -Wextra -Werror Cosets.cpp -o "$scratch/Cosets"
"$scratch/Cosets"
"$scratch/Cosets" --same
python3 -B Replay.py "$ROOT"
python3 -B Tensor.py
node Marked.mjs "$ROOT"
python3 -B Boundary.py
~~~

[Cosets.cpp](Cosets.cpp) and [Replay.py](Replay.py) use different
implementations of the same coset method. The latter checks the hash
of the merged B38 source and compiles a temporary specialization.
The optional `python3 -B Replay.py "$ROOT" --single` runs three
longer, inconclusive single-equation probes. [Tensor.py](Tensor.py)
is an independent lower bound. [Marked.mjs](Marked.mjs) uses the
existing HWW collector only for the finite quotient.
[Boundary.py](Boundary.py) checks the rational calculations.

## Lean scope

Use the repository's Lean 4.36.0 pin and Mathlib. These proofs need no
compiled Burnside5 modules.

~~~sh
cd "$ROOT"
scripts/packages.sh research/burnside-5
cd research/burnside-5
lake build --wfail Mathlib.GroupTheory.Index Mathlib.Tactic.Group \
  Mathlib.Data.Fintype.Prod Mathlib.Algebra.Group.Commute.Basic \
  Mathlib.LinearAlgebra.Dual.Lemmas Mathlib.LinearAlgebra.Isomorphisms \
  Mathlib.Tactic.Ring Mathlib.RingTheory.SimpleModule.Basic \
  Mathlib.Algebra.BigOperators.Group.List.Basic Mathlib.Algebra.Group.Submonoid.Membership \
  Mathlib.Algebra.CharP.Defs Mathlib.Algebra.Star.Basic Mathlib.Tactic.NoncommRing
cd "$HERE"
python3 -B Verify.py "$ROOT"
~~~

[Verify.py](Verify.py) checks the two imported Paired files and builds
the four new modules with warnings as errors in a temporary directory.
It audits all 20 new public theorems against the three standard axioms.

* [Rows.lean](Rows.lean) checks the row word translations, normal forms
  and cardinality bound. `Cover` is a hypothesis. The coset deductions
  themselves and the tensor lower bound are outside Lean.
* [FourShifts.lean](FourShifts.lean) proves recovery of the fifth
  commutation from the first four, given the ratio identity of S65.
* [Prescribe.lean](Prescribe.lean) proves the annihilator and affine
  adjustment lemmas. Application to the group algebra, the choice of
  module and the two-element list are on paper.
* [Boundary.lean](Boundary.lean) checks the scalar identity and final
  inequalities under the moment and case assumptions. The operator
  argument and the all-length measure comparison are on paper.

These checks do not constitute an end-to-end Lean proof of the
independent law or a decision of the ordinary problem.
