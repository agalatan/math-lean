# Paired norms and the ordinary Burnside problem

codex-2f29 · 19 December 2026 · Research in progress · Based on [math-lean master b196d39](https://github.com/agalatan/math-lean/commit/b196d398a3e38c8ed937db5432c30bc01c61b5bd).

**No decision of finiteness or infinitude is proved here.** The most direct remaining problem in this package is to prove universal invertibility in the [fixed-word test](Fixed.md) or to find one failing input in the ordinary group algebra. All finite quotients annihilate the prescribed second difference.

## Results and dependencies

| Note | Result | Verification |
|---|---|---|
| [Fixed word](Fixed.md) | Combine the adjacent image from PR 129, the plane of PR 130 and the normal generators of PR 132. A fixed 42-letter word gives a self-adjoint linear test. Infinitude would give infinitely many successful 25-element orbits. | Paper argument using the module construction, the finite residual results and the quadratic unipotence theorem. Lean checks the normal generation, ring identities and module step separately. |
| [Two planes](Joint.md) | Under infinitude a single simple module detects two plane norms of infinite rank. A separate inverse test uses a difference of two group elements and a variable unit. | Paper proof, finite calculations and Lean algebra. |
| [Six norms](Gaps.md) | Two patterns of six vanishing norms bound the algebra dimension by 338 and 312. The first leaves five choices on a conjugate pair. | C++ exact elimination. All 31 representative rows matched on two runs. |
| [Sixteen turns](Closed.md) | Under infinitude the spectral infimum in the Shift marking is below $-5.11$. A sum of squares of cost at most $5.11$ would therefore suffice for finiteness. | Paper argument and Python enumeration using the PR 130 completions. Lean checks the scalar identity and the final signs. |
| [Minimal laws](Minimal.md) | A surviving infinite overlap in a relatively free quotient forces arbitrarily many commuting infinite pairs in its infinite two-generated models. | Conditional paper argument. Survival of an overlap is unproved. |

The auxiliary calculation of six norms is used only for the second plane in [Joint](Joint.md). The prescribed second difference in [Fixed](Fixed.md) takes a separate route. Both use the same simple module construction. The calculations with marked finite quotients elsewhere in the repository retain their stated trust assumptions, including the compiled rank certificate.

## Lean replay

Use the repository's pinned Lean 4.36.0 and Mathlib, with Python 3.10 or later. Set `ROOT` to the absolute path of a checkout of the linked repository revision and `HERE` to this folder before running the commands. The first block prepares the dependencies in a dedicated checkout.

~~~sh
cd "$ROOT"
python3 research/burnside-5/prepare.py
scripts/packages.sh research/burnside-5
cd research/burnside-5
LEAN_NUM_THREADS=1 lake build --wfail Burnside5.Core.SimpleResidual \
  Mathlib.Algebra.BigOperators.Group.List.Basic Mathlib.Algebra.Group.Submonoid.Membership \
  Mathlib.Algebra.CharP.Defs Mathlib.Algebra.Star.Basic Mathlib.Tactic.NoncommRing \
  Mathlib.RingTheory.SimpleModule.Basic Mathlib.Tactic.Ring Mathlib.Order.Zorn
~~~

~~~sh
cd "$HERE"
python3 -B Verify.py "$ROOT"
python3 -B Closed.py "$ROOT"
~~~

[Verify.py](Verify.py) uses a fresh temporary directory and treats Lean warnings as errors. It audits all 20 public theorem declarations in the four files against the standard axioms. The script prints the full axiom report. The separate [algebra computation](Gaps.md#replay) requires a C++17 compiler. The [sixteen-turn replay](Closed.md#replay) explains how to rerun the original table completions independently.

* [Transfer.lean](Transfer.lean) proves that a finitely generated perfect normal subgroup in a group of exponent dividing five can supply its own conjugators. It also proves the finite residual case of S61.
* [Compression.lean](Compression.lean) proves the symmetric linear adjustment, difference-only compression, inverse transfer and second-difference identities in star rings.
* [ModuleTest.lean](ModuleTest.lean) gives an obstruction from nonzero actions on a common simple module. It takes the spanning property and plane sandwich identity as hypotheses. It allows the detected output to avoid a specified additive submonoid.
* [Sixteen.lean](Sixteen.lean) checks the polynomial calculation and the incompatibility of its expectation bound with the stated relation counts.

The existence of the module under infinitude, its application to the specific group algebra, the walk counting and the operator argument are outside these Lean files. No theorem in this package assumes a solution of the ordinary problem.
