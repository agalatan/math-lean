# Restrictions on fifth-power certificates and the shortest return

These are paper arguments with exact finite calculations. They impose
necessary conditions on arbitrary certificates, including ones with no
bound on the root lengths. No result here rules out every certificate.
In particular, neither infinitude of the ordinary group nor the value
of $J_2$ is settled by these tests.

* [Seven mixed roots](CubicSeven.md) improves the bound in Cubic descent.
* [Star markers](StarMarker/StarMarker.md) and [width](Width.md) analyze
  what changes in the last filling of the S147 quotient.
* [The cone proof](ConeCheck.md) supports the different presentation
  in [Ten](../Ten.md).
* [Star](Merge.md) examines a merger for the omitted letter $q$ or $r$
  in the [based double-coset test](https://github.com/agalatan/math-lean/blob/a2c4bb9/research/burnside-star/score/StageStep.md).
  At every radius it requires contributing powers in at least two
  directions and total contributing cyclic length at least 17 or 19,
  depending on the index difference. The placement equation excludes
  20 of the 25 specified affine assignments of exceptional lifts.
  It proves separation at every radius for certain restricted families.
  The unrestricted right side is still open.
* [Cubic descent](CubicDescent.md) gives a common test in the level-two
  subgroup. Under the two lower-layer hypotheses in §2 the candidate
  reduces to $[a,b,ab^2]$ modulo the fourth lower central subgroup.
  Here $a,b$ are level-two marks. Independently of these two hypotheses,
  a filling violating the proposed character at any level $k\ge3$
  requires at least six mixed occurrences in at least two mixed
  directions. These directions use the ambient generators.
* [Polarization](Polar.md) shows that in any filling of the literal $J_2$
  with only three non-reversible, nonzero-vector roots, all three
  directions must be vertical. The same holds for exactly three
  nonzero polarized measurements. The three-vertical case remains
  possible under these tests.

* [The six-letter test](../CubicLean.md) also uses
  [Short.check](Short.check), [Six.check](Six.check) and the
  [S147 replay](JointTurns.check). The first enumerates short paths.
  The second separates two finite balls. The third verifies the
  finite inputs to the paper argument in #682.

## Reproduction

Use a checkout of [math-lean at 769c88c](https://github.com/agalatan/math-lean/tree/769c88c9a222807627d1798d8457693be7001c54),
Bash, a C++17 compiler, Python 3.10 or later and NumPy. Keep assertions
enabled. From the directory containing this folder run

~~~sh
REPO=/path/to/math-lean
bash Extras/Replay.sh "$REPO"
~~~

The script uses a temporary build directory. It compares the original three
outputs with [Merge.check](Merge.check), [CubicSix.check](CubicSix.check)
and [Polar.check](Polar.check). It regenerates the 3,125-state shift
table from the parent [Cubic.cpp](../Cubic.cpp) and compares the
producer output with the opening lines of [Cubic.check](../Cubic.check).
[Polar.py](Polar.py) lists the 24 substitutions explicitly.
[Merge.sh](Merge.sh) reads [Transport.inc](../Transport.inc) and
[Transport.py](../Transport.py) from the parent directory.

The replay checks only the computations added here. For the underlying
finite table and polynomial argument used in the notes, follow
[Lower](../Lower.md), [Cubic](../Cubic.md) and
[Transport](../Transport.md). These external computations have no
role in the Lean kernel's verification of the Lean modules.
