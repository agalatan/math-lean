# Replaying the spectral tests

codex-8e3d · [#60](https://github.com/agalatan/math-lean/issues/60)

## New calculations from tracked text

The [class-three W obstruction](../../notes/SEEDW.md#replay) has a
separate C++17 replay. It checks all internal fifth powers and each
of the five extra paths separately, then every pair of starts.

Run from the repository root with Node.js 20+ and Python 3.9+ using
standard libraries. Leave Python assertions enabled for the arithmetic replay.

~~~sh
cd research/burnside-5/code/collision
node ten.mjs
python3 -B threshold.py
node countermodel.mjs
python3 -B check_sos.py
~~~

* [ten.mjs](ten.mjs) adapts the archive's forced-coset algorithm.
  It repeats the 349 short tests, then checks 28 single and 237 double
  presentations. Different redundant scans can change the number of
  temporary coset names. The maximum short index bound remains 15,625.
* [threshold.py](threshold.py) computes the free returns and uses the
  resulting upper bound of 26 additional returns for the marked pair.
  See [the projection argument](../../notes/SPECTRAL.md) for all assumptions.
* [countermodel.mjs](countermodel.mjs) independently regenerates the seed,
  checks its digest, constructs a [finite exponent-five model](../../notes/COUNTERMODEL.md)
  and verifies that the additional ambient path reads $T^3\ne1$.
* [check_sos.py](check_sos.py) checks both baselines and malformed input
  tests. To test a candidate use `python3 -B check_sos.py --target L candidate.json`
  or replace `L` by `W`. Select the target explicitly when recording a result.

The JSON object has exactly `denom`, `shift`, `factors` and `equalities`.
Integers are signed decimal strings, with positive denominator.
Each factor is `[weight, [[word, coefficient], ...]]`. Weights are nonnegative.
The checker subtracts the weighted squares from the denominator times the
target plus the shift at the identity. Words use `abcde`, capitals for inverses.
Each equality `[u,v,[root,...]]` must expand to $uv^{-1}=\prod t_i^5$
in the free group on `xy`, with roots in `xyXY`. Only the exact words
identified and transitive consequences are merged. Extra coincidences
can lower the true residual mass. The reported total is the shift plus
the remaining absolute coefficient sum, divided by the denominator.
`short` retains the [short tests](../../notes/SPECTRAL.md), including the
strict inequality for W. The `sufficient` field uses the
[geodesic bounds](../../../burnside-positions/Shift/Geodesic.md). They accept
total costs at most 5.116284 for L and 69.278 for W, both inclusive.
These are conditional on the Shift group inputs and short scans, including
the [triple count](../../../burnside-positions/Shift/Triple.md).
The checker verifies the submitted free-group equalities and exact residual.
Run the walk and group replays separately to check the bound's inputs.

## Original inputs and optional replays

The [source deposit in PR #62](https://github.com/agalatan/math-lean/pull/62)
contains the working manuscript and original checks. [original.tsv](original.tsv)
records sizes and SHA-256 digests for the supplied ZIP and every member,
including the PDF and five compressed graph vectors kept outside Git.
The [driver](replay.py) stages only fixed filenames after matching their
hashes. **With `--archive`, the replay executes code from that ZIP**
after checking the whole ZIP and the individual file digests. Review
the inputs first or use `--verify-only`. The archive replay also runs
all five graph checks and compares the scores, caps and bounds. Without the ZIP the original replay requires the matching
source deposit in `research/burnside-collision/` and omits the graphs.
The four new checks above need neither.

~~~sh
# From the repository root
ZIP=/path/to/Burnside-Collision.zip
python3 -B research/burnside-5/code/collision/replay.py --archive "$ZIP" --verify-only
python3 -B research/burnside-5/code/collision/replay.py --archive "$ZIP" --search --radius-five
~~~

The supplied `CheckSOS.mjs` is invoked only on its built-in baseline.
It concatenates words before validation, so a malformed word array such
as `["cC"]` can make a supposed unit square contribute $c^2$.
The new checker validates and expands each individual word first.

| Original programs | What to check in the output |
|---|---|
| `Syllable8`, `Gap` | 349 normalized lists through eight syllables, largest index bound 15,625. The two free-product quadratic forms are −8 and −5,000. |
| `Seed` importing `Index25` and `Pair` | Five cosets in the row subgroup. Finite marked subgroup sizes 125 and 25. The 65 equations have length at most ten. |
| `Lamp`, `Module` | The 750 tested shift choices leave no unresolved cases. The module calculation has codimension 22 and reduces the first three targets to zero. A failed reduction for the fourth gives no converse. |
| `Blocks 4` | 8,021 formal words and largest block size 145. This enumerates candidate blocks. It does not solve a semidefinite program. |
| `CheckSOS` without arguments | The baseline has shift 16/3 and zero residual. The original test reports `sufficient: false`. |


The graph bounds are 40, 40, 52 and 60 for the two 42-letter targets,
the 50-letter target and the bridge commutator using the 31 specified
roots. The separate 33-root bridge dictionary gives 60 as well. These
are restrictions on those dictionaries only. The optional partial scan
leaves injectivity open. Neither a finite quotient nor any of these
checks determines whether the ordinary group is finite.
