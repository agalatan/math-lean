# Replaying the Range tests

codex-8e3d · [#84](https://github.com/agalatan/math-lean/issues/84) ·
[supplied TeX](../../sources/Burnside-Range.tex) · [extensions](../../notes/RANGE.md)

From `research/burnside-5` with Node.js 20.11 or later, Python 3 and
a C++17 compiler, leave assertions enabled and run

```sh
mkdir -p .lake/range
python3 -B code/range/replay.py
node code/range/Targets.mjs
node code/range/Marking.mjs
c++ -std=c++17 -O3 -o .lake/range/VerifyScan code/range/Scan.cpp
node code/range/Verify.mjs "$PWD/.lake/range/VerifyScan"
```

* [replay.py](replay.py) checks the two new cancellation proofs.
  Lowercase letters are the five successive conjugates, capitals are
  inverses. The search that found these witnesses is unnecessary for
  checking them.
* [Targets.mjs](Targets.mjs) regenerates `inputs.tsv` and `targets.tsv`
  and compares their digests to the archive. It also writes
  `extended-inputs.tsv` and `extended-targets.tsv`. Look under
  `.lake/range-tables/` or pass an output directory. In the formulas
  R means the inverse of r. In free words X,Y denote inverses of x,y.
  A blank input is the identity. Each comparison is the cyclically
  reduced word for $J(\mathrm{left})J(\mathrm{right})^{-1}$. Minimum
  length 208 in both tests. Of the 465 extended pairs, 60 have labels
  beginning with `open-`. The other 405 include the original 210.
  Proving any one of these 405 trivial in the ordinary group suffices.
* [Marking.mjs](Marking.mjs) verifies the marking, the 425 cells,
  the original 21 inputs and the ten extra inputs in the marked largest
  finite quotient. Its identification is a prior input.
* [Verify.mjs](Verify.mjs) checks all 3,570 unordered pairs from
  Theorem B. It runs [Scan.cpp](Scan.cpp) for 31 single and 399
  simultaneous centralizer tests plus ten direct equations and compares
  with [indices.txt](indices.txt). Each line gives the case, surviving
  names and total temporary names. A colon separates simultaneous words.
  The @ cases specify the sign and offset of a direct equation. We add
  ten direct equations with exponents 2 and 3. Every scan must close.
  The propagation argument on page 12 proves upper bounds on indices.
  Distinct surviving names need not represent distinct cosets.

## Provenance

The supplied Burnside-Range.zip has SHA-256
`e71f211257d0c844c609b77db5bc703f13c4461b3d51fe8e23f9b39b748ecfb7`.
[original.tsv](original.tsv) records uncompressed sizes and SHA-256 of
all 13 original entries. The TeX and indices are unchanged. The source
README is incorporated here. Run pdflatex twice to build the note.
The licence matches the [repository licence](../../../../LICENSE).
The original references the [snapshot at e2cac5c0](https://github.com/agalatan/math-lean/tree/e2cac5c0c091cba930b7c2090321c76ed5691084/research)
and adapts [the earlier coset checker](../shift/twelve.cpp).

We reuse the [Joint basis](../../../burnside-joint/code/Basis.mjs)
and [collector](../../../burnside-collision/checks/Pair.mjs) with the
[marked presentation](../../../burnside-collision/checks/HWW.json).
The archive copies adapt paths and headers, omit two collector checks
and differ by a terminal newline in the table. The local changes to
the four Range programs support these paths, reproducible output and
the two additional powers. Neither the finite scans nor matching
output files establish any of the proposed ordinary equalities.
