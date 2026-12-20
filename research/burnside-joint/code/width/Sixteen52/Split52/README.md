# Fifteen fifth powers do not suffice

This is an intermediate proof stage. For the exact degree-eleven minima and current questions, see the [combined guide](../../README.md).

Read [Burnside-Split52.tex](Burnside-Split52.tex) for the proof. The previous note and all the checks it uses are included under `Triple52/`. The LaTeX sources are provided for both. The new note supersedes the earlier open width-fifteen cases.

For the literal cyclic word `XYXyxxYxyXYXyXYxyxxYXyXYxyXYXyxYxyxYXyXXYxyxYXyxYxyX`, agreement of Magnus expansions through degree eleven over F5 requires at least sixteen roots with nonzero exponent vector modulo five. An arbitrary number of zero-vector roots is permitted in this lower bound. The new explicit upper bounds are 26 factors over F5 and 27 over the integers. The exact minima through eleven and the ordinary Burnside identity remain open here.

## Replay

From this directory run `node Replay.mjs` with Node.js. The package uses only built-in modules, with no external data, network access or installation step. Tested with Node.js v24.24.0. Allow several minutes. Each assertion is exact. The computations are not formalized in Lean.

To check only the new upper bounds, run `node Integral.mjs Product-11-27.json`. The program expands the saved free words with BigInt arithmetic. It checks all coefficients of the 26-factor prefix modulo five, both sides of the integral identity including the last root, and the conjugate cyclic target.

| Files | Role |
| --- | --- |
| `Triple52/Replay.mjs` | Prior cases through fourteen and constant labels at fifteen |
| `FiveTriples.mjs` | Five triples with nonzero second moment, 150 rank tests |
| `FifteenSplit.mjs` | Both split-quadruple cases, using an independently selected commutator basis |
| `CheckQuintuple.mjs` | 749 choices of quintuple line and remaining labels |
| `Remaining.mjs` | Three triples with nonzero first moment, and the exceptional horizontal quintuple |
| `Discover27.mjs` | Reconstruct the 13 pairs from the lower coordinates on the last page |
| `Integral.mjs` | Direct verification of the new product, with optional reconstruction of the final root |

No part of the proof relies on the search for the constructive upper bound being exhaustive. To regenerate the final word independently of its saved coefficients, run `node Integral.mjs --build Product-11-27.json rebuilt.json`. The regenerated JSON was checked byte-for-byte against the supplied file. `pdflatex Burnside-Split52.tex` twice rebuilds the note on standard TeX Live.

## Reading the ordered product

Use `[u,v] = u^-1 v^-1 u v` and `x^y = y^-1 x y`. Put `v = x^y`, `d = x v x^-1 v^-1` and `W = [[[x,d],d],d]`. Each triple `[s,A,B]` in `Product-11-27.json` gives the two consecutive free roots `s L(A)` and `(s L(B))^-1`. Append the root `L(last)` after all 13 pairs. Raise each root to the fifth power. Omit the last root for the mod-five formula.

In `L(A)` multiply the powers specified by the dictionary **in stored order**. Do not sort keys. A key denotes the Lyndon commutator of its letters, split recursively at the longest proper Lyndon suffix under `x < y`. Single letters denote the generators. The exceptions `xxxxx` and `yyyyy` are the literal fifth powers of the generators. Decimal strings are exact integer exponents.

Capitals in free words are inverses. To obtain the product for the cyclic word written at the top, substitute `p^-1 r p` for every root `r`, where `p = YxyxYXyXYxyxYXyXYxy`. The checker uses this same conjugation.

## Provenance

This work continues [research/burnside-joint at b7f4678](https://github.com/agalatan/math-lean/tree/b7f4678412f935e24412ed4e9039f50e5431fb61/research/burnside-joint). The included computational tools adapt the Magnus, primitive-rank and elimination routines of `code/Support.mjs` and `code/Multiplicity.mjs` there. New calculations include the coupled cubic and quartic tests, the degree-eleven constraints on fifth-degree root labels and the 13-pair construction. The repository license applies.
