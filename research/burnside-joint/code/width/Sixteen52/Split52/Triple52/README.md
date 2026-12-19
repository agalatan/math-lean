# Fifth powers for the 52-letter word

This is an intermediate proof stage. For the exact degree-eleven minima and current questions, see the [combined guide](../../../README.md).

The research note is [Burnside-Triple52.tex](Burnside-Triple52.tex). This package is independent of a Lean checkout. The proof combines mathematical arguments in the note with exact finite computations in JavaScript. No Lean formalization is claimed.

Use `[u,v] = u^-1 v^-1 u v`, `v = y^-1 x y`, `d = x v x^-1 v^-1` and `W = [[[x,d],d],d]`. All statements concern the ordinary noncommutative Magnus expansion of free words through a specified degree.

| Cutoff | Minimum over F5 | Minimum over Z |
| --- | --- | --- |
| 9 | 0 | 0 |
| 10 | 14 | 15 |
| 11 | 15 to 49 | 15 to 49 |

The degree-eleven lower bound counts only roots with nonzero exponent vector modulo five. An arbitrary number of zero-vector roots cannot change it. The exact degree-eleven widths and the ordinary Burnside identity remain open here.

## Reproduce the checks

Use a current Node.js with no dependencies. Tested on Node.js v24.24.0. In this directory run `node Replay.mjs`. The calculations use exact arithmetic. A failing assertion stops the run.

- `node Moments.mjs` expands three coefficient functionals and enumerates binary quadratic profiles.
- `node Check.mjs 10` checks the primitive spaces, support bounds, moment consequences, changes of higher labels and split cases. The file's final degree-ten cubic test lists 24 survivors of a necessary condition. It does not assert 24 products.
- `node Check.mjs 11` uses the degree-ten eliminations. It checks all four-line supports, both possible conjugation columns and the last 24 split cases. It also reproduces the two permissive tests in Section 7 for width fifteen. Passing these tests is only a necessary condition.
- `node CheckFourteen.mjs` reads the fourteen literal words from `Product-10-15.json` and directly expands their concatenated fifth powers modulo five.
- `node Integral.mjs Product-10-15.json` and `node Integral.mjs Product-11-49.json` independently evaluate the complete products over the integers using BigInt, including the final root and a check of the cyclic target. They require no lower-bound computation.
- `node Discover.mjs` optionally reproduces the 24 ordered pairs from a deterministic search and compares them with the saved data. It first succeeds on trial 38. It is separate from replay.
- `node Integral.mjs --build Product-11-49.json rebuilt11.json` recomputes the final root without using its supplied exponents. The same command with `Product-10-15.json` and an unused output name works at ten.
- Run `pdflatex Burnside-Triple52.tex` twice to rebuild the note with a standard TeX Live installation.

## Reading the explicit products

Capitals are inverse letters in free words. The fourteen entries under `roots` in `Product-10-15.json` are literal words. Raise them to the fifth power in order and append the fifth power of the root encoded by `last`.

For `Product-11-49.json` each record `[s,A,B]` under `pairs` gives two consecutive roots `s L(A)` and `(s L(B))^-1`. Raise both to the fifth power and process the records in order. Append `L(last)^5`.

In `L(A)` multiply the bracket powers given by keys and exponents **in the order written**. Do not sort the JSON keys. A key is the Lyndon bracketing of its letters, splitting recursively at the longest proper Lyndon suffix. The keys `xxxxx` and `yyyyy` are the literal fifth powers of the generators. Decimal strings are exact integer exponents.

For the literal cyclic word `XYXyxxYxyXYXyXYxyxxYXyXYxyXYXyxYxyxYXyXXYxyxYXyxYxyX` conjugate each root by `p = YxyxYXyXYxyxYXyXYxy`, replacing `r` with `p^-1 r p`.

## Provenance

The starting point is [research/burnside-joint at b7f4678](https://github.com/agalatan/math-lean/tree/b7f4678412f935e24412ed4e9039f50e5431fb61/research/burnside-joint), especially `notes/DEPTHS.md`, `notes/SUPPORT.md` and `notes/MULTIPLICITY.md`. `Check.mjs` and `Discover.mjs` adapt and extend the Magnus and elimination routines in that directory's `code/Support.mjs` and `code/Multiplicity.mjs`. Changes include symmetric references, the quadratic-label tests, split cases, and the seeded pair solver. The repository license applies.
