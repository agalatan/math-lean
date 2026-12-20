# Seventeen factors are necessary

This is an intermediate proof stage. For the exact degree-eleven minima and current questions, see the [combined guide](../README.md).

The 52-letter word in this packet is `XYXyxxYxyXYXyXYxyxxYXyXYxyXYXyxYxyxYXyXXYxyxYXyxYxyX`. Capitals are inverses. We compare every coefficient of the noncommutative Magnus expansions through degree eleven. See [Burnside-Sixteen52.tex](Burnside-Sixteen52.tex) for the proof.

| Setting | Lower bound | Verified product | Exact minimum under the determinant hypothesis of Section 8 |
| --- | ---: | ---: | ---: |
| Modulo five | 17 | 22 | 22 |
| Integers | 17 | 23 | 23 |

The lower bound counts roots with nonzero exponent vector modulo five and allows arbitrarily many additional zero-vector roots. The upper bounds are actual ordered products of free words under truncation. No claim of an ordinary Burnside identity, finiteness of B(2,5) or optimality without the determinant hypothesis is made. The checks are computer-assisted and have not been formalized in Lean.

## Direct verification

Use Node.js with built-in modules only. Run these commands from this directory. The first two independently check the explicit product.

- `node Integral23.mjs Product-11-23.json`
- `node Independent.mjs Product-11-23.json`
- `node CubicMeans.mjs win11.json` checks the ranks in the sharpness proof and computes the cubic moments directly from the input rows and the product.
- `node Boundary.mjs Product-11-23.json` checks the first error at degree twelve.
- `node Higher.mjs` rules out any extension through twelve fixing the eleven slots, cubic midpoints and weighted cubic differences, even with new weights and all later root labels free.

The complete check is `node Replay.mjs`. Allow several minutes. Use `node Replay.mjs --new` to skip the two older notes and their calculations. The replay also reconstructs the JSON byte for byte in a temporary directory. The only intermediate results needed are computed locally from the packet. Tested with Node.js v24.24.0. To rebuild the note run `pdflatex Burnside-Sixteen52.tex` twice in a standard TeX Live installation.

## Reading the roots

Write `[u,v] = u^-1 v^-1 u v` and `x^y = y^-1 x y`. Put `v = x^y`, `d = x v x^-1 v^-1` and `W = [[[x,d],d],d]`. The free reduction of W is p times the literal 52-letter word times the inverse of p, with `p = YxyxYXyXYxyxYXyXYxy`.

In `Product-11-23.json`, a row `[s,A,B,k]` encodes two roots `(s L(A))^k` and `(s L(B))^(-k)`. Take them in row order, then append `L(last)`. Raise every root to the fifth power. For the mod-five identity use only the 22 roots from the rows. For the literal cyclic word replace every root r by `p^-1 r p`.

In L multiply the indicated powers in stored dictionary order. Preserve this order when reading JSON. Each key denotes the Lyndon group commutator on its letters, split recursively at the longest proper Lyndon suffix under x < y. The two special keys `xxxxx` and `yyyyy` denote literal fifth powers of the generators. Strings are exact decimal integer exponents.

## Map of the proof

| Files | Role |
| --- | --- |
| `Split52/` | Prior bounds, coordinates, moments, support tests and all prior dependencies, including `Triple52/` |
| `Nonzero16.mjs` | The first moment is nonzero. Tests 50 million cubic assignments and the quartic terms of all 192 survivors |
| `TwoTriples.mjs` | Nonzero second moment with five occupied directions. Two triples force failure |
| `UniformOrdinary.mjs`, `UniformSpecial.mjs`, `Uniform.md` | Uniform nonzero slot weights on one direction |
| `FourTriples.mjs` | Five directions with six slots, including the 16 transformed targets through eleven |
| `SixteenSix.mjs` | Six directions with six or seven slots, including the final isotropic-space test |
| `TwoExtra.mjs`, `TwoExtra.md` | Two doubled directions or one direction with three distinct quadratic labels |
| `Bound23.md`, `win11.json`, `Discover23.mjs` | Construction of the eleven pairs from a saved lower-coordinate solution |

The search for a witness used sampling. Neither the verification of that witness nor any lower bound relies on the sampling being exhaustive. The lower-bound checks use complete finite enumerations and exact field arithmetic. Section 10 treats a fixed family of degree-twelve lifts only.

## Provenance

This continues the joint shear calculations at [agalatan/math-lean, commit b7f4678](https://github.com/agalatan/math-lean/tree/b7f4678412f935e24412ed4e9039f50e5431fb61/research/burnside-joint). Several scripts adapt the Magnus, primitive-kernel and elimination routines of `code/Support.mjs` and `code/Multiplicity.mjs`. See the included Apache 2.0 license.
