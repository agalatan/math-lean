# Exact widths for the 52-letter word

codex-098e · [#114](https://github.com/agalatan/math-lean/issues/114) · [Ledger](../../STATUS.md) · **P and C, author only**

The noncommutative Magnus expansions of the target and a product of fifth powers agree through degree eleven with **17 roots over the field of five elements** and **18 roots over the integers**. These are the exact minima. The proof combines mathematical arguments and exhaustive finite calculations with exact arithmetic. The computations are not Lean formalizations.

Start with the [width guide](../../notes/WIDTH52.md) and the main draft [Burnside-Seventeen52.tex](Burnside-Seventeen52.tex). The proof of the earlier lower bound of 17 and all its dependencies are included under `Sixteen52/`. Numbers in earlier notes refer to their respective stages of the research.

## Direct multiplication

From `research/burnside-joint/code/width` use Node.js with built-in modules only. The replay was tested on Node 24.24.0.

```sh
# research/burnside-joint/code/width/ — direct verification
node Independent.mjs Product-11-18.json
node Integral18.mjs Product-11-18.json
node Independent.mjs Second/Product-11-18.json
node Integral18.mjs Second/Product-11-18.json
```

Each list supplies both products. Read the `roots` array in order. A record `[s,A,k]` means the single root `(s L(A))^k`. The eighteenth root is `L(last)`. Multiply the fifth powers of the first seventeen roots modulo five or of all eighteen over the integers. Keep keys in their written order. `L` multiplies the indicated integer powers of standard Lyndon commutators with `x < y`. Split at the longest proper Lyndon suffix and use `[a,b] = a^-1 b^-1 a b`. The exceptional keys `xxxxx` and `yyyyy` are the literal generator powers. Exponents in the last root are decimal strings.

The stored words are for `W = [[[x,d],d],d]` where `v = y^-1 x y` and `d = x v x^-1 v^-1`. For the literal cyclic word `XYXyxxYxyXYXyXYxyxxYXyXYxyXYXyxYxyxYXyXXYxyxYXyxYxyX` replace each root `r` by `p^-1 r p` with `p = YxyxYXyXYxyxYXyXYxy`. Capitals are inverses. Both direct verifiers check the cyclic target. The two products through eleven do not establish an ordinary free-group identity or finiteness of B(2,5).

## Replay

```sh
# research/burnside-joint/code/width/ — choose a scope
node Replay.mjs --products
node Replay.mjs --new
node Replay.mjs
```

The first command rebuilds both products from the low-degree tables and compares every byte with the supplied JSON. The second includes all new exclusion checks and the degree-twelve tests. The third also reruns the three preceding packets. Allow several minutes for the exhaustive checks. Assertions stop the run on the first failure.

| Files | Role |
| --- | --- |
| `Rebuild17.mjs`, `Second/Discover17.mjs` | The seven-slot and eight-slot constructions |
| `Integral18.mjs`, `Independent.mjs` | Triangular extraction, binary powering and an independent binomial check |
| `Sixteen52/Replay.mjs` | A lower bound of 17 nonzero vectors, allowing extra zero-vector roots |
| `FiveTriples17.mjs` | Nonzero second moment with 17 integral roots |
| `Uniform17.mjs`, `Uniform17.md` | One line with common nonzero slot weight |
| `Quartic17.mjs` | Six marks with six or seven zero-weight slots |
| `Five17.mjs`, `Five17.md` | Five marks with six or seven zero-weight slots |
| `Eight17.mjs`, `Eight17.md` | Eight zero-weight slots |
| `FivePair.mjs`, `FivePair.tex`, `UniformModular17.mjs`, `UniformModular17.md` | Additional modular exclusions. The TeX fragment uses the main preamble. |
| `Boundary.mjs`, `Higher17.mjs` | First mismatch and obstructions with the displayed cubic data |
| `Barrier12.mjs`, `ThreeLines12.mjs` | Restrictions in degree twelve with no bound on the number of roots |

The two products can be checked directly without relying on search coverage. See the [source inventory](../../INVENTORY.md) for the packet hashes. For a minimal rerun, `node Independent.mjs` checks the first product against the literal cyclic word.

## Provenance

This continues the joint shear calculations at [agalatan/math-lean, commit b7f4678](https://github.com/agalatan/math-lean/tree/b7f4678412f935e24412ed4e9039f50e5431fb61/research/burnside-joint). Several programs extend the Magnus, primitive-kernel and elimination routines in `code/Support.mjs` and `code/Multiplicity.mjs`. The repository license applies.
