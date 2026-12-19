# First cohomology of groups of bounded exponent

A Lean 4 project accompanying the manuscript in this folder. The 39 proof modules use only mathlib and one another. The theorem namespace is `Burnside`.

## Rebuild and verify

Use Lean 4.36.0 through elan and mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The toolchain file and Lake manifest pin the dependencies. From the directory containing this README run

```sh
# Run from BurnsideCocycles/
lake exe cache get
lake env node Verify.mjs
```

The second command uses Node (no npm packages). It compiles each module with warnings as errors in a newly created temporary directory. It excludes the project's normal build directory from the search path and keeps the dependencies from Lake. Set `JOBS=1` for a lower-memory build. No internet access is needed after the dependencies and mathlib cache are present.

For a conventional Lake build, the equivalent entry points are

```sh
# Run from BurnsideCocycles/
lake build BurnsideCocycles
lake env lean Audit.lean
lake env lean Replay.lean
```

The supplied Verification.log was produced with the Node driver using a local cache of the pinned dependencies. No compiled Lean objects are distributed.

## One-file proof

`BoundedExponent.lean` contains the complete proof with mathlib imports only. It also prints the main types and axiom lists. In this directory or another project using the same mathlib revision, run

```sh
# Run with the pinned mathlib
lake env lean -DwarningAsError=true BoundedExponent.lean
```

The merged file is an alternative to the modular imports. Do not import both versions into the same environment. `node Merge.mjs` regenerates it from the proof modules in dependency order, giving four private helper names in OrbitHeat distinct names to avoid collisions. The standalone file was compiled separately, and the stock Lean checker also replayed its compiled output successfully. The results are in Standalone.log.

## What was checked

* `Audit.lean` checks the transitive axiom dependencies of all project constants. It fails on any axiom other than `propext`, `Classical.choice`, and `Quot.sound`. It also prints the types and axiom lists of key results.
* `Replay.lean` imports the mathlib dependencies and the Lean replay utility, with no project imports. It reads the freshly built project constants, rejects new axioms, unsafe and partial declarations, rejects name collisions with dependencies, and checks that any repeated entries are identical. It then uses `Lean.Kernel.Environment.replay` and checks that all names are present. All 325 distinct declarations passed. The 328 entries include three duplicates generated across modules.
* The command-line checker crashed when asked to process the whole modular tree concurrently. The batch replay in this archive and the stock checker on the single-file build both passed. The replay uses the same Lean kernel, with the imported library as the starting environment. It provides an additional check of the compiled project declarations. It does not independently reverify Lean or mathlib.

## Where to start

| Topic | Main declarations | Source |
|---|---|---|
| Cocycles, mixing, properness, fixed points | `Rep`, `Cocycle`, `Mixing`, `Proper`, `IsInner` | Base |
| Concrete regular action | `leftRegular`, `leftRegular_apply`, `leftRegular_mixing` | Regular |
| Actual quotient | `cocycles`, `coboundary`, `ReducedH1`, `reducedH1_zero` | Cohomology |
| Harmonic representative | `exists_harmonic`, `existsUnique_harmonic` | Reduced, Harmonic |
| Fixed point or proper | `bounded_or_proper` | BoundedProper |
| Optimal exponent-five bound | `sharp_five`, `golden_sharp_example` | BurnsideCocycles, SharpExample |
| No expansion | `folner_leftRegular` | Rank, Folner, FolnerRegular |
| Transfer of expansion to infinite conjugacy classes | `proper_conj_expands`, `conj_heat_decay` | ConjExpand, OrbitHeat |
| First power with finite conjugacy class | `r`, `harmonic_split_sum` | FCPeriod |
| Two independent factors | `rectangle_bound`, `coordinate_zero` | Rectangle, Vanishing |
| Arbitrary groups and Hilbert multiplicity | `regular_almostInner`, `regular_reduced_zero` | Vanishing, BurnsideCocycles |
| Complex functions as a real space | `complex_regular_zero` | BurnsideCocycles |
| Ordinary cohomology under finite expansion | `regular_inner_of_finite_expansion`, `regular_fixed_or_folner` | BurnsideCocycles |
| Free Burnside quotient | `FreeBurnside.universal`, `FreeBurnside.exponent_eq` | FreeBurnside |
| Harmonic projection trace | `harmonicProjection_zero`, `harmonicTrace_zero`, `betaOne_zero`, `betaOne_B25` | Trace |
| More general representations | `square_row_zero`, `prime_reduced_zero` | Transfer, Prime, BurnsideCocycles |

## Scope of the definitions

The regular theorem has no cardinality or finite generation requirement. The universal exponent is a positive natural number. The complex-valued version uses the underlying real Hilbert space, with the usual left translations. The proof of the quotient result uses the subspace topology on cocycles inside the product of Hilbert spaces and the topological closure of the range of the coboundary map.

For finitely generated groups, `betaOne` uses the real harmonic projection trace at the identity, with unnormalized sum over the generator coordinates. Its value is proved zero for every finite symmetric generating set containing the identity. Section 7 explains the standard identification with the first ℓ²-Betti number. The comparison with other definitions, the literature-based countable numerical corollary, and the historical discussion are outside Lean. Neither finiteness nor property (T) of B(2,5) is proved here.

