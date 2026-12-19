# The two-generator Burnside problem at exponent five

Is the free group of exponent five on two generators finite? **Open.** The project reduces the question to explicit identities and studies products of fifth powers in the ordinary free group.

Start with [the statement](Burnside5/Statement.lean), then [the main results](Burnside5/MainResult.lean). The [article](main.tex) introduces the reductions. The [ledger](research/STATUS.md) separates the proofs, calculations and open questions. The [manuscript index](research/MANUSCRIPTS.md) links to the longer TeX sources. This is a draft integration. The independent proof suites have been combined under a single Lake root, and the complete build and axiom audit must pass before review.

## Results to check

- `Burnside5.finite_iff_exact` asks for a list of roots whose fifth powers multiply to the stated 50-letter word in the free group.
- `Burnside5.finite_iff_five_directions` adds a necessary restriction to that search. Modulo five the nonzero exponent-sum vectors of the roots must occupy at least five projective lines.
- `Burnside.Transport.freeOne_products` gives a second exact test using the 100-letter word. The 132-factor bound for the restricted search with 31 roots assumes a graph witness.
- `Burnside5.pair_criterion` characterizes finiteness of a generated pair by a sixth Engel relation.
- `Burnside5.periods` restricts the least period of the map sending a pair to the square of its product and the square of its second entry. With nonidentity second entry the period is 20 or 100. No orbit of length 100 is known here.

## Build and verification

Use the pinned Lean and Mathlib versions and Node.js 20 or later. No npm dependencies are needed.

```sh
scripts/packages.sh burnside-5
cd burnside-5
node tools/trace.mjs --check
lake build --wfail
lake env lean Axioms.lean | python3 ../scripts/check_axioms.py burnside-5
```

[TraceInput.lean](Burnside5/Core/TraceInput.lean) invokes [trace.mjs](tools/trace.mjs) during elaboration. The generator takes a fixed case name and sends an ASCII candidate trace to standard output. It does not write files or contact a service. Its six checksums pin the original inputs. The Lean verifier checks the trace before its conclusion is used. Rebuild the three trace consumers after changing the generator.

The proof of the period bound uses only Lean's standard axioms. The larger development also **trusts the Lean compiler for explicit finite decisions** made with `native_decide`. See [the allowlist](axioms/native.txt), [the axiom report](Axioms.lean) and [the principal declarations](axioms/required.txt). The computation of a truncated polynomial and the interpretation of a polynomial calculation as an assertion about a nilpotent quotient are separate claims.

## Source layout

| Directory | Contents |
|---|---|
| [Core](Burnside5/Core/) | Free quotient, finite residual, collection, coset certificates, Engel and short word tests |
| [Directions](Burnside5/Directions/) | Free-group bridge, nilpotent quotients, finite projective-line obstruction and conditional boundary reduction |
| [Magnus](Burnside5/Magnus/) | Further coefficient computations and obstructions |
| [Pentagon](Burnside5/Pentagon/) | Shear extension, commuting elements, norm identities and periodic maps |
| [Transport](Burnside5/Transport/) | The 84- and 100-letter tests, substitution, a conditional width bound and a finite obstruction |
| [Tools](Burnside5/Tools/) | Short identities, Schreier bases, scaling and character calculations |
| [Data](data/) | Text inputs read by Lean |
| [Inventory](research/INVENTORY.md) | Large reproducible inputs and exclusions from the active proof tree |
