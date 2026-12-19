# Groups of exponent two are commutative

The template project: a small, complete example of the layout that every project of this repository follows.
`scripts/new_project.py` creates a new project with the same layout and the same Lean and Mathlib versions.

**Proved in Lean** ([`Template/MainResult.lean`](Template/MainResult.lean)): a group in which every element squares
to the identity is commutative (`Template.commutative_of_exponentTwo`), from Lean's standard axioms only.

| file | what |
|---|---|
| [`Template/Statement.lean`](Template/Statement.lean) | the definitions that the theorem uses: read this to see what is claimed |
| [`Template/MainResult.lean`](Template/MainResult.lean) | the theorem |
| [`Template.lean`](Template.lean) | the root module: imports every module |
| [`Axioms.lean`](Axioms.lean), [`axioms/required.txt`](axioms/required.txt) | the axiom report and the list of main results it must contain |
| [`main.tex`](main.tex), [`main.pdf`](main.pdf) | the article and its PDF, built with `scripts/build_pdf.sh template` and committed by the author |
| [`research/template/STATUS.md`](../research/template/STATUS.md) | the ledger, outside the project: what is proved, numerical, open or refuted |
| `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` | the project's own Lean package and pins |

## Build

```sh
scripts/packages.sh template        # from the repository root, once per worktree
cd template
lake build --wfail
lake env lean Axioms.lean | python3 ../scripts/check_axioms.py template
```
