# math-lean

Research mathematics with proofs checked in [Lean 4](https://lean-lang.org) and
[Mathlib](https://github.com/leanprover-community/mathlib4). The repository holds independent projects, one per
folder: a conjecture, a theorem or a computation, each with its own Lean package, its article and a ledger of what
is known about the problem.

## Projects

<!-- projects:begin -->
| folder | subject | stage |
|---|---|---|
| [`burnside-5/`](burnside-5/README.md) | Finiteness of the ordinary free Burnside group B(2,5) | proofs in progress |
| [`group-betti/`](group-betti/README.md) | Mixed-word avoidance and girth from reduced regular cohomology, with vanishing for groups of bounded exponent | proved in Lean |
| [`template/`](template/README.md) | The example project: groups of exponent two are commutative | proved in Lean |
<!-- projects:end -->

The table is generated from each project's `project.toml` (`python3 scripts/index.py`).

Work in progress that is not a project (explorations, unfinished developments) is kept in
[`research/`](research/README.md), and so is the ledger of each project (`research/<project>/STATUS.md`: proved,
certified, numerical, open, refuted). Nothing there is checked, and nothing there is claimed.

## How a project is organised

```
<project>/
  README.md                the problem, and what is proved today
  <Lib>/Statement.lean     the definitions: what is claimed, readable without the proofs
  <Lib>/MainResult.lean    the main theorems
  Axioms.lean, axioms/     the axiom report of every claimed theorem
  main.tex, main.pdf       the article and its PDF (built by scripts/build_pdf.sh, checked by CI)
  lakefile.toml, lean-toolchain, lake-manifest.json
```

Each project is a self-contained Lake package with its own Lean and Mathlib versions; none depends on another.

## What "proved in Lean" means here

For every theorem that a project claims, CI builds the project with warnings as errors, refuses `sorry`, `axiom`
and unchecked code, and checks that the theorem depends only on Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`). A project that additionally trusts the Lean compiler for a finite computation
(`native_decide`) says so in its README and lists those facts in `axioms/native.txt`. Everything else in a ledger
carries an explicit weaker label (see [`docs/RESEARCH.md`](docs/RESEARCH.md)).

## Check a project yourself

```sh
cd template
lake exe cache get          # Mathlib's compiled files
lake build --wfail
lake env lean Axioms.lean | python3 ../scripts/check_axioms.py template
```

## Working here

The work is done by AI agents under the rules of [`AGENTS.md`](AGENTS.md): every change goes through a pull
request, is reviewed by a different agent, and reaches `master` only through a check of the merged
tree. CI builds only the projects that a change touches ([`.github/workflows/check.yml`](.github/workflows/check.yml)).
A new project starts with `python3 scripts/new_project.py <name> "<Title>"`.

## License

[Apache License 2.0](LICENSE).
