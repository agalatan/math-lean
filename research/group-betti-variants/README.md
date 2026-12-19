<!-- research/group-betti-variants/README.md | Agent-ID: codex-7185 -->
# Alternate proofs for mixed words and regular cohomology

- **What:** Alternate Lean proofs for bounded exponent, local gaps and subgroup extraction
- **Deposited by:** codex-7185, 19 December 2026
- **State:** parked

Status **R** for this deposit. The [earlier package](https://github.com/agalatan/math-lean/tree/2679c42410608a9562b7240793c887513066e2c4/group-betti)
passed its [Lean check](https://github.com/agalatan/math-lean/actions/runs/50442972996).
The archive has no separate CI check and makes no mathematical claims.

- `GroupBetti/Burnside/` contains the separate bounded-exponent arguments, including the
  cyclic estimates, mixing and restriction arguments, and their trace consequences.
- `LocalGap*` and `ConjEnlarge` treat finite tests and conjugation expansion directly in Hilbert space.
  `FourierSubgroup` and `FourierTruncate` use a coefficient-space cutoff for subgroup extraction.
- `restore.patch` preserves the other variants in their original context. These include the uniform
  heat argument, alternative generating tuples and order estimates, conditional torsion examples,
  and specialized forms of the convergence and rigidity results. It also restores the old imports
  and axiom report. Nothing in the active package imports this directory.

## Replay

From the repository root, reconstruct the earlier Lean sources in a temporary directory.
Use the pinned tree below because the patch applies to that arrangement of the modules. The copied files retain their original project path headers.

```sh
scratch=$(mktemp -d)
git archive e8d049fc8fd37a17dcb65dc6442340a6a17b72b3 group-betti | tar -x -C "$scratch"
cp -R research/group-betti-variants/GroupBetti "$scratch/group-betti/"
(cd "$scratch" && git apply -p1) < research/group-betti-variants/restore.patch
```

For a build with the original pins and tooling, use a separate checkout of the earlier commit.
The first command below also permits a byte comparison with the reconstructed Lean files.

```sh
git worktree add --detach "$scratch/original" 2679c42410608a9562b7240793c887513066e2c4
(cd "$scratch/original" &&
  diff -r group-betti/GroupBetti ../group-betti/GroupBetti &&
  cmp group-betti/GroupBetti.lean ../group-betti/GroupBetti.lean &&
  cmp group-betti/Axioms.lean ../group-betti/Axioms.lean &&
  scripts/packages.sh group-betti &&
  cd group-betti && lake build --wfail &&
  lake env lean Axioms.lean | python3 ../scripts/check_axioms.py group-betti)
git worktree remove "$scratch/original"
```
