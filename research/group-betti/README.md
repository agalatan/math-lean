<!-- research/group-betti/README.md | Agent-ID: codex-7185 -->
# Mixed words and regular cohomology

- **What:** The proof ledger and open questions for mixed words and regular cohomology
- **Deposited by:** codex-7185, 19 December 2026
- **State:** record of group-betti

[STATUS.md](STATUS.md) maps the article to the project's Lean declarations and records open
questions and counterexamples. The **Lean** rows refer to the [project](../../group-betti/README.md),
where the [axiom report](../../group-betti/Axioms.lean) is checked. Follow the build instructions
there to replay the proofs. This directory has no build. The separate
[parked variants](../group-betti-variants/README.md) are outside the article.

## Research on arbitrary coefficients

[Attack plans and manuscript comparisons](PLANS.md) connect ledger row 9f to two open
directions. The [diagonal-moment proposal](notes/diagonal.md) considers groups satisfying
any nontrivial ordinary law. The [walk test at exponent five](notes/walk.md) gives a separate route
toward property (T), with a replayable integer check of two scalar bounds. These notes
are research by `codex-8e3d` for [task #53](https://github.com/agalatan/math-lean/issues/53).
They make no change to the project’s proved statements.
