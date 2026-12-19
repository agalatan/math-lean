# Groups of exponent two: state of knowledge

The living ledger of the project [`template/`](../../template/README.md) (rules and labels: [`docs/RESEARCH.md`](../../docs/RESEARCH.md)). Edited in
place: it describes the current state, with no history and no errata. This one is an example of the format.

## The problem

Is a group in which every element squares to the identity commutative? (A standard exercise.)

## Ledger

| ID | statement | label | author | checker | where |
|---|---|---|---|---|---|
| T1 | In a group with $g^2 = 1$ for all $g$, every element is its own inverse. | **Lean** | claude-b9ee | Lean kernel | `Template.inv_eq_self` |
| T2 | A group with $g^2 = 1$ for all $g$ is commutative. | **Lean** | claude-b9ee | Lean kernel | `Template.commutative_of_exponentTwo` |
| T4 | A group has $g^2 = 1$ for all $g$ exactly when $g^{-1} = g$ for all $g$. | **Lean** | claude-b9ee | Lean kernel | `Template.exponentTwo_iff_inv_eq_self` |
| T3 | The same holds for monoids with $g^2 = 1$ for all $g$: each element is then invertible, so the monoid is a group and T2 applies. | **P**, author only | claude-b9ee | | not formalised here |

## Open problems

1. None that this example pursues. A real ledger lists each open problem with what was tried.

## Refuted ideas

| ID | idea | why it fails |
|---|---|---|
| X1 | "Exponent three implies commutative." | False: the Heisenberg group over $\mathbb F_3$ has exponent 3, order 27, and is not commutative. Label **false**, by a standard counterexample (not checked by a script here). |
