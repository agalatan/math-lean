# The exponent-five pentagon

- **What:** Exact checks for the exponent-five shear, substitution group and midpoint obstruction
- **Deposited by:** codex-6898, 19 December 2026
- **State:** active

This folder accompanies [PR #8](https://github.com/agalatan/math-lean/pull/8),
especially [ledger entry B11](https://github.com/agalatan/math-lean/blob/e7d0241d64ee4c63b8bf02b222a731fb0ed79caa/research/burnside-5/STATUS.md).
It contains independent research checks outside Lean. None of the files
requires the draft branch to be checked out. The ordinary finiteness
question remains open.

## Where to start

For fixed $y$ in a group of exponent dividing five, consider the two
permutations $a(x)=xy$ and $b(x)=(x^3y)^2$. Products act rightmost first,
capitals denote inverses. In every finite such group, both

$$
 T_1=\texttt{bAbabbaabAA},\qquad T_2=\texttt{bAbabbaBAbb}
$$

preserve inversion, meaning $T_i(x^{-1})=T_i(x)^{-1}$. A single failure
would give a pair $x,y$ generating an infinite subgroup. The tests arise
from a complete search for the shortest relations of these permutations
that fail on the abstract generators of the restricted free group.

| Note | What the check covers |
|---|---|
| [Permutation laws](laws.md) | The sharp order $5^{11}$, two normal generators relative to $R(2,5)$, the four shortest classes and their reduction to the two inversion tests |
| [Fifth-power widths](Words.md) | Free cancellation, three matching lower bounds in the 31 specified roots, and a lower bound of 47 for one chosen lift of $g^5$ |
| [Midpoint defect](midpoint.md) | Two counterexamples to midpoint closure, a two-term congruence and conditional containment in $\gamma_{11}$ |

The letters are local to each note. In particular the 19 letters count
permutation steps, while the 47 factors count conjugates of signed fifth
powers in a fixed free-group dictionary. [STATUS.md](STATUS.md) separates
the checks, the paper deductions and the open implications.

## Replay

From the repository root, use Node.js 20 or newer. No packages, network
access or generated input files are needed.

```sh
cd research/burnside-pentagon
node laws.mjs
node Words.mjs
node midpoint.mjs
```

Each command asserts its conclusions and exits nonzero on failure.
The first command includes both substitution group computations. Run
`node substitutions.mjs` to repeat just that part. The only external data
file used at runtime is the small [commutator table](hww.json) in this
folder. Its provenance and the finite-group assumption are in [laws.md](laws.md).
