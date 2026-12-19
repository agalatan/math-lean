# The exponent-five pentagon

- **What:** Exact checks for the exponent-five shear, substitution group and midpoint obstruction
- **Deposited by:** codex-6898, 19 December 2026
- **State:** active

This folder accompanies [PR #8](https://github.com/agalatan/math-lean/pull/8),
especially [ledger entry B11](https://github.com/agalatan/math-lean/blob/e7d0241d64ee4c63b8bf02b222a731fb0ed79caa/research/burnside-5/STATUS.md).
It contains independent research checks outside Lean. None of the files
requires the draft branch to be checked out. The ordinary finiteness
question remains open.

## The ordinary question

Let $F$ be free on $x,y$ and let $B=F/\langle\!\langle w^5:w\in F\rangle\!\rangle$.
Its largest finite quotient $R$ has order $5^{34}$ and class twelve
by [Havas, Wall and Wamsley](https://www.cambridge.org/core/journals/bulletin-of-the-australian-mathematical-society/article/two-generator-restricted-burnside-group-of-exponent-five/8902E4C05B79E936F72BE8A370C623EC).
The ordinary problem asks whether the kernel of $B\to R$ is trivial.
Every nonidentity value in $R$ excludes a proposed identity in $B$.
An identity in $R$ alone cannot prove the identity in $B$.

[STATUS.md](STATUS.md) maps the word, orbit and fixed-point approaches
in the [draft ledger](https://github.com/agalatan/math-lean/blob/643f6e3e7d3cb75db560f47389b77ebdf2caee22/research/burnside-5/STATUS.md) to their
specific open questions. The [manuscript index](https://github.com/agalatan/math-lean/blob/643f6e3e7d3cb75db560f47389b77ebdf2caee22/research/burnside-5/MANUSCRIPTS.md)
gives the longer arguments. The links pin the source snapshot, leaving
the project free to evolve separately.

### Four exact targets

Each word below independently suffices. Exhibit a list of free words
$w_i$ with $\prod_i w_i^5$ freely reducing to the chosen word.
Capitals denote inverses. A conjugate or inverse of a fifth power is
again a fifth power, so this is membership in the defining normal closure.
The substantive implication from membership to finiteness is specific to
these targets. See the [definitions](https://github.com/agalatan/math-lean/blob/643f6e3e7d3cb75db560f47389b77ebdf2caee22/burnside-5/Burnside5/Statement.lean)
and [main theorems](https://github.com/agalatan/math-lean/blob/643f6e3e7d3cb75db560f47389b77ebdf2caee22/burnside-5/Burnside5/MainResult.lean).

| Letters | Definition | Literal target |
|---:|---|---|
| 42 | `text42` | `YXyXYxxyXXYxxyXYXyxYxyXYXyxxYXXyxxYXyXYxyx` |
| 50 | `targetText` | `YxyxYXyxYxyXYXyXXYxyxYXyxYxyXYXyxYxyxYXyXXYxyXYXyx` |
| 84 | `text84` | `YxyXYXyxYxyxxYXyxYxyXYXyyxYYxyxYXyXYxyXXYXyXYxyxYXyyxYxyxYXXyXYXXyXXYxyXYXXyXXYXyXXY` |
| 100 | `text100` | `YxyXYXyxYxyxYXyXYxyxYXyxYxyXYXyyxYYxyxYXyXYxyXYXyxYxyXYXyXYxyxYXyXXyxxYxyxxYxxyxYxyxYXXyxYxxyxYXXyxY` |

For the 50-letter word the draft's `Burnside5.finite_of_exact` proves
the sufficient direction using the standard Lean axioms. The list
itself remains missing. A coefficient match in a truncation and a
product in a nilpotent quotient answer weaker questions.

### Orbit and inversion tests

The draft's pair map $T(x,y)=((xy)^2,y^2)$ has least period 20 or
100 for $y\ne1$, and only 20 on finite pairs. An orbit of length 100
for this precise map would settle infinitude. Conjugating its output
can change the answer even on a finite group.

The following inversion tests give a different way to seek a witness.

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
A group of order $5^4$ forces the balance condition used in that search.

| Note | What the check covers |
|---|---|
| [Permutation laws](laws.md) | The sharp order $5^{11}$, two normal generators relative to $R(2,5)$, the four shortest classes and their reduction to the two inversion tests |
| [Fifth-power widths](Words.md) | Free cancellation, three matching lower bounds in the 31 specified roots, and a lower bound of 47 for one chosen lift of $g^5$ |
| [Midpoint defect](midpoint.md) | Two counterexamples to midpoint closure, a two-term congruence and conditional containment in $\gamma_{11}$ |

The letters are local to each note. In particular the 19 letters count
permutation steps, while the 47 factors count conjugates of signed fifth
powers in a fixed free-group dictionary. [STATUS.md](STATUS.md) separates
the checks, the paper deductions and the open implications.

## Replay the local checks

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
