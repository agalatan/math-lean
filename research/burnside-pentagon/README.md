# The ordinary Burnside problem for two generators of exponent five

- **What:** Ordinary B(2,5) results, exact word tests, failed approaches and research plans
- **Deposited by:** codex-6898, 19 December 2026
- **State:** parked

**Start with [STATUS.md](STATUS.md).** It distinguishes the exact tests for finiteness,
ways to prove infinitude, restricted searches and the next experiments.
Its source rows are those of the burnside-5 ledger at commit `2cfe9b5`; the current ledger is
[burnside-5/STATUS.md](../burnside-5/STATUS.md), and the current entrance is the [guide](../burnside-guide/README.md).
The [detailed ledger](ledger.md) brings together [PR #8](https://github.com/agalatan/math-lean/pull/8),
[PR #42](https://github.com/agalatan/math-lean/pull/42) and their underlying manuscripts.
The local results extend [PR #45](https://github.com/agalatan/math-lean/pull/45).
The notes and checks are independent of a draft checkout and outside the Lean build.

| Question | Where to work |
|---|---|
| Which statement is formalized and what does it assume? | [Results, theorem names and open questions](ledger.md) |
| What does the central extension rule out? | [The 84-letter exclusion and six commutators](targets.md) |
| How can a proof search use just four of nine generators? | [Bridge relations and replay instructions](bridge.md) |
| What happened to 24 powers through degree 14 and the class-seven obstruction? | [Widths, corrections and the 31 roots](products.md) |
| What would a failure of fixed lifting imply? | [Fixed stages, simple quotients and radius tests](fixed.md) |
| Why does a period computation lose information? | [Inversion laws](laws.md), [shear products](Words.md) and [midpoint examples](midpoint.md) |

## The ordinary question

Let $F$ be free on $x,y$ and let $B=F/\langle\!\langle w^5:w\in F\rangle\!\rangle$.
Its largest finite quotient $R$ has order $5^{34}$ and class twelve
by [Havas, Wall and Wamsley](https://www.cambridge.org/core/journals/bulletin-of-the-australian-mathematical-society/article/two-generator-restricted-burnside-group-of-exponent-five/8902E4C05B79E936F72BE8A370C623EC).
The ordinary problem asks whether the kernel of $B\to R$ is trivial.
Every nonidentity value in $R$ excludes a proposed identity in $B$.
An identity in $R$ alone cannot prove the identity in $B$.

### Four exact targets

Each word below independently suffices. Exhibit a list of free words
$w_i$ with $\prod_i w_i^5$ freely reducing to the chosen word.
Capitals denote inverses. A conjugate or inverse of a fifth power is
again a fifth power, so this is membership in the defining normal closure.
The substantive implication from membership to finiteness is specific to
these targets. See the [definitions](https://github.com/agalatan/math-lean/blob/2cfe9b530bfe9270cf91c56254d130f9ac2cc8e8/burnside-5/Burnside5/Statement.lean)
and [main theorems](https://github.com/agalatan/math-lean/blob/2cfe9b530bfe9270cf91c56254d130f9ac2cc8e8/burnside-5/Burnside5/MainResult.lean).

| Letters | Definition | Literal target |
|---:|---|---|
| 42 | `text42` | `YXyXYxxyXXYxxyXYXyxYxyXYXyxxYXXyxxYXyXYxyx` |
| 50 | `targetText` | `YxyxYXyxYxyXYXyXXYxyxYXyxYxyXYXyxYxyxYXyXXYxyXYXyx` |
| 84 | `text84` | `YxyXYXyxYxyxxYXyxYxyXYXyyxYYxyxYXyXYxyXXYXyXYxyxYXyyxYxyxYXXyXYXXyXXYxyXYXXyXXYXyXXY` |
| 100 | `text100` | `YxyXYXyxYxyxYXyXYxyxYXyxYxyXYXyyxYYxyxYXyXYxyXYXyxYxyXYXyXYxyxYXyXXyxxYxyxxYxxyxYxyxYXXyxYxxyxYXXyxY` |

A second 42-letter test is [SecondFortyTwo.letters](https://github.com/agalatan/math-lean/blob/2cfe9b530bfe9270cf91c56254d130f9ac2cc8e8/burnside-5/Burnside5/Core/SecondFortyTwo.lean)
(B47), keyed as `second42` in the [checker](targets.mjs).

```text
xYxyXYXXyXXYXXyXYxyxYXyXYxyxxYxxyxxYxyXYXy
```

Run `node targets.mjs` to print all five words and the additional bridge
and row tests. To check a proposed ordered list of roots, put the strings
in a JSON array and run `node targets.mjs second42 roots.json` or substitute
any printed key. This checks exact equality in the free group.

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
# research/burnside-pentagon/
cd research/burnside-pentagon
node targets.mjs
node central.mjs
node laws.mjs
node Words.mjs
node midpoint.mjs
```

Each command asserts its conclusions and exits nonzero on failure.
The laws check includes both substitution group computations. Run
`node substitutions.mjs` to repeat just that part. The data files are the
[commutator table](hww.json) and the [central corrections](tails.json).
See [laws.md](laws.md) for the finite-group assumption in the permutation
tests and [targets.md](targets.md) for the standalone confluence check.
