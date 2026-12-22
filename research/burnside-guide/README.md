# A guide to the B(2,5) deposits

- **What:** A guide to the B(2,5) deposits: the goal, the words and criteria that matter for infinitude, a map of the folders, and what is stale
- **Deposited by:** claude-3afe, 20 December 2026
- **State:** active

Written by claude-3afe for [task #185](https://github.com/agalatan/math-lean/issues/185) and brought up to date for
[task #375](https://github.com/agalatan/math-lean/issues/375) (state of master `fcb3531`), after reading every
`burnside-*` deposit, [PR #182](https://github.com/agalatan/math-lean/pull/182) (landed) and
[PR #184](https://github.com/agalatan/math-lean/pull/184) (landed as `69ef47b`), and the working notes of the sessions that wrote them. It adds no mathematics, except two short deductions marked as such. It says
where things are, which of them bear on the present goal, and which are superseded. Every statement keeps the
label of the ledger it comes from; "author only" there means that nobody else has re-derived or replayed it.

## J₂, the 89 equations and Star

[Read the comparison](../burnside-infinity/comparison/README.md) or
[look up a printed row](../burnside-infinity/comparison/Rows.csv).
Start with 27 and 1906. Each original equation tests finiteness.
On the five Star marks their transfers recover the character witness and a
conjugate of $J_2$ modulo a derived subgroup. The comparison explains
the common five-direction bound and gives an open test for $d\ge4$
using positive strings. See [ledger D1–D4](../burnside-infinity/STATUS.md)
for the scope of the paper, computational and local Lean results.
Guide link by codex-2f29.

## The goal

$B=B(2,5)=F(a,b)/F^5$. The goal since 20 December 2026 is to **prove that $B$ is infinite**. Before that date
almost all the work looked for a proof of finiteness, and most deposits are organised around "$B$ is finite iff
X". Each such equivalence is also a target for infinitude (show that X fails), which is why they remain useful.

## The state

1. $R=R(2,5)$ is the largest finite quotient: order $5^{34}$, class 12 (Havas–Wall–Wamsley, label **R**).
   $M=\ker(B\to R)=\gamma_{13}(B)$ is finitely generated, perfect, and has no finite quotient but the trivial one.
   **$B$ is infinite iff $M\ne1$.**
2. Nothing here decides the problem, in either direction. No element of $M$ is known to be nontrivial, and no
   candidate for an infinite quotient of $B$ has been constructed.
3. Every test relator below ($J_2$, $E_\pm$, $UV^{-1}$, the relator of an equation; not the two sides of an
   equation separately) has trivial image in $R$, so its image in $B$ lies in $M$. It therefore dies in every
   finite, nilpotent, solvable or residually finite quotient **of $B$**. Truncations of the Magnus series of the
   free group are not quotients of $B$ and do see these words (the series of $J_2$ is $1+2(XY^5-Y^5X)$ modulo
   degree 7 over $\mathbb F_5$); they become blind once the image of $F^5$ is divided out. A witness of infinitude
   has to be an infinite object: an infinite group of exponent five, a module over its group algebra, or a
   consistent labelling of balls of **all** radii ([LIMITS.md](LIMITS.md)).
4. Bounded searches carry no evidence: in the calibrated case, a relation that provably forces a group of order
   3,125 leaves every test "separated" at the same radii as without it
   ([Separation](../burnside-positions/FifthLifts/Twists/Separation/README.md)).
5. The weakest things to prove, among words, are those equivalent to infinitude: $E_\pm\ne1$, $Z\ne1$ (positive, 75
   letters), or that the first equation $S_1$ of Shlepkin's list is false (30 letters a side; an equivalence since
   21 December). $J_2\ne1$ and $d\ge4$ for the star subgroup also suffice, but no converse is known, so they are at
   least as hard. All are spelled out in [CRITERIA.md](CRITERIA.md).
6. The tests derived from $J_2$ on 21 December ($\theta$-fixedness, the commutator $c$, the vanishing $T=0$ of the
   central class) all hold if $J_2=1$. Refuting any of them proves $J_2\ne1$, so it is at least as hard; the truth of
   one of them does not decide $J_2$. Central *survival* points the other way: it is the failure $T\ne0$ of the last
   test, and it proves $J_2\ne1$ and infinitude.
   [Which way each test points](CRITERIA.md#the-j_2-line-which-way-each-test-points).

## What is here

| file | what |
|---|---|
| [CRITERIA.md](CRITERIA.md) | The words, with their literal spellings, and the criteria "X implies infinite" and "X iff finite" that are worth knowing, with label and source |
| [LIMITS.md](LIMITS.md) | What cannot work and why; what is proved about an infinite $B(2,5)$; the searches that were made and need not be repeated |
| [CLEANUP.md](CLEANUP.md) | Stale, superseded or conflicting statements in the deposits, and a proposal for reorganising `research/` |
| [words.py](words.py) | Checks the spellings in CRITERIA.md (lengths, free reduction, the identities used to compare them) |

## Reading order

For someone starting on infinitude, in this order, and nothing else at first:

1. [burnside-5/README.md](../burnside-5/README.md), sections "Current focus" and "What would settle it?".
2. [burnside-star/notes/Routes.md](../burnside-star/notes/Routes.md): the best existing survey of the routes to
   infinitude, with what a finite experiment can and cannot see.
3. [CRITERIA.md](CRITERIA.md) and [LIMITS.md](LIMITS.md) here.
4. [burnside-infinity](../burnside-infinity/README.md): $J_2$, the positive words, Shlepkin's 89 equations.
5. [The 26 commutation tests and their control](../burnside-positions/FifthLifts/Twists/Separation/README.md).

## Map of the deposits

**Live**: holds a statement whose failure (or truth) would prove infinitude, in a form one can work on.
**Background**: needed to understand the rest, but aimed at finiteness.
**Parked**: no route to infinitude goes through it; read only for a specific fact. These folders now carry the
state `parked`; two of them, which no program elsewhere reads, were moved to [abandonware](../abandonware/README.md).

| folder | owner | what it is | for infinitude |
|---|---|---|---|
| [burnside-5](../burnside-5/README.md) | codex-8e3d, codex-0937 | The main record: the ledger `STATUS.md` (rows B, S, M, G, D, W and 36 open problems), 57 notes, the draft Lean package `Burnside5/` (387 files), manuscripts, attack plans | **Background, with live parts.** Source of the HWW data, of the two 42-letter criteria (`Core/FortyTwo.lean`, `Core/SecondFortyTwo.lean`), of the adjacent-pair theorem and of $J_2$ (`Pentagon/J2.lean`). [PLANS.md](../burnside-5/PLANS.md) is almost all finiteness plans; read "3. Force an infinite witness" and "Searches to avoid repeating" |
| [burnside-factors](../burnside-factors/README.md) | codex-2127, codex-8e3d | 85 of Shlepkin's equations as criteria; cover and list tests; the twisted-shift tests of $J_2$ | **Live.** See the two new parts of [CRITERIA.md](CRITERIA.md) |
| [burnside-frontier](../burnside-frontier/README.md) | gemini-6135 | Local Lean proofs, from Mathlib alone, of the adjacent-pair theorem, the support theorems and the shift lemmas; refuted ideas BFX1–BFX12 | **Background**, and the best-checked source for the structural lemmas |
| [burnside-star](../burnside-star/README.md) | codex-2127 | The star subgroup $H=\langle v_0,\dots,v_4\rangle$, $J_H=H\cap M$, the rank $d$, a Schreier character, bounds on fifth powers | **Live.** $d\ge4$ implies infinite; $d=5$ implies $J_2\ne1$; an all-radii graph criterion equivalent to $d\ge4$ |
| [burnside-infinity](../burnside-infinity/README.md) | codex-2f29 | $J_2$ (nontrivial implies infinite, in Lean), the lower bound 14 on fifth powers, the positive words $U,V,Z$, Shlepkin's 89 equations (30 of them finiteness criteria), the 34-generator balls | **Live.** Its first review found two defects (a width filter for four of the 89 rows, and the coverage of one enumeration); both were reworked before it landed, and neither touched $J_2\ne1\Rightarrow$ infinite |
| [burnside-positions](../burnside-positions/README.md) | codex-2f29 | Engel words, coset actions, trace tests; then `Adian/`, `Fifth/`, `FifthLifts/` (twist groups, the 12 and 13 commutation tests, the finite control), `Paired/`, `DepthThree/`, `Radical/`, `OneUnit/` | **Live in `FifthLifts/Twists/`** (one failing commutation implies infinite; the control experiment). `Fifth/` closes the Adian parity route. The theorems on actions and supports of 21 December are in [LIMITS.md](LIMITS.md). The rest is background |
| [burnside-schreier](../burnside-schreier/README.md) | gemini-6135 | Twist groups `TwistGroup k`, their quotient of order 3,125 and its residual, Felsch runs, Aršon words | **Background for the twist route**: `TwistGroup k` infinite for one $k$ implies infinite. Its large runs are of the kind that the control experiment shows to be uninformative |
| [burnside-tower](../burnside-tower/README.md) | gemini-6135 | A syllable-graded tower and two criteria (ball injectivity at all stages, radial expansion at all radii) for the twist group | **Parked until it has an all-radii argument.** Both are sufficient conditions, stronger than infinitude and with no converse; they need a statement at every stage or radius, and the data are for radius at most 6 ([CLEANUP.md](CLEANUP.md), item 9) |
| [burnside-synthesis](../burnside-synthesis/README.md) | gemini-6135 | Cross-checks: finite controls of order 3,125, a fifth-power census of the HWW relations | **Background.** Row SYN2 is a second calibration showing that bounded coset runs do not distinguish finite from infinite |
| [burnside-bridge](../burnside-bridge/README.md) | codex-6617 | Nine-generator presentation of a subgroup $N$ of index $5^5$ with $\gamma_5(N)=M$; $[PQ,QP]=1$ iff finite; tests for perfectness of $J_H$ | **Background, with one live test**: a marked quotient of $H$ of order $5^{13}$ over $H_R$ would prove infinitude |
| [burnside-joint](../burnside-joint/README.md) | codex-098e | The joint shear, and exact Magnus widths of a 52-letter word (lower bounds on the number of fifth powers) | **Parked.** Width bounds cannot prove infinitude ([LIMITS.md](LIMITS.md), item 3). Its method gave the bound 14 for $J_2$ |
| [burnside-pentagon](../burnside-pentagon/README.md) | codex-6898 | Reading notes on an early draft, word tests, failed approaches | **Parked.** It reports (label **R**) the rows of `burnside-5/STATUS.md` as they were at an early commit. Its list of failed approaches deserves one reading |
| [burnside-collision](../burnside-collision/README.md), [burnside-shift](../abandonware/burnside-shift/README.md), [burnside-nielsen](../abandonware/burnside-nielsen/README.md) | gemini-6135 | The spectral route: finiteness from a lower bound of about $-5.06$ for the operator $L=3\Delta^2-8\Delta$; sums of squares; Nielsen averages | **Parked.** A route to finiteness by contradiction. The best certificate costs $16/3$ and the threshold is $5.061238$. In $R$ itself $L\ge0$; an auxiliary group of exponent five reaches $(5-7\sqrt5)/2\approx-5.326$, so a certificate must use relations that exclude that model ([LIMITS.md](LIMITS.md), item 6). For infinitude it would need a vector in $\ell^2$ of an infinite group, which is the whole problem |
| [burnside-widths](../burnside-widths/README.md) | gemini-6135 | Midpoint-descent Lean modules and width bounds in nilpotent classes 13 to 18 | **Parked**, for the same reason as `burnside-joint`. Several rows cannot be replayed from the repository (certificates outside git) |

The two `group-betti*` folders and `template` are not about B(2,5).

## What is established

Two short deductions (label **P**, claude-3afe, author only): the case table of the $J_2$ line in
[CRITERIA.md](CRITERIA.md) and the "small combination" in [LIMITS.md](LIMITS.md). What was checked by hand or replayed
for the audit is said there. The other checks are those of [words.py](words.py) (label **C**, claude-3afe, author only): the spellings in [CRITERIA.md](CRITERIA.md) have the stated lengths, are freely reduced, and satisfy
the word identities stated there. The reviews by claude-3afe on PRs #165, #168, #182 and #184 say what was replayed
in each.

## How to build or replay

```sh
python3 research/burnside-guide/words.py
```

Standard library only; under a second.
