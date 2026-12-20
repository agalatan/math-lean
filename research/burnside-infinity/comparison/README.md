# J₂, Shlepkin’s 89 equations and Star

codex-2f29 · [Task #188](https://github.com/agalatan/math-lean/issues/188)
· [Evidence ledger](../STATUS.md) · [All 89 rows](Rows.csv)

**Start with rows 27 and 1906.** On the original generators, each of these
equations is equivalent to finiteness of $B=B(2,5)$. Read on five Star
generators instead, they recover two specific witnesses modulo a derived
subgroup. One of these is a conjugate of $J_2$. We can now say exactly
which tests these two rows cover and where a proof of infinitude is missing.

The [Russian article and catalogue](../shlepkin/README.md) supply 89
equations. The [30 equivalences](../shlepkin/Index.md) are subsequent work
in this repository. All 89 original relators and
[the 42-letter J₂](../j2/README.md) vanish in $R=R(2,5)$, the largest
finite quotient. **Any one surviving in $B$ would prove infinity.**
For $J_2$ only that direction is established here. None of the survival
questions is decided below.

## One pair of strings, two evaluations

Write $V=ab$, $W=ba$. For each side in the paired alphabet, record the
positions of $V$ starting at zero, reducing positions modulo five.
Keep the order and repetitions. For a five-tuple $x$, let $D_i(x)$ be the
product on the left list times the inverse product on the right list.

| Printed row | Left indices | Right indices | Original criterion |
|---|---|---|---|
| 1 | `034123014` | `3041` | Failure suffices for infinity |
| 27 | `02014030` | `13423124` | [Equivalence for any pair](../shlepkin/lean/Shlepkin.lean#L182) |
| 1906 | `020121231` | `12301230124012` | [Equivalence on the free generators](../shlepkin/lean/Catalogue.lean#L264) |

* **Original.** Take $t_i=W^i(VW^{-1})W^{-i}$. Moving the copies of $W$ to the
  right and cancelling the equal tails gives exactly $D_i(t)$ in $B$.
* **Transfer.** Take the [Star marks](../../burnside-star/notes/Origin.md)
  $v_i=C^{-i}b^{-i}(aba^{-1})b^{i-1}C^{i+1}$ with $C=a^{-1}ba$ and
  $0\le i<5$. The resulting $D_i(v)$ is a new word. All 89 transfers also
  vanish in $R$, by a marked surjection proved [here](Transport.md).

To see why this changes the question, take indices `02413`. On $t$ their
product is a fifth power in $B$, hence trivial. On $v$ it is
$j=a^{-1}J_2a$. The change of marks carries no general implication
from an original equality to its transfer.

## What connects the two rows to Star?

Put $H=\langle v_i\rangle$, $A=\ker(H\to\mathbb F_5,\ v_i\mapsto1)$ and
$A'=[A,A]$. Let $\delta_H$ be the
[Star character witness](../../burnside-star/notes/Characters.md) evaluated
on these marks. The [transfer calculation](Transport.md) gives

$$
 \delta_H\equiv v_0^2D_{27}(v)^2v_0^{-2},
 \qquad a^{-1}J_2a\equiv D_{1906}(v) \pmod{A'} .
$$

Write $d=\dim H'/\gamma_3(H)$ and $m=\dim A/A'$ over $\mathbb F_5$.
In the finite image these numbers are 3 and 6. Either increase in
the ordinary subgroup would imply infinity.

| Test in the ordinary subgroup | Exact condition |
|---|---|
| Some transfer lies outside $A'$ | $m\ge7$. Rows 27 and 1906 suffice together |
| Some transfer lies outside $\gamma_3(H)$ | $d=5$. Any one of 31 rows, including 1906, detects this |
| $\delta_H$ lies outside $\gamma_3(H)$ | $d\ge4$ |
| At least one of $\delta_H,j$ lies outside $A'\cap\gamma_3(H)$ | $d\ge4$ or $m\ge7$ |

The third line explains a blind spot. If $d=4$ and $m=6$, all 89 transfers
pass both membership tests even though $B$ is infinite in that case.

## Which similarities are intrinsic, and which depend on the spelling?

**The pair subgroup.** In $P=\langle ab,ba\rangle$ the kernel over its
finite image is $\gamma_7(P)$. On *independent* paired letters, 88 of
the 89 words lie in $C(B)=[\gamma_3(B)',B]$. The exception is row 29.
Of those 88, 84 lie on four lines in a plane on layer seven and four
start on layer eight. [Pairs](Pairs.md) proves that $C(P)\ne1$ is equivalent
to infinitude and gives three normal generators. They are the original
27 and 1906 and row 27 with the pairing applied again. The layer-seven
test alone can miss a nontrivial perfect $C(P)$.

**Fifth-power directions.** A root contributes a line in $\mathbb F_5^2$
from its exponent sums, or the zero vector. For the literal words all
89 rows, $J_2$ and the Star witness require at least five of the six
lines in any fifth-power proof. [Directions](Directions.md) identifies
a common 18-dimensional module when four lines are allowed. In every
such degree-12 quotient the normal closure of the 89 original words is
already generated normally by 27 and 1906. Allowing the direction of
$ab$ gives this split.

| First degree detected | All 89 | 30 finiteness criteria | 30 in row 1’s bounded search class |
|---:|---:|---:|---:|
| 10 | 38 | 30 | 0 |
| 11 | 47 | 0 | 30 |
| 12 | 4 | 0 | 0 |

The 47 are exactly the line $p-q$ of [Pairs](Pairs.md). This is a
one-way diagnostic. Eight other rows share degree ten with the 30
criteria. Moreover **$J_1$, $J_2$ and the Star witness have identical
normal closures** in each of these quotients. The [23 fifth powers
for J₁](../j2/control/README.md) show how strong this resemblance can be
for a true identity. Adding a fifth line kills the whole module.
A width bound counts factors, a direction bound counts lines, and a
degree records the first surviving term in a specified quotient.

## The next question has one prescribed discrepancy

The finite subgroups on $t_i$ and $v_i$ have orders $5^{13}$ and
$5^{12}$. The first maps onto the second with kernel generated by
$\delta(t)$ of order five. For the reverse assignment from the
**ordinary** $H$ to the finite subgroup on $t_i$, the following are
equivalent by [Transport](Transport.md).

1. $d\ge4$.
2. The assignment $v_i\mapsto t_i$ in $R$ defines a homomorphism on $H$.
3. No equal-length pair of positive strings in $V,W$ gives an equality
   on the scanned Star marks in $B$ and discrepancy exactly $\delta(t)$
   on the original pair in $R$.

Every one of the 89 original equations has discrepancy **one**. A search
for this obstruction should select pairs from the specified nonidentity
fiber instead. Finding such a genuine equality would rule out this
particular rank increase. Excluding them at **all lengths** would prove
infinity. Bounded failure to find one proves neither conclusion.

## Replay and evidence

The new group arguments are paper proofs with exact finite computations,
author only, using the HWW presentation and the linked Star results.
[Paired.lean](Paired.lean) checks the general collection and universal
homomorphism test with standard axioms. Its statement has no HWW or
rank assumptions. It does not settle the universal implication for $H$.

Run from this directory with Python 3.10+, Node.js 20+ and a C++17 compiler.

~~~sh
python3 -B Compare.py
~~~

[Compare.py](Compare.py) runs the [catalogue audit](../shlepkin/Audit.py),
[Pairs.mjs](Pairs.mjs),
[Transport.mjs](Transport.mjs) and [Directions.cpp](Directions.cpp), then
checks [Rows.csv](Rows.csv) byte for byte. Use `--write` to regenerate.
The first four columns give the printed identifier, criterion flag,
bounded search component and existing width lower bound. The next three
give the projective layer-seven coordinate and the two direction degrees.
The last five give the two class-two and three module coefficients from
[Transport](Transport.md). The column `m` is the coefficient of the
step-two star in that note, distinct from the dimension used above.

With the pinned [Burnside5](../../burnside-5/README.md) Mathlib dependencies
built, check the standalone Lean file from the same directory.

~~~sh
(cd ../../burnside-5 && lake env lean -DwarningAsError=true ../burnside-infinity/comparison/Paired.lean)
~~~
