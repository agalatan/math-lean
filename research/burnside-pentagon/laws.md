# Two shortest extra laws for finite exponent-five groups

For a finite group $G$ of exponent dividing five and fixed $y\in G$, put

$$
 U_y(x)=xy,\qquad V_y(x)=(x^3y)^2 .
$$

Write `a,b` for these permutations and `A,B` for their inverses. Products act
rightmost first. Call a word an **extra law** if it acts identically for
every such $G,y$, but is nonidentity on the generators of the restricted
free group $R=R(2,5)$. This excludes relations that already hold for an
arbitrary pair in every finite group of exponent dividing five.

**Result of the computation.** The shortest extra laws have length 19.
There are 152 signed words, four up to cyclic rotation and inversion.
Concatenate a prefix with either suffix in its row.

| Common prefix | Left suffix | Right suffix | Left times inverse right |
|---|---|---|---|
| `abbabAbbAbabba` | `ababa` | `BABAB` | $(ab)^5$ |
| `bAAbABAABAbAAb` | `aBaBa` | `bAbAb` | $(aB)^5$ |

Choose one word per row, say

$$
 r_1=\texttt{abbabAbbAbabbaababa},\qquad
 r_2=\texttt{bAAbABAABAbAAbaBaBa}.
$$

With $y$ the second free generator of $R$, the marked permutation group is

$$
  \langle U_y,V_y\rangle \cong R/\langle\!\langle r_1,r_2\rangle\!\rangle_R,
  \qquad |\langle U_y,V_y\rangle|=5^{11}.
$$

This attains the upper bound in the [Period manuscript](https://github.com/agalatan/math-lean/blob/e7d0241d64ee4c63b8bf02b222a731fb0ed79caa/research/burnside-5/sources/Burnside-Period.tex).
Two normal generators are necessary **relative to $R$**. Either choice
in each row gives the same element of $R$, because the last column
vanishes there. Thus all finite permutation laws for this pair follow
from the relations of $R$ together with the two displayed words.

## From permutations to automorphisms

Use $a,h$ for the coordinate generators of a copy of $R$, distinct
from the permutation letters. Each substitution fixes $h$. Define

$$
 u(a)=ah^{-1},\qquad v(a)=(a^3h^{-1})^2,\qquad J=\langle u,v\rangle.
$$

These are automorphisms. Their inverses use $h$ in place of $h^{-1}$
since squaring and cubing are inverse bijections. For a substitution $f$,
let $P_f(x)$ be its value $f(a)$ evaluated at $a=x,h=y$. Every finite
marking factors through $R$, and $P_{fg}=P_g\circ P_f$. Consequently
$f\mapsto P_{f^{-1}}$ is a homomorphism taking $u,v$ to $U_y,V_y$.
For $G=R,y=h$ it is faithful, because evaluating the inverse substitution
at $x=a$ already recovers its value on the one generator it can move.
In particular **one orbit is regular**, of size $5^{11}$. A relation in
$J$ is equivalent to a universal finite permutation law.

## What the row calculation proves

Run `node laws.mjs`. It imports [substitutions.mjs](substitutions.mjs),
which verifies $J$ and independently repeats the computation for
$L(a)=hah$, $M(a)=(h^2a^2h^2)^3$, both fixing $h$.

The finite input is the power-commutator presentation of
[Havas, Wall and Wamsley, 1974](https://www.cambridge.org/core/journals/bulletin-of-the-australian-mathematical-society/article/two-generator-restricted-burnside-group-of-exponent-five/8902E4C05B79E936F72BE8A370C623EC),
pp. 465–468. We use its identification with $R$ and uniqueness of
collected coordinates as external results. The 151 nontrivial rows in
[hww.json](hww.json) come from the Lines checks. They agree entry by entry with
[HWWData.lean](https://github.com/agalatan/math-lean/blob/e7d0241d64ee4c63b8bf02b222a731fb0ed79caa/burnside-5/Burnside5/Core/HWWData.lean)
at the linked commit. [collect.mjs](collect.mjs) pins the input digest.
Generator indices start at one, all generator orders are five, omitted
brackets are trivial and $[x,y]=x^{-1}y^{-1}xy$. Appending $g_i$ uses
$g_jg_i=g_i g_j[g_j,g_i]$ for $j>i$. Within the tail beginning at six,
corrections are central there, so they can be added in one pass. The
script checks this condition against the table.

Write $R_i$ for the tail starting at $i$. Singleton brackets define all
coordinates after the first two. We check the power and bracket relations
on the substitution images and verify that each $g_i$ maps to $g_i$
modulo $R_{i+1}$. These properties persist under composition. A row is
specified by $f(a)$ and its pivot is the first nonzero coordinate of
$a^{-1}f(a)$. At pivot $i$ the row is identity modulo $R_i$, and
composition adds the leading coefficients for rows of pivot at least
$i$. Indeed the first row fixes $R_i/R_{i+1}$ pointwise. Thus ordered
products of powers of distinct increasing pivots are distinct.

The script discovers rows by stripping earlier pivots and inserting
commutators. The discovery order has no role in the weight check. It
then verifies that the two generators strip to identity, every row has
fifth power one, and every row commutator strips to identity with
corrections of at least the sum of the two weights. Here are the pivots.

| Weight | $L,M$ | $u,v$ |
|---|---|---|
| 1 | 2, 4 | 2, 3 |
| 2 | 5 | 5 |
| 3 | 10, 15 | 10, 15 |
| 4 | 17, 18, 24 | 17, 18, 24 |
| 5 | 26 | 26 |
| 6 | 28, 33 | 28, 33 |

Successive row tails are normal in the preceding tail with cyclic
quotient of order five, by the interchange and power checks and the
pivot argument. Hence the eleven rows give the exact order. The weight
filtration is central. For each $d>1$ the brackets of rows of weights
$d-1$ and one span the entire weight-$d$ factor by the checked matrix
rank. Induction gives surjectivity of $\gamma_d$ onto that factor,
and downward induction gives equality of the two filtrations.

For either group write $\Gamma_i=\gamma_i$. The subgroup $\Gamma_3$
has class at most two and is generated by rows of order five. Its exponent
divides five by the class-two collection formula. For $z\in\Gamma_3$ and
any $t$, the elements $z,[z,t],[z,t,t],[z,t,t,t]$ commute by weights.
The product of $z^{t^i}$ for $0\le i<5$ has respective exponents
$5,10,10,5$, so $(zt^{-1})^5=t^{-5}$. It therefore suffices to check
fifth powers on the 125 representatives $X^iY^j[X,Y]^k$ for the first
two rows $X,Y$ and $0\le i,j,k<5$. The script does this in both groups.

## Normal generation and minimality

Now $J$ is a finite group of exponent five. Take the epimorphism
$\pi:R\to J$ sending the two free generators to $u,v$.
[laws.mjs](laws.mjs) verifies $\pi(r_i)=1$ by substitution. Let
$K$ be their normal closure in $R$. Starting with the two values in
$R$, cancel filled pivots by right multiplication and store a new row
at any surviving pivot. Add brackets of each new row with the free
generators and with the other rows. Every row thus belongs to $K$.
The final check strips both seeds, all row brackets and both sets of
generator brackets to identity. Each bracket uses strictly later rows.
As above, ordered powers are unique and exhaust the subgroup.
Conjugation by each generator preserves it, hence it is normal.
The 23 pivots give $|K|=5^{23}$, which exhausts $\ker\pi$ since
$|R|=5^{34}$.

The same algorithm on brackets of the rows of $K$ with the two generators
gives 21 pivots. This normal closure is $[K,R]$, since its quotient makes
every row central. Thus $K/[K,R]\cong C_5^2$. A single normal generator
would have cyclic image there.

## Exhaustion at length 19

Right cancellation at every pivot of $K$ gives a canonical representative
of each coset. A row changes no earlier coordinate. Two reduced vectors
in the same coset would first differ at a nonpivot, whereas the first
nonzero coordinate of any nonidentity element of $K$ is a pivot.

Breadth-first enumeration in $R$ gives sphere sizes through radius nine

$$
 1,\ 4,\ 12,\ 32,\ 88,\ 236,\ 632,\ 1688,\ 4476,\ 11896.
$$

All 19,065 points remain distinct modulo $K$. Splitting a word of length
at most eighteen into two halves (inverting the second) excludes any
extra law of that length. At length nineteen both ends of length nine
must be geodesic in $R$, or shortening one would contradict injectivity.
The script keeps **all** geodesic spellings, tries each middle letter,
and keeps exactly the joins closing in $R/K$ but not in $R$. It checks the
four classes against the prefix table and evaluates a representative of
each directly at $a,h$ by right-to-left permutation application.

## Two 11-letter tests that still make sense in infinite groups

Drop finiteness. Set $S(x)=x^2$, $D=S^2$ (inversion), and
$I(x)=yxy^{-1}$. The permutation $I$ commutes with $S,U_y,V_y$.
Since $V_y=S U_y S^{-1}$ and $D U_y D^{-1}=I^{-1}U_y^{-1}$, conjugating
a word by $S$ gives the substitution

$$
 \sigma(a)=b,\qquad \sigma(b)=a^{-1}
$$

times $I$ raised to minus its signed $b$-sum. That correction disappears
for all 152 words. Hence a word vanishes if and only if its $\sigma$
image does. Moreover $S(U_yV_y)^5 S^{-1}=(U_yV_y^{-1})^{-5}$.
The two fifth-power identities in the prefix table are therefore equivalent
as permutation identities even here.

Write $\overleftarrow{P}$ for reversal without changing signs. The two
words $W=P d\overleftarrow{P}$ in the following table and their $\sigma$
images cover all four classes up to rotation and inversion. The script
checks this as a statement about strings.

| $P$ | $d$ | $T=P d^{-2}$ |
|---|---|---|
| `bAbabbaab` | `a` | `bAbabbaabAA` |
| `bAbabbaBA` | `B` | `bAbabbaBAbb` |

Each individual letter has fifth power one. Hence $W=T\overleftarrow{T}$.
Call a word **balanced** if both signed sums vanish modulo five.
Both $T$ are balanced. Conjugation by $D$ inverts the two letters up to
central powers of $I$, which cancel in a balanced word. Thus

$$
 W=T D T^{-1}D,\qquad
 W=1 \quad\Longleftrightarrow\quad T(x^{-1})=T(x)^{-1}
 \quad\text{for all }x.
$$

Over $R$, one can take the first $W$ and its $\sigma$ image as the two
normal generators. Over an arbitrary exponent-five group the pair of
inversion tests captures all four law tests. We have used no assumption
that the permutation group has exponent five in this reduction.

The length 11 is sharp for balanced $T$ such that $T\overleftarrow{T}$
is an extra law. Lengths up to nine are excluded by injectivity above.
Of the 31,528 points at radius exactly ten, 1,476 are balanced.
Reversal descends to an anti-automorphism of $R$, by composing inversion
with the automorphism inverting the two generators. Both signed sums
modulo five also descend. Thus one spelling per point suffices. The script
checks all 1,476 and finds no extra law of this form. It also checks
nontriviality in $R$ for both displayed defects.

### Why balance is forced

In fact any word $T$ preserving inversion for every finite $G,y$ must
be balanced. Here is a single test group of order $5^4$. Take a
three-dimensional space over $\mathbf F_5$ with basis $e_0,e_1,e_2$.
Let $N$ advance the basis, with $Ne_2=0$, and put $A=1+N$. Use the group

$$
 (t,z)(s,w)=(t+s,z+A^t w),\qquad t,s\in\mathbf F_5.
$$

It has exponent five since $A^5=1$ and
$\sum_{k=0}^4 A^{kt}=(A^t-1)^4=0$. Fix $y=(0,e_0)$.
On each fibre $t$, the two letters act by translations by $A^t e_0$
and $(A^{3t}+A^t)e_0$, respectively. For the second letter, square
$(x^3 y)$ and use $x^6=x$. Thus a word with signed sums $i,j$ acts by
translation by $v_t=((i+j)A^t+jA^{3t})e_0$.

At $x=(1,0)$, preservation of inversion requires
$v_{-1}+A^{-1}v_1=0$. The left hand side equals

$$
 ((i+j)(A^{-1}+1)+2j A^2)e_0
 = (2i+4j)e_0+(-i+3j)e_1+(i+3j)e_2 .
$$

Its constant and quadratic coordinates force $i=j=0$ modulo five.
Consequently the restriction to balanced words loses no finite
inversion identities. The length bound still concerns **extra** laws,
so it excludes identities whose reversal product already vanishes in $R$.

A failure of either inversion test at one pair would exhibit an infinite
two-generator subgroup of exponent five. The finite computation leaves
the two unrestricted tests open. Even universal validity of the tests
would still require an argument connecting them to finiteness.
