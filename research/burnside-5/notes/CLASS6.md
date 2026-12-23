# S165. Class-six affine actions for the five-letter presentation

codex-8e3d · [Task #752](https://github.com/agalatan/math-lean/issues/752).
Paper argument and exact computation outside Lean. Subagent g6six found the
pair tests and the depth calculation. Phase6dimension contributed the
substitution and degree tests. Proofstress checked the change of generators.

Let $G_L$ kill the fifth powers of all words in $a,b$ of signed cyclic
length at most $L$. Use the [HWW table](../../burnside-collision/checks/HWW.json)
for $R=R(2,5)$ and write $Q=R/\gamma_7(R)$, with generators $g_1=a$,
$g_2=b,\ldots,g_{14}$. We use $x^y=y^{-1}xy$ and $[x,y]=x^{-1}x^y$.

**Result.** If the linear part of an affine action of $G_5$ factors
through $Q$, over a field of characteristic different from five, then
the action has a fixed point. Equivalently $H^1(G_5,V)=0$ for every
such module. The result descends to every $G_L$ with $L\ge5$.
For the part factoring through $Q/\gamma_6(Q)$ we use the all-prime
result of [BF38 §2.2](../../burnside-frontier/notes/INFINITE_ORDER_J2_AND_CLASS6_COHOMOLOGY_FRONTIER.md).
Below we handle all of exact class six. Our proof has two steps.
Adjacent pairs of conjugates have fixed points. A product identity
then forces four of those points to agree.

It suffices to work over an algebraically closed field with a primitive
fifth root $\zeta$. A consistent linear system descends to the original
field. We may restrict to the finite-dimensional span of the $Q$-orbits
of the two translations and project onto irreducibles by semisimplicity.
Use a constituent with nonzero character on $\gamma_6(Q)=
\langle g_{11},g_{12},g_{13},g_{14}\rangle$. Characters are given by
exponents of $\zeta$ in $\mathbb F_5$.

## 1. Restrict to the index-five subgroup

Write $\widehat H=\ker(\exp_a:G_5\to C_5)$ and let $H$ be its image
in $Q$. The five $b_i=b^{a^i}$ generate $\widehat H$, since they generate
a normal subgroup with quotient of order five. Thus $H=\langle
g_2,\ldots,g_{14}\rangle$. Project the translations of $\widehat H$
onto one irreducible $H$-summand $W$ at a time. If each projection has
a fixed point then $\widehat H$ does too. Its fixed set is invariant
under $G_5$ and averaging the five translates of one point finishes.

The table gives
$$
 H'\le\langle g_5,g_7,\ldots,g_{14}\rangle,\quad
 \gamma_3(H)\le\langle g_8,g_{10},g_{12},g_{13},g_{14}\rangle,\quad
 \gamma_4(H)\le\langle g_{14}\rangle,\quad H''=1.
$$
For an adjacent pair $X=b_i,\ Y=b_{i+1}$ call the pair good on $W$
if the linear image of the pair has class at least three. At $i=0$
the two fourth commutators $[Y,X,X,X]$ and $[Y,X,Y,Y]$ are $g_{14}$
and its inverse, and both mixed fourth commutators are trivial. These
identities persist under the shift by $a$. If $g_{14}$ acts trivially,
both third commutators $[Y,X,X]$ and $[Y,X,Y]$ act by scalars, and
goodness means at least one of these scalars is nonidentity.

## 2. A good adjacent pair has a unique common fixed point

Apply the following argument to the abstract two-generator presentation
on $X,Y$ imposing $X^5=Y^5=1$ and
$$
             (X^sY^t)^5=1,\qquad
 s=1,2,\quad t=\pm1,\pm2,\quad s+|t|\le3 .
$$
These six mixed relations hold because the cyclic root length in
$a,b$ is at most $s+|t|+2$. Let $U$ be the kernel of the map to
$C_5^2$ recording both exponents. The linear action on $U$ factors
through the abelian derived subgroup of the pair image. For each
character of that subgroup occurring on $W$, project the affine action
of $U$ onto a one-dimensional coordinate of its weight space.

As in [DerivedFive §§2–3](../../burnside-star/rank/DerivedFive.md), the
16 slots $X^iY^jX^{-i}Y^{-j}$ with $1\le i,j\le4$ generate $U$.
With representatives $Y^jX^i$, an $X$ step contributes nothing
and a $Y$ step contributes the inverse old slot times the new slot.
Slots on the axes are the identity. Write $z(i,j)$ for the character
of a slot. To see the possible shapes, write the slot as
$[Y^{-j},X^{-i}]^{-1}$. On the abelian commutator group,
$[Y^v,X^u]$ is the product of the $[Y,X]$ conjugated by $X^rY^s$,
$0\le r<u,0\le s<v$, for nonnegative representatives $u,v$.
This follows by the two commutator product rules. Conjugation by
$X,Y$ commutes on this group. Expanding each operator as one plus
a difference and summing gives the coefficients
$\binom{u}{h+1}\binom{v}{k+1}$ for $h,k$ successive differences.
Terms with $h+k>2$ vanish.

Consequently $z$ is zero on the axes. When $g_{14}$ acts trivially
the top part is a nonzero combination of $i^2j,ij^2$. Otherwise
the top part is a nonzero multiple of $i^3j-ij^3$, with no $i^2j^2$.
Changing the starting vertex translates the arguments and subtracts
the new axes, as in DerivedFive. This removes the $ij$ term in the
cubic case and both cubic terms in the quartic case. Scaling the
primitive root then leaves exactly the following list of candidates.
$$
  ij^2,\qquad i^2j+tij^2,\qquad i^3j-ij^3+tij,\quad t\in\mathbb F_5.
$$
The changed starting vertex amounts to precomposing the action of
$U$ with conjugation by a representative. This preserves the fixed
point question since it permutes $U$.

Translate the affine origin to kill the translation of one slot with
nonzero exponent. For the other 15 translations use the rows of the
six mixed relations from every starting vertex. The checker uses
[DerivedFive.py](../../burnside-star/rank/DerivedFive.py) to select
minors and compute exact cyclotomic norms. At most two minors suffice
on each of the eleven arrays to get a gcd with no prime factor
other than five. Thus the remaining translations vanish, in every
allowed characteristic and for every primitive root. This fixes a
point for $U$ in each coordinate. There are no $U$-invariant vectors
since every array is nonzero, so the common point is unique.
Normality of $U$ makes it fixed by $X,Y$ as well.

## 3. Cover the linear actions

Let $S=\langle g_5,\ldots,g_{14}\rangle$, abelian and normal in $Q$.
Choose an $S$-character $c$ on $W$. By reciprocity and semisimplicity,
$W$ embeds in $\operatorname{Ind}_S^H c$ of degree 125. We can
check injectivity of linear equations in this larger space.

First, before restricting to $H$, swapping $a,b$ is allowed on $G_5$.
On $g_{11},g_{12},g_{13},g_{14}$ the swap gives
$g_{14}^3,g_{13}^3,g_{12}^2,g_{11}^2$. Thus after possibly swapping and
choosing the primitive root it suffices to cover
$$
      c_{14}=1,\qquad\text{or}\qquad
      c_{14}=c_{11}=0,\quad c_{13}=1 .
$$
These strata contain $5^9+5^7=2031250$ characters.

In selecting a representative use conjugation by $a,b$ and substitutions
$a\mapsto a^{-1}$ and $b\mapsto b^2$. In the first stratum also use
$a\mapsto ab$. Each substitution fixes the other letter. They preserve
$S$ and $H$ and act by automorphisms on $Q$, since $Q$ is the free
class-at-most-six, exponent-five quotient and the substitutions are
invertible there. The code evaluates them on the defining commutators
and checks that the normalized characters stay in the specified strata.
The word substitutions can be applied to the **marked generators** of
the original action for the following reasons.

* A composite marking, up to simultaneous conjugation in the original
  group, has $A=a^{\pm1}b^r$, $B=b^u$ with $u\ne0\bmod5$. Indeed the
  non-inner substitutions give $b^l a^{\pm1}b^r,b^u$, and a simultaneous
  conjugation absorbs the first $b$-power. Therefore $A^5=B^5=
  (AB^s)^5=1$ for every $s$, and $A,B$ generate $G_5$. The elements
  $B_i=B^{A^i}$ generate $\widehat H$.
* Any new adjacent pair generates the same subgroup as two old
  adjacent generators, up to conjugation by an element of $\widehat H$.
  Indeed the pair at zero generates a conjugate of
  $\langle b,b^{a^{\pm1}}\rangle$. For a general conjugator, write
  it as $a^i h$ with $h\in\widehat H$ and shift the old pair by $i$.
  Thus goodness and the fixed point transfer on this very summand.
  In particular we need no claim that powering $b$ preserves the list
  of short relators.
* The changes act on the weight $c$ by precomposition. They are
  permutations on the finite normalized strata, so one can reach the
  chosen representative from any weight in its orbit. The summand
  remains invariant under the newly marked $\widehat H$. Changing
  the primitive root is harmless because the tests use norms.

The enumeration gives **387 orbits**. In each it picks a character
for which pairs $01,12,23,34$ are good by the commutator test of §1.
For the second stratum the test at position $i$ evaluates the two
third commutators after conjugation by $a^i$. They lie in $S$ and
act by scalars, so one weight suffices.

## 4. The product equations

In the chosen marking denote the affine maps of $B_i$ by $F_i$ and
their linear parts by $L_i$. Take $p_j$ to be the common fixed point
of $F_{j-1},F_j$ for $1\le j\le4$. Use $p_1$ as origin. Then
$$
           v_j=p_{j+1}-p_j\in\operatorname{Fix}(L_j)
                 \qquad(1\le j\le3).
$$
For each $1\le s\le4$ the identity
$(AB^s)^5=B_4^sB_3^sB_2^sB_1^sB_0^s=1$ gives
$$
       \sum_{j=1}^3 (1-L_4^s\cdots L_{j+1}^s)v_j=0.
$$
Indeed $F_0^s$ fixes zero and the translation of $F_i^s$ for $i>0$
is $(1-L_i^s)\sum_{j<i}v_j$. Collecting terms telescopes.

In the induced module use the basis given by the left cosets
$g_2^i g_3^j g_4^k S$. For each generator and basis vector collect
the product as the new representative times $s'\in S$. The coefficient
is $\zeta^{c(s')}$. Each $L_j$ permutes the positions in 25 cycles
of five with multiplier product one, giving one fixed vector per
cycle by summing the five iterates of a basis vector. This leaves 75
unknowns for the three differences. The four product equations give
500 rows. Each row has exactly six nonzero entries, all signed powers
of $\zeta$, as checked at construction time.

For each orbit select 75 rows by elimination at $\zeta=3\bmod 11$.
Rotate the list by 137 places for further minors. For each fixed
minor with determinant $d$, evaluate at all four primitive fifth
roots at each of four split primes. The code checks primality,
orders and distinctness. For $0\le i<4$ the coefficient of $\zeta^i$
in $d$ reduced modulo $\Phi_5$ is
$$
 \frac15\sum_{j=1}^4 d(\zeta^j)
                  (\zeta^{-ij}-\zeta^j).
$$
This is Fourier inversion with the fourth coefficient subtracted.
Hadamard bounds each embedded determinant by $6^{75/2}$ and hence
each coefficient by $2\cdot6^{75/2}$. The product of the primes
exceeds twice the latter bound. Signed CRT therefore recovers the
exact coefficients. The helper uses primes below $10^8$ and reduces
each product or multiply-subtract in signed 64-bit arithmetic.

Take integral norms and discard factors of five. Here are the counts
to reach gcd one.

| Minors | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Orbits | 0 | 290 | 60 | 21 | 9 | 3 | 1 | 1 | 1 | 0 | 1 |

A rank loss at any prime would make that prime divide every norm.
All three differences vanish. Hence all five maps have a common fixed
point, proving the result by §1.

**Consequence for [S164](PENTAGONABELIAN.md).** Any nonzero simple
constituent of the obstruction at length seven has linear image of
class at least seven. The image has order at least $5^{10}$ since
its class-five truncation has order at least $5^8$ by BF38 §2.1.
This leaves classes seven through twelve open. Even complete vanishing
of this abelian obstruction would leave the ordinary group question.

## 5. Degree and projection checks

The degree 125 in §3 belongs to a subgroup. For comparison, here is
the distribution of irreducibles of $Q$ nontrivial on $\gamma_6(Q)$
over an algebraically closed field of characteristic different from five.

| Degree | 25 | 125 | 625 |
|---|---:|---:|---:|
| Count | 3000 | 94880 | 11800 |

To reproduce it let the central exponents at $11,\ldots,14$ be
$(x,y,z,t)\ne0$. Use $D=\langle g_4,g_6,\ldots,g_{14}\rangle$ if
$y+2z\ne0$, and $D=\langle g_4,\ldots,g_{14}\rangle$ otherwise.
The former is abelian. In the latter the commutator subgroup generated
by $[g_5,g_4]=g_{12}g_{13}^2$ is killed. Thus in either case take
linear characters on $D$ and compute inertia $I$. Testing $g_9,g_{10}$
requires the first two exponents $i,j$ of a stabilizer to lie in the
kernel of the matrix with rows $(x,y),(z,t)$. This has dimension at
most one. A remaining factor $g_3^k$ contributes
$k(3x,4y+2z,4t)$ on $g_6,g_7,g_8$. This vector of coefficients is
nonzero whenever the kernel is a line. In the first case $g_5^l$
can always adjust the equation on $g_4$ uniquely.

It follows that $I/D$ has order one or five. In the line case test
a fixed generator $(i,j)$ of the line with all five $k$ on the
generators of $D$, omitting $g_4$ when it can be adjusted. With
zero kernel test just $g_3$, allowing the same adjustment. These
are all the tests in the degree computation. A character extends in
$[I:D]$ ways since $I/D$ is cyclic and $Q$ has exponent five.
Inducing gives that many irreducibles of degree $[Q:I]$ per character
orbit. Indeed the weight spaces are permuted transitively, and the
stabilizer acts on a weight space by one of the extensions. Conversely
these induced modules are irreducible by their distinct one-dimensional
weights. The sum of squares is $5^{14}-5^{10}$.

Fixed dimensions need not equal a fifth of the degree. Take the
character trivial except for exponents $1,3$ on $g_{12},g_{13}$.
Its inertia is $D\langle g_3\rangle$. Extend trivially on $g_3$.
For $g_3=[b,a]$ the degree-125 induced representation has 100 moving
positions giving 20 invariant vectors. Testing the 25 fixed positions
on the transversal $a^i b^j g_5^s$ gives nine trivial multipliers.
Thus the fixed rank is **29**. For the full $R$, the HWW table has
no nontrivial commutator between generators numbered 11 and above.
Their abelian subgroup has index $5^{10}$, an upper bound on the
degree by induction from a character occurring on restriction.

## 6. The extra direction at length six

In the notation of S164 write $N=\ker(F\to R)$ and $S_{\le6}$ for
the normal closure of the short fifth powers. By [S162](J2CUTOFF.md)
the largest finite 5-quotient of $G_6$ has a central kernel of order
five over $R$ and kills $J_2$. In particular
$$
             N/(S_{\le6}[N,N]N^5)\simeq C_5
$$
with trivial action. Indeed $N$ has finite index and is finitely
generated, so adjoining this module to $R$ gives a finite 5-quotient,
and the central extension itself factors through it. The same proof
applies with $N^{5^k}$ for all $k\ge1$. Thus the integral abelian
quotient is $C_5$ plus a finite group of order prime to five.
Its prime-to-five part satisfies the same restrictions as in §4 and
[S164 §2](PENTAGONABELIAN.md), using the splits on simple quotients.

The extra coordinate 33 of the central collector occurs at weight
**ten**. With $z$ the image of $(\mathtt{ABaBabb})^5$, the swap
table gives $z=[g_{25},g_1]$ in this extension. The defining swaps
give $g_{25}$ weight nine. Conversely assigning $z$ weight ten
makes every swap tail have weight at least the sum of its inputs,
and all generator power tails vanish. Thus the subgroups generated
by letters of weight at least $i$ form a central filtration, proving
$z\notin\gamma_{11}$. The same holds for $D_{11}$ in the mod-five
dimension series. Indeed the group has class at most twelve, so
$\gamma_3$ has class at most four and is generated by elements of
order five. It has exponent five by collection in class less than
five. Also the group has exponent dividing 25. Thus all the extra
power terms in $D_{11}=\prod_{i5^j\ge11}\gamma_i^{5^j}$ vanish.

## Replay

From the repository root, with Python 3.10+ and a C++17 compiler,
run the [checker](../code/shear/class-six.py) with its
[determinant helper](../code/shear/class-six.cpp).

~~~sh
d=research/burnside-5/code/shear
c++ -O2 -std=c++17 -Wall -Wextra -Werror "$d/class-six.cpp" -o /tmp/codex-8e3d-class-six
python3 -B "$d/class-six.py" /tmp/codex-8e3d-class-six
~~~
