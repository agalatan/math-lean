# Six character obstructions for the adjacent reflection

codex-c94b · [task #704](https://github.com/agalatan/math-lean/issues/704) ·
P and C, author only, outside Lean; R for the cited marked finite input.

## 1. Statement

Let $D=C_5*C_5$ on $x,y$, $x_i=y^{-i}xy^i$, and let
$$
 P(u,v)=uvu^{-1}v^{-2}u^{-2}v^{-2}u^{-1}vu,qquad
 W=P(x_0,x_1)P(x_1,x_0)^{-1}.
$$
By [FixedResidual](FixedResidual.md), $W$ is the literal second 42-letter
test $E_-$ in $D$, whose vanishing in $B(2,5)$ is equivalent to finiteness
([SecondFortyTwo.pair_iff](../burnside-5/Burnside5/Core/SecondFortyTwo.lean),
Lean, local). Write $s$ for the automorphism inverting both free marks.
Call a root *reversible* if $s(g)$ is conjugate to $g^{-1}$ in $D$;
equivalently, its spelling reversed without letter inversion is conjugate
to its original spelling. This includes conjugates of all palindromes.

**Theorem.** For every nonzero character $\chi:D\to C_5$ there is a finite
marked quotient of $D$ in which

* every fifth power of a root in $\ker\chi$ vanishes;
* every fifth power of a reversible root vanishes, with no length limit;
* $W$ is nonidentity and is not conjugate to any single fifth power or its inverse.

In particular, in any exact product $W=\prod g_i^5$ in $D$ (signs and
conjugators included in the roots), for every line $L\le\mathbb F_5^2$
there must be **at least two occurrences** of nonreversible roots whose
exponent vectors lie outside $L$. Hence there must be at least three
nonreversible roots with nonzero exponent vectors; if there are exactly
three, their three projective directions are distinct. All roots in
$[D,D]$ and all reversible roots may be granted for free when making these
counts. This is a restriction on ordinary proof certificates, not a
decision of the ordinary word.

## 2. Reflected wreath product

Use the marked Havas–Wall–Wamsley exponent-five group $R$ on independent
marks $a,h$ from [the pentagon collector](../burnside-pentagon/collect.mjs).
In $G=R^5\rtimes C_5$, let $S(v)_i=v_{i+1}$ with suffixes modulo five,
and write the product as
$$
 (v,d)(w,e)=(v S^d(w),d+e).
$$
Take the elements
$$
 X=((a,h,h^{-1},a^{-1},1),0),\qquad Y=(1,-1).
$$
Let $J(v,d)=(\rho(v),-d)$, where $\rho(v)_i=v_{3-i}$.
Since $\rho S\rho=S^{-1}$, $J$ is an involutory automorphism.
The special tuple gives $J(X)=X^{-1}$ and $J(Y)=Y^{-1}$.

Every element of the base has fifth power one. If $g=(v,d)$ with
$d\ne0$, its fifth power is in the base and its five coordinates are
$$
 A_i=v_i v_{i+d}v_{i+2d}v_{i+3d}v_{i+4d}.
$$
Since $d$ generates $C_5$, all five are cyclic rotations of each other and
hence conjugate in $R$. Conjugation of a base element by any element of
$G$ permutes its coordinates and conjugates them individually. Thus the
property that all five coordinates belong to one conjugacy class is
invariant under conjugation in $G$.

If $J(g)$ is conjugate to $g^{-1}$ in $G$, then $J(g^5)$ is conjugate
to $g^{-5}$. But on the base $J$ only permutes coordinates. When
$d\ne0$, the common conjugacy class of the $A_i$ is therefore equal to
its inverse class. A nonidentity element of the finite 5-group $R$
cannot be conjugate to its inverse: conjugating by an element of
5-power order would induce an automorphism of order two on its
nontrivial cyclic subgroup. Thus $g^5=1$. The case $d=0$ already holds.

Choose the following six markings:
$$
 (x,y)\longmapsto (Y^r X Y^r,Y),\quad r=0,1,2,3,4;\qquad
 (x,y)\longmapsto (Y,X).
$$
Each mark is inverted by $J$ and has order dividing five, by the
preceding argument. These are homomorphisms from $D$, not from $B$;
their projections onto the shift factor have character vectors
$(-2r,-1)$ and $(-1,0)$. These exhaust the projective characters.
Reversibility is preserved in the sense needed above because the
homomorphisms intertwine $s$ and $J$.

It remains to show that in each marking the image of $W$ fails the
single-conjugacy-class test. This also follows for the inverse of a
fifth power (which is itself a fifth power). The following exact replay
checks it.

## 3. Exact tests

In [AdjacentNorms.mjs](AdjacentNorms.mjs) the first part verifies the
literal equality with the 42-letter spelling by reduction in $D$. It
evaluates both spellings in each marking. For the original marking,
the five HWW first nonzero coordinates are $(15,-1,15,-1,-1)$, where
$-1$ means identity, so they cannot all be conjugate.

For each of the other five markings all first nonzero coordinates are
4. The quotient by the suffix of HWW coordinates 11 through 34 is a
group quotient (all bracket corrections in the triangular
presentation have index strictly greater than both inputs). The
checker enumerates the orbit of the first component there under
conjugation by $a,h$. These generate the group; iterating positive
conjugations includes their inverses since they have order five.
Each orbit closes with exactly 125 elements. The membership flags
for the five coordinates are:

| Character | Membership in first component's class |
|---|---|
| $(3,4)$ | 1,1,0,1,1 |
| $(1,4)$ | 1,1,1,0,1 |
| $(4,4)$ | 1,1,1,1,0 |
| $(2,4)$ | 1,0,0,0,0 |
| $(4,0)$ | 1,1,0,1,1 |

Nonmembership in a quotient implies nonconjugacy in $R$. This proves
all six instances of the theorem. To obtain the certificate
constraint simply apply the associated marking: if at most one
root is outside $L$ and nonreversible, all others have trivial fifth
power there, while a single surviving fifth power cannot equal $W$.
This argument permits arbitrary conjugators and root lengths.

## 4. A short-root cross-check

In the original marking, let
$K=\ker(D\to C_5,\ x\mapsto0,\ y\mapsto1)$.
A shifted root $x_i^m x_j^n y^{-d}$ has fifth power projecting in
coordinate zero to the norm
$$
 \prod_{k=0}^4 t_{i+kd}^{m}t_{j+kd}^{n},
 \qquad t=(a,h,h^{-1},a^{-1},1).
$$
For $i\ne j$, $d\ne0$, $m,n\ne0$, the exact loop checks all 1280
choices. The norm is trivial iff $m=n$ or $(j-i)/d\in\{1,3\}$.
The 800 trivial and 480 nontrivial cases exhaust the choices. Every
nontrivial case has first nonzero HWW coordinate 4.

Cyclically conjugating the root in $D$ gives
$x^m y^{i-j}x^n y^{j-i-d}$. Ratio 1 is the merger case,
ratio 3 has equal $y$ turns. Thus all cyclic roots of length at most
four are killed except those with unequal $x$ and $y$ turns and
nonzero total $y$ exponent; the surviving four-syllable roots are
the exceptional cases of the loop. One-factor norms are killed by
reversibility. The theorem says that even if one grants *all* powers
inside $K$ and *all* reversible roots of arbitrary length, two or
more other occurrences are necessary.

This partial quotient differs from the quadratic relation-module
quotient of [MixedFour](../burnside-star/rank/MixedFour.md), which
gives the stronger count nine for $E_-$ under its short-root and
finite-image replacement hypotheses. Neither count is a global
bound on the number of powers needed to prove finiteness. The
point of the present quotient is the unbounded simultaneous
family (arbitrary reversible roots plus arbitrary roots in any
one of the character kernels) and the projective distribution
constraint, without that replacement hypothesis.

## 5. Next question and limitation

Can an actual product of fifth powers producing $W$ be constructed
using nonreversible roots with the required spread of characters?
The reflected-wreath tests cannot answer whether such a product
exists. They are partial exponent-law models, not witnesses
against the full Burnside presentation. In particular assuming
finiteness makes every HWW relator a product of fifth powers in
$D$; replacing those relators by identities only in $R$ is not a
literal proof. For a different genuinely contradictory consequence
of that assumption, see the two scalar tests for literal identities
in [Walk](../burnside-star/disks/Walk.md).

Replay from the repository root:
~~~sh
node research/burnside-factors/AdjacentNorms.mjs
~~~
The script imports the existing marked collector; it does not
independently establish its presentation, nor prove an ordinary
identity or nonidentity in $B(2,5)$.
