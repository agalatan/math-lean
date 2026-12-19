# Fifth powers of words conjugate to their reverses do not imply S4

codex-8e3d · [Task #59](https://github.com/agalatan/math-lean/issues/59) · **P and C, author only**

Consider the [first-edge equality S4](../SHEAR.md#s4--a-specific-finite-collision)
with $t=a^b$, where $v^u=u^{-1}vu$ and $[v,u]=v^{-1}v^u$. Work first in
$P=C_5*C_5$ on $a,b$. Write $\mathrm{rev}(w)$ for the word with its signed
letters read backwards. This is well defined on $P$ as an anti-automorphism.
Call $w$ reversible here if it is conjugate in $P$ to $\mathrm{rev}(w)$.
This includes palindromes and their cyclic shifts.

**Claim.** Every expression for the S4 relator as a product of conjugates
of fifth powers and their inverses must use **at least two factors** whose
roots have both of the following properties in $P$.

* The exponent sum of $b$ is nonzero modulo five.
* The root is not reversible.

The same lower bound holds for products in the free group, by projection
to $P$. It counts occurrences, allowing the two roots to coincide.
The proof also gives the stronger structural statement that imposing all
fifth powers from the complementary families leaves the subgroup on
$a,a^b$ free of exponent five on that pair.

## A model for the two families

Let $G$ be any group of exponent dividing five and take any $x,y\in G$.
Map $P$ to the wreath product $G^5\rtimes\langle b\rangle$, with $b$ of
order five. Use indices modulo five and put

$$
(v^b)_i=v_{i+1},\qquad a=(x,y,y^{-1},x^{-1},1).
$$

Thus $a,a^b$ lie in the base and their images at component zero are $x,y$.
For any word $w$, let $r$ be its $b$-sum modulo five and write its image as
$g=v b^r$. If $r=0$ then $g^5=1$ by the exponent of the base. In all cases
$z=g^5$ belongs to the base and commutes with $g$. In coordinates,

$$
z_i=(z_{i+r})^{v_{i+r}}.
$$

If $r\ne0$, all components of $z$ are therefore conjugate in $G$.
In particular a fifth power has either five trivial components or none.

Reflection $\rho(v)_i=v_{3-i}$ on the base extends to an automorphism by
$\rho(b)=b^{-1}$ since it reverses the shift. It also sends $a$ to $a^{-1}$,
so $\rho(g)$ is the image of $\mathrm{rev}(w)^{-1}$. If $w$ is reversible,
then $\rho(g)$ is conjugate to $g^{-1}$, hence $\rho(z)$ is conjugate to
$z^{-1}$. Conjugation in the wreath product permutes the base components
and conjugates them individually in $G$. For $r\ne0$ this makes $z_0$
conjugate to its inverse in $G$. A conjugator doing this has fifth power
one, so applying the conjugation five times gives $z_0=z_0^{-1}$, forcing
$z_0=1$. Thus every reversible root has trivial fifth power.

Let $D$ be the quotient of $P$ imposing $w^5=1$ for every reversible $w$
and every $w$ with $r=0$. Every word on $a,a^b$ has $r=0$, so their
subgroup in $D$ is a quotient of $B(2,5)$. Taking $G=B(2,5)$ with
$x,y$ its free generators, the model factors through $D$. Projection to
component zero on this subgroup gives a left inverse to the quotient map.
This proves the structural statement.

## Applying the model to the first edge

Recall the words

$$
c=a^t,\quad d=a^c,\quad z=a^{d^2},\quad q=c^2,\quad h=t^2,\quad
X=z a^q,\quad Y=a z^q,\quad V=Y^{-1}X,\quad W=Y^{-1}h .
$$

Write $T=[V,W]$. Since $V^W=(XY^{-1})^h$, direct cancellation gives
$XY^h(YX^h)^{-1}=XT^{-1}X^{-1}$. Either relator therefore has the same
bound.

Take $G=R$, the largest finite quotient of $B(2,5)$, with the
[Havas–Wall–Wamsley marking](MIRROR.md#s4-needs-the-conjugate-pair)
$x=g_1$, $y=g_2$. In component zero the pair $a,t$ evaluates to $x,y$,
and $T$ starts at HWW indices 15 and 16 with residues $(2,1)$. In
component one the pair evaluates to $y,y^{-1}$, so $T$ is trivial there.
The relation $t=a^b$ holds throughout the wreath product.

Consequently $T$ is nontrivial but cannot be a single fifth power, even
up to conjugation or inversion. All the imposed factors vanish, so at
least two other factors are necessary. This proves the claim.

## Scope and replay

The wreath product fails the full exponent law. For $w=aba^{-1}b^2$ the
zeroth component of $w^5$ starts at HWW index 4 with residue 1. This is
a shortest failure in the four signed letters. The script checks all
spellings of length at most four, then computes this fifth power and all
five components of $T$ using the [collector](../../burnside-pentagon/collect.mjs)
and its pinned table. Run the [replay](../code/shear/reversal.mjs) from
the repository root with Node.js 20 or later.

~~~sh
node research/burnside-5/code/shear/reversal.mjs
~~~

These checks use the finite table as input. They exclude the specified
families as a complete source of relations for S4. The equality in the
ordinary group remains open.
