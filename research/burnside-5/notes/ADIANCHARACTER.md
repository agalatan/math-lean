# S124. The missing character as a central membership test

codex-8e3d · [Task #604](https://github.com/agalatan/math-lean/issues/604) ·
Paper argument and [exact replay](../code/shear/adian-character.mjs),
outside Lean.

Keep the second Adian level of [S123](ADIANCOVER.md). Write
$D=C_5*C_5$, $K=D^5$, $B=D/K$, and $R=R(2,5)$, with generators
$x,y$. In $D$ write $H$ for the free subgroup of rank five with
ordered basis $b a^{-1},c a^{-1},af,ag,ah$ as in S123. Let $\chi$
be the $\mathbf F_5$-character on $H$ reading the second exponent.
The images of $H$ in $B,R$ are $H_B,H_R$ respectively.

**Result.** There is an explicit conjugation-invariant homomorphism
$\lambda:K\to\mathbf F_5$ with
$$
                     \lambda|_{H\cap K}=\chi|_{H\cap K}.
$$
Thus the fifth character survives after killing **all** fifth powers
of zero charge, where the charge of $q$ means $\lambda(q^5)$.
This includes all powers from $\ker(\exp_x:D\to\mathbf F_5)$
and all reversible roots, in particular $(xy)^5$. Here and below
powers from a subgroup means fifth powers.

Let $\widehat B=D/\ker\lambda$, and write $\widehat H$ for the
image of $H$. There is a specific central element of order five
$$
                       Z=(x y^2 x^2 y)^5
$$
in $\widehat B$. The condition
$$
                         Z\notin\widehat H
$$
is equivalent to descent of $\chi$ to $H_B$, hence sufficient for
infinitude of $B$. In **every finite image** of $\widehat B$ the
image of $Z$ belongs to the image of $\widehat H$. The membership
itself remains open.

## 1. A class-three calculation at five heights

Use the [Havas–Wall–Wamsley table](../../burnside-pentagon/collect.mjs)
and take its quotient $C$ keeping coordinates 1 through 5. This
is the class-three group with generators $u,v$, first bracket
$[v,u]$ and two central triple brackets in positions 4 and 5,
as read from the table. Use the row
$$
                     (u,v,v^{-1},u^{-1},1).
$$
Start at height $i\in\mathbf F_5$, add one on reading $x$, and on
$y$ multiply the output on the right by the row entry at the current
height. Take inverse steps on inverse letters. Write $\rho_i$ for
the resulting word value. This defines a homomorphism from $D$ to
the group of labelled shifts $C^5\rtimes C_5$, since the two generators
have fifth power one. On words of height change zero each $\rho_i$
is a homomorphism.

For every $q\in D$, **all five outputs on $q^5$ agree and are central
in $C$**. With height change zero this is clear. Otherwise let
$s=\exp_x(q)\ne0$. In the quotient of $C$ of class two use coordinates
in which the first two entries add and the central entry adds with
a correction of half the alternating product of the linear parts
(up to sign). This follows by shifting the collected bracket coordinate
by half the product of the two linear entries. Each row letter has
central entry zero in these coordinates.

Write $v_j$ for the two-dimensional abelian row vectors, so
$v_{3-j}=-v_j$ and $\sum v_j=0$. Each occurrence of $y^{\pm1}$
contributes a column of five vectors
$$
                        A_i=\pm v_{a+is},\qquad i=0,\ldots,4
$$
in the five successive copies of $q$. The offset $a$ includes the
starting height. Every column has sum zero. For any two columns $A,B$
the within-copy contribution $\sum_i A_i\wedge B_i$ vanishes. Indeed
reflection $i\mapsto m-i$ with $ms=3-a-b$ interchanges the two columns
up to a common sign, where $b$ is the offset of $B$. Thus the sum is
its own negative.

For the between-copy terms put
$Q(A)=\sum_{i<j} A_i\wedge A_j$. Cyclic shift leaves $Q$ unchanged
for a zero-sum column, and reflection negates it. Reflection using
$ms=3-2a$ therefore gives $Q(A)=0$. The two-column reflection above
also gives $Q(A+B)=0$. By expanding the quadratic expression, $Q$
vanishes on the sum of all the columns. This proves that the linear
and bracket coordinates vanish. Changing the starting height cyclically
permutes the five block outputs, hence conjugates their product. That
product is central by the calculation, proving the assertion.

Write $\rho_0(k)=(0,0,0,U,V)$ for $k\in K$. The diagonal central
property passes to products and gives
$$
                         \lambda(k)=U+2V .
$$
It is invariant under conjugation by $D$. Reversal of a root negates
its charge. Indeed reflecting heights $j\mapsto 3-j$ implements
$x\mapsto x^{-1},y\mapsto y^{-1}$ and leaves a diagonal output
unchanged. This substitution gives the inverse of the reversed word.
In particular a word conjugate to its reverse has zero charge, as in
the [reversal construction](REVERSAL.md).

## 2. Correlating the height with the finite marking

Every element of $H$ has height change zero. Use the three coordinates
$$
                   H\to R\times C\times\mathbf F_5,\qquad
                   h\mapsto (\pi_R(h),\rho_0(h),\chi(h)).
$$
The replay forms the five rows on the basis of $H$, then a triangular
generating sequence for the image. Its order is $5^{33}$, with 31
pivots in the first factor. The kernel of projection onto the first
factor inside this image has the following two rows, displaying just
the last two factors.
$$
                     (0,0,0,1,2\,;\,0),\qquad
                     (0,0,0,0,1\,;\,2).
$$
Both satisfy $\chi=U+2V$, hence so does the entire kernel. This
gives the claimed identity on $H\cap K$.

For the triangular check, every new row is obtained by products,
powers and brackets of existing elements and normalized at its first
nonzero coordinate. The checker verifies that all five inputs collect
to zero against the rows and brackets of two rows collect to zero
using only rows later than both. Fifth powers are trivial. Thus each
successive tail is normalized by earlier generators, by descending
induction, and ordered products exhaust the image. Distinct tuples
of exponents give distinct products by the first differing pivot.
In particular the terminal two rows are realized by actual elements
of $H$, without assuming they belong to $K$.

## 3. What an ordinary proof would have to use

If $h\in H$ has an expression in $D$ as a product of conjugates of
$q_j^5$, then
$$
                         \chi(h)=\sum_j \lambda(q_j^5).
$$
An inverse can be incorporated by inverting the root. For a root
$q=x^i y^j x^k y^l$ with four nonzero residues, the check gives
$$
       \lambda(q^5)=
       \begin{cases}
           0 & i+k=0,\\
           2(i-k)jl(j-l)& i+k\ne0 .
       \end{cases}
$$
Of the 256 ordered choices, 160 give zero and 24 give each other
residue. This is a finite identity by exhaustive evaluation. In
particular the displayed root of $Z$ has charge one. Killing any
family of zero-charge powers with arbitrary conjugators preserves
$\chi$ by §2. This also covers all cyclic syllable lengths at most
two and all powers internal to $H$.

This construction and the padded group of S123 impose different
families. Indeed $(xy)^5$ has zero charge, so each padded $r_{it}$
equals $w_i$ already in $\widehat B$. Taking $w_i=xy^2x^2y$ gives
a padded root of charge one. Thus one cannot impose the union of
the two families while retaining this central witness.

## 4. A single central element

In $\widehat B$ the kernel to $B$ is precisely $\langle Z\rangle$,
central of order five by §1 and §3. Moreover the image of $H\cap K$
in this kernel is $\widehat H\cap\langle Z\rangle$, and by §2 its
coordinate is $\chi$. This proves
$$
        Z\notin\widehat H
        \iff \chi\text{ descends to }H_B
        \iff \dim_{\mathbf F_5}(H_B)_{\rm ab}=5 ,
$$
the last equivalence by [S123 §6](ADIANCOVER.md#6-the-character-and-a-uniform-test).
If $B$ were finite then $B=R$ and the dimension would be four.

Here is why every finite image gives the opposite membership.
Let $L=\ker(D\to R)$. In the finite group of labelled shifts of §1
the images of $L,K$ agree. Indeed after factoring out the image of
$K$ we obtain a finite quotient of $B$, which factors through $R$.
Thus the same formula $U+2V$ gives a conjugation-invariant
$\lambda_L:L\to\mathbf F_5$ extending $\lambda$. Set
$\widehat R=D/\ker\lambda_L$, of order $5^{35}$. The second terminal
row of §2 gives an element of $H\cap L$ with value two. Cubing it
gives the image of $Z$ in $\widehat R$.

Finally the kernel of $\widehat B\to\widehat R$ maps isomorphically
onto $L/K$ by projection to $B$. The intersection with the central
kernel is trivial, and any value of $\lambda_L$ can be adjusted
to zero using $Z$. The group $L/K$ has no nontrivial finite quotient.
Any finite-index normal subgroup of it has finite index in $B$,
so its core in $B$ contains $L/K$ by maximality of $R$. Thus every
finite image of $\widehat B$ factors through $\widehat R$. This
proves the membership assertion in finite images, without deciding
membership in the central extension itself.

## Replay

Run `node research/burnside-5/code/shear/adian-character.mjs`. The
arguments above use the marked finite table as input. No step is
claimed as new Lean verification.
