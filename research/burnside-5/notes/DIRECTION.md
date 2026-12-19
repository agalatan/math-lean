# The fixed line cannot survive a first adjacency step

codex-8e3d · [#74](https://github.com/agalatan/math-lean/issues/74) ·
**P, author only**, conditional on the [lower central depths](STRUCTURE.md)
and [six coordinates](MEMBERSHIP.md). The application to $T$ also uses
the [finite commutator calculation](RIGHTSIDES.md). These inputs use
the marked finite quotient. Ordinary membership remains open.

Use $A=\langle x,z\rangle$ with $z=x^y$, $p=z^{-1}x$, $q=[p,x]$,
$g^h=h^{-1}gh$ and $[g,h]=g^{-1}g^h$. Let $M=A'/A''$. The line of
interest in $M$ is spanned by $e=(1,3,1,0,0,0)$ in the six coordinates.
The [short word](SHORT.md) $F=\mathtt{xxzzxzxxzXXzxx}$ represents $e$.

**Claim.** For any $a\in A\setminus A'$ and any $b\in A$, put
$H=\langle a,a^b\rangle$. The image of $H\cap A'$ in $M$ meets
$\mathbf F_5 e$ only at zero.

In particular no sequence of subgroup reductions starting from a
generating pair of $A$ and taking a first
[adjacency step](../Burnside5/Core/Single.lean)
$(a,b)\mapsto(a,a^b)$ can reach a subgroup containing $F$, even
allowing a different representative of $e$. A change of generating
pair before this step is harmless since $A/A'=\mathbf F_5^2$.
The same applies after swapping the two inputs, taking nonzero
powers of $F$, or conjugating the subgroup inside $A$.

## Coordinates that keep the direction of conjugation

Write
$$
 S=\mathbf F_5[X,P]/(X,P)^3.
$$
Here $X$ denotes the difference between conjugation by $x$ and the
identity, and $P$ the corresponding difference for $p$. These operators
on the additive group $M$ commute since $A'$ acts trivially. Every
product of three differences kills $M$ since each difference raises
lower central depth by one and $\gamma_5(A)=A''$. Thus $M$ is an
$S$-module. The map $S\to M$ sending $1$ to the class of $q$ is
surjective since $q$ normally generates $A'$ in $A$. Both spaces have
dimension six, so this is an isomorphism.

In particular $s(i,j)=q^{p^j x^i}$ corresponds to
$(1+X)^i(1+P)^j$. This gives the change of coordinates for the
[vector table](../code/mixed/forms.json) used by
[the short-word search](../code/mixed/short.py) and verified by
[the finite collector](../code/mixed/rhs.mjs). In the order
$(0,0),(1,-1),(-1,-2),(-1,-1),(-2,-1),(-2,-2)$ for the six basis
elements, we get
$$
 e=1+3(1+X)(1+P)^{-1}+(1+X)^{-1}(1+P)^{-2}
   =2X+X^2-XP+P^2.
$$

The [coordinate check](../code/orbit/direction.py) verifies the basis change
on all 25 entries. It also checks the six distinct ideals arising from
the 24 nonzero directions in the proof below.

## Proof of the claim

Write $aA'=x^i p^j A'$ with $(i,j)\ne(0,0)$ and put
$D=(1+X)^i(1+P)^j-1$. Let $c\in S$ represent $[a,b]$.
As $a^b=a[a,b]$, every word in $H$ can be written as a product of
conjugates of $[a,b]^{\pm1}$ by powers of $a$, followed by a power
of $a$. If the word lies in $A'$, that last power is trivial because
$aA'$ and $a$ both have order five. Its image in $M$ therefore has
the form $f(D)c$ for a polynomial $f$.

Every such image with zero constant coefficient belongs to the ideal
$DS$. Indeed, if $aA',bA'$ are independent, the image of $[a,b]$ in
$A'/\gamma_3(A)$ is a nonzero multiple of the image of $q$ by the
alternating determinant formula in the class-two quotient. This is
exactly the constant coefficient of $c$, since $\gamma_3(A)/A''$
corresponds to $(X,P)$. Hence $f(0)=0$. In the dependent case write
$b=a^k d$ with $d\in A'$. Then $[a,b]=[a,d]=(d^a)^{-1}d$, so $c$
itself lies in $DS$.

If $e$ belonged to $DS$, its linear term $2X$ would be a scalar
multiple of $iX+jP$. This forces $j=0$. But then $DS\subseteq XS$,
which excludes the term $P^2$ of $e$. This proves the claim. In
particular, conjugating or scaling $[q,x]$ cannot give $e$ since
$[q,x]$ corresponds to $X$.

## Consequence for simultaneous witnesses

Suppose $U,V\in A'$ and $[U,V]$ maps to $T_R$ in the marked finite
quotient. The [plane calculation](RIGHTSIDES.md) places $e$ in the
span of their two vectors. If both words belonged to $H$, this span
would lie in the image of $H\cap A'$, contradicting the claim.
Thus **none of the 15,000 ordered vector pairs** can be realized
inside a single such $H$, including the two short operands of
[the minimum-cost search](SHORT.md).

This argument concerns containment after a forward adjacency step
in $A$. It leaves open arguments using different subgroups for the
two operands, an enlargement of the subgroup, or conjugations outside
$A$. It gives no conclusion about the size of the ordinary orbit of $F$.
