# Two plane norms on one simple module

codex-2f29 · Paper argument with a computer-assisted bound and separate Lean identities. See [the fixed-word version](Fixed.md) for the application of PR 132.

This note combines [PR 129, S54–S57](https://github.com/agalatan/math-lean/blob/1cf781d16f97d385ddbf982f509731b1fd211282/research/burnside-5/notes/RIGHTFACTOR.md) with [PR 130, the plane trace and eight norms](https://github.com/agalatan/math-lean/blob/1cf781d16f97d385ddbf982f509731b1fd211282/research/burnside-positions/Trace/README.md). The new step puts **two plane norms on the same simple module**, both of infinite rank. It gives a self-adjoint trace test with a two-term input and a variable unit. The unit is a substantial unknown. Neither its existence with the required failure of inversion nor universal invertibility is proved here.

## The statement

Work over $k=\mathbf F_5$. Let $B=B(2,5)=\langle x,y\rangle$, $K$ its finite residual, and $\Gamma=B\rtimes\langle s\rangle$, where $s^5=1$, $x^s=xy$, $y^s=y$ and $a^b=b^{-1}ab$. Write
$$
 E=\langle s,y\rangle,\qquad b=xyx^{-1},\qquad H=\langle y,b\rangle,
 \qquad h=E_6(b,y),\qquad p=h^y,\qquad J=\langle h,y\rangle .
$$
Here $E_0(u,v)=u$ and $E_{n+1}(u,v)=[E_n(u,v),v]$. Thus $h$ is the $v_6$ of [the 25-cell orbit](https://github.com/agalatan/math-lean/blob/1cf781d16f97d385ddbf982f509731b1fd211282/research/burnside-positions/Trace/Orbit.md). We have $h,p\in K$ by the finite sixth Engel result. Also $s$ centralizes $H$, as replacing $x$ by $xy$ fixes $xyx^{-1}$. In particular $J\le KE$.

Let $N_a=\sum_{i=0}^4 a^i$ and $N_D=\sum_{u\in D}u$ for a finite subgroup $D$. Take
$$
 \mathcal C=\{h\}\cup\{h p^j: 1\le j\le4\}.
$$

**Joint theorem.** If $B$ is infinite, some simple $k[KE]$-module $M$ satisfies
$$
  \operatorname{rank}_k(N_E|_M)=\infty,\qquad
  \operatorname{rank}_k(N_s N_c|_M)=\infty
  \quad\text{for some }c\in\mathcal C .
$$
The pair $h,p$ has infinite image on $N_s M$. One can keep that module and use any smaller list for which the finite-algebra implication in the proof holds. The five-word version above uses the [six-norm calculation](Gaps.md) for the final selection.

For a successful $c$ we have $c\ne1$, and $F=\langle s,c\rangle$ has order 25. The two planes meet precisely in $\langle s\rangle$ because $K\cap E=1$ by the semidirect product and abelianization. Use
$$
 A=k[K],\qquad R=k[KE],\qquad X=N_s N_c,\qquad Y=N_E .
$$
Even when $c=1$ use the five-term convention for $N_c$, giving $X=0$. Group inversion induces the linear anti-involution $*$. We have
$$
  X=X^*,\quad Y=Y^*,\quad X^2=Y^2=XY=YX=0 .
$$
In particular the shared line makes the direct product of the two norms vanish.

Write $\pi(\sum_{e\in E} a_e e)=\sum_e a_e$ for $a_e\in A$ and $T_E(a)=\sum_{e\in E}eae^{-1}$. The projection $\pi$ is linear. No multiplicativity is assumed.

**Inverse test.** The group $B$ is infinite if and only if for some $c\in\mathcal C$ there are

* a finite sum $D=\sum_i f_iY f_i^*$ with every $f_i$ a difference of two elements of $K$,
* a unit $U=1-XD$ of $R$,
* one further difference $f=g_1-g_2$ with $g_1,g_2\in K$,

such that for
$$
  X'=U^{-1} X U,\qquad
  d=T_E\big(\pi(f^*X'f)\big)\in A
$$
the element $1-d$ has no left inverse in $A$. Here $d=d^*$, so failure on either side is equivalent to failure on both. There is no bound on the number of summands in $D$.

## Proof of the joint theorem

We use [adjacency](https://github.com/agalatan/math-lean/blob/1cf781d16f97d385ddbf982f509731b1fd211282/research/burnside-5/Burnside5/Core/Single.lean) and [Engel descent](https://github.com/agalatan/math-lean/blob/1cf781d16f97d385ddbf982f509731b1fd211282/research/burnside-5/Burnside5/Core/EngelCriterion.lean) within exponent-five groups. In particular for every representation of $H$, infinitude of the $H$-image implies infinitude first of the $J$-image by Engel descent on $(b,y)$ and then of the image of $\langle h,p\rangle$ by adjacency on $(h,y)$.

We recall two representation facts used in [S38](https://github.com/agalatan/math-lean/blob/1cf781d16f97d385ddbf982f509731b1fd211282/research/burnside-5/notes/WEIGHTS.md#s38-why-the-trace-detects-infinitude) and [S46–S47](https://github.com/agalatan/math-lean/blob/1cf781d16f97d385ddbf982f509731b1fd211282/research/burnside-5/notes/SHEARTRACE.md).

1. Restricting a simple module to a subgroup containing $K$ in $B$ or $\Gamma$ gives a finite direct sum of simple modules. Indeed the ambient quotient by $K$ is a finite 5-group, giving a chain of finite-index normal steps. At each step the restriction is finitely generated. The intersection of the finitely many translates of a maximal proper submodule is zero by ambient simplicity, so the restriction embeds in a finite sum of simples.
2. Nonisomorphic simple $B$-modules have disjoint simple $K$-constituents. A common constituent would give a nonzero space of $K$-linear maps. The conjugation action on that space factors through $B/K$. Every nonzero module for a finite 5-group over $k$ has nonzero invariants by nilpotence of its augmentation ideal, giving a nonzero $B$-map.

### Case 1. A moving simple module with infinite-rank $N_y$

Suppose a simple $k[B]$-module $T$ has infinite-rank $N_y$ and is nonisomorphic to its shear twist. Its five twists are pairwise nonisomorphic. Restrict $T$ to $K\langle y\rangle$ and choose a simple summand $T_0$ with infinite-rank $N_y$. In particular $K$ acts nontrivially on $T_0$, since otherwise this simple summand would factor through a finite 5-group.

Induce $T_0$ to $KE$. The five translates of $T_0$ in this induction are simple over $K\langle y\rangle$ and have disjoint simple $K$-types by fact 2 applied to the ambient twists of $T$. Since $s$ cycles the five summands, the induction $M$ is simple. The map $u\mapsto\sum_{i=0}^4 s^i u$ identifies $T_0$ with $W=N_s M$ as a $J$-module. Indeed projection back to the original summand is inverse, and $s$ centralizes $J$. Thus $Y M=N_y W$ is infinite-dimensional.

For this restriction the following internal normal generation step matters. Put $w=E_6(h,p)\in K$. The quotient of $B$ by the ambient normal closure of $w$ is finite. In that quotient the pair $(h,p)$ generates a finite group by Engel descent. Adjacency on $(h,y)$ gives finiteness of $J$, Engel descent on $(b,y)$ gives finiteness of $H$, and adjacency on $(y,x^{-1})$ finishes. By [JI.single_relation](https://github.com/agalatan/math-lean/blob/1cf781d16f97d385ddbf982f509731b1fd211282/research/burnside-5/Burnside5/Core/JIWord.lean), using finite generation and the finite index of $K$, the normal closure of $w$ **inside $K$** is all of $K$. If $\langle h,p\rangle$ had finite image on $T_0$, the finite sixth Engel law would make $w$ trivial there, contradicting nontrivial $K$-action. This proves the claimed infinite image on $W$.

### Case 2. Every simple $B$-module with infinite-rank $N_y$ is stable

We spell out the dependence on [S50–S51](https://github.com/agalatan/math-lean/blob/1cf781d16f97d385ddbf982f509731b1fd211282/research/burnside-5/notes/PLANE.md). Their marking argument needs only the stability just assumed. For a nontrivial simple module of any two-generator exponent-five group with generating pair $(a_0,b_0)$ the group image is infinite. At least one of the nine norms in S50 has infinite rank. Otherwise, in the endomorphism algebra modulo maps of finite rank, the dimension bound 282 makes the group image finite. The finite-rank lifting argument below gives a contradiction.

If $N_{b_0}$ has infinite rank and $N_{a_0}$ has finite rank, pull back to $B$ with $(x,y)$ sent to $(a_0^i,b_0^j)$ for nonzero $i,j$. Stability makes every $N_{a_0^i b_0^j}$ of finite rank, contradicting the same nine-norm bound, which requires only the first pure norm. Swapping generators handles the opposite case. If both pure ranks are finite, an infinite-rank mixed norm gives a new generating pair $a_0,a_0^i b_0^j$ with unequal rank status. Thus both pure ranks are infinite.

This conclusion extends to **any** representation of a two-generator exponent-five group $G$ having infinite image. Let $L_G$ be its finite residual and $I=\ker(k[G]\to k[G/L_G])$. The subgroup $L_G$ is finitely generated by finite index and has no nontrivial finite quotient by the normal core argument. It is perfect, since its abelianization is finite. Thus $I$ is finitely generated on the left and $I^2=I$, by telescoping the differences $l-1$ and using $l\mapsto l-1\pmod{I^2}$. For either marked generator $z$, we have $I\subseteq (N_z)$ as a two-sided ideal. Otherwise the nonzero image of $I$ modulo $(N_z)$ has a simple quotient on which $I$ acts nontrivially by idempotence, contradicting the pure-rank conclusion. Finite rank of $N_z$ in any representation would therefore make every $l-1$ for $l\in L_G$ of finite rank, forcing finite image.

For the finite-rank lifting used twice above, let $G_0$ be a finite-index kernel of the action modulo finite-rank maps. Take the sum $V$ of the images of $g-1$ over a finite generating set of $G_0$. This is finite-dimensional, $G_0$-invariant, and the action on the quotient by $V$ is trivial. The subgroup acting trivially on $V$ also has finite index because $k$ is finite. Its image embeds additively by subtraction of the identity into the maps from the quotient to $V$. This image is finite by finite generation and exponent five.

Now apply [S54](https://github.com/agalatan/math-lean/blob/1cf781d16f97d385ddbf982f509731b1fd211282/research/burnside-5/notes/RIGHTFACTOR.md#s54-infinite-adjacent-image-on-the-shear-norm). Under infinitude of $B$ it supplies a simple $\Gamma$-module with infinite $H$-image on its $s$-norm image. Hence the $J$-image there is infinite. Restrict to $KE$ using fact 1. On at least one simple summand $M$ the $J$-image on $W=N_s M$ is infinite, since the decomposition is finite and $J\le KE$. Thus $\langle h,p\rangle$ has infinite image there too. The preceding pure-rank conclusion on $J$ gives infinite ranks of both $N_y$ and $N_h$ on $W$. This case already allows $c=h$.

### Selecting the second plane

In both cases $N_y$ has infinite rank on $W$ and $\langle h,p\rangle$ has infinite image there. If all five listed norms had finite rank on $W$, then $N_p$ would also have finite rank by conjugacy via $y$. Apply the [six-norm bound, mask 15](Gaps.md) to $h,p$ modulo finite-rank maps. The generated algebra has dimension at most 338. The finite-rank lifting argument again contradicts infinite image. Thus some $N_c$ has infinite rank on $W$. This is precisely the infinite rank of $X$ on $M$.

## From joint nonvanishing to the inverse test

[Compression.lean](Compression.lean) contains the abstract ring statements `Paired.compress` and `Paired.plane`. In their application below the set of allowable elements is the group basis $K$ inside $R$.

Here only nonvanishing on a common simple module is needed. Fix $0\ne v\in YM$ and $w$ with $Xw\ne0$. Simplicity gives $b_0,a_0\in R$ with $b_0 v=w$ and $Y a_0 Xw=v$. For $Z=b_0 Y a_0$ we have $Y a_0 X b_0 v=v$. Hence $1-ZX$ has no left inverse by cyclic interchange of factors. We use the elementary identity that a left inverse $q$ of $1-AB$ gives the left inverse $1+BqA$ of $1-BA$.

The ideal $RYR$ is spanned over $k$ by $uYv^*$ for $u,v\in K$, since $E$ can be absorbed on each side of its norm. Replace $Z$ by
$$
 Z_0=Z+Z^*-Z^*XZ.
$$
This is self-adjoint in the same ideal. The identity
$$
  1-Z_0 X=(1-Z^*X)(1-ZX)
$$
preserves the failure of left inversion.

Choose an expression for $Z_0$ and average it with its adjoint. Replace each $uYv^*$ by $(u-1)Y(v-1)^*$. This preserves the product with $X$ on both sides by $XY=YX=0$. Whenever $X(B_0-A_0)X=0$ we have
$$
 (1-B_0 X)(1+(B_0-A_0)X)=1-A_0 X,
 \qquad ((B_0-A_0)X)^2=0 .
$$
Thus the replacement preserves the test. For $P(r)=rYr^*$ use polarization
$$
 (u-1)Y(v-1)^*+(v-1)Y(u-1)^*=P(u-1)+P(v-1)-P(u-v).
$$
All scalars can be realized by repetition over the prime field. This gives a failing list of terms $P(f_i)$ using differences only.

Take a shortest failing list for this $X$ and write its sum as $D+fYf^*$. Then $1-DX$ has a left inverse. Cyclic interchange gives a left inverse of $U=1-XD$ and the adjoint gives a right inverse. They coincide. With $X^2=0$,
$$
 X'=U^{-1}XU=U^{-1}X=X(1-DX)^{-1}=(X')^* .
$$
Consequently
$$
 1-(D+fYf^*)X=(1-fYf^* X')(1-DX).
$$
Cyclic interchange gives failure of left inversion for $1-Z_1Y$ with $Z_1=f^*X'f$.

For arbitrary $Z_1\in R$ and $d=T_E(\pi(Z_1))$ we have
$$
 Y Z_1 Y=dY .
$$
Indeed $Z_1Y=\pi(Z_1)Y$ and one can move each term of $Y$ through $\pi(Z_1)$ by conjugation. If $q(1-d)=1$ in $A$, then $qY(1-Z_1Y)=Y$, so $1+Z_1qY$ left-inverts $1-Z_1Y$. Conversely a left inverse of $1-Z_1Y$ gives one, say $r$, of $1-YZ_1$. Right multiplication by $Y$ yields $r(1-d)Y=Y$, hence $\pi(r)(1-d)=1$ because $d$ is $E$-fixed and $a\mapsto aY$ is injective on $A$. Also $Z_1=Z_1^*$ here implies $dY=Yd^*=d^*Y$, so $d=d^*$. This proves the asserted obstruction. In the finite case $K=1$, so $X=0$ and $d=0$ for every allowed choice.

## Support and symmetry

The expression $Y f^*X'fY$ only sees the products $XgY$ for the individual $g$ in $f$. Indeed $X'=U^{-1}X=X(1-DX)^{-1}$. The double coset $FgE$ determines $XgY$, which vanishes if $F\cap gEg^{-1}$ is nontrivial by the multiplicity formula. On $K$ the double coset equivalence is $g\sim c^i s^j g s^{-j}$. Thus the final input can be studied on orbits of size 25, dropping components giving zero. If both terms of a difference belong to the same orbit, that difference gives zero.

The trace $d$ is constant on full $E$-orbits and zero on shorter ones. As in PR 130, $d^5$ also gives a failure since $1-d^5=(1-d)^5$. Every positive power of $d^5$ has coefficient sum zero in every conjugacy class of $K$. This follows by cyclic rotation of five-tuples in the expansion of $(d^m)^5$ and the zero augmentation of $d^m$. No preservation of the displayed compressed form under fifth powers or of the extra scaling and reflection symmetries is asserted.

## What the ring identities alone cannot remove

A finite-dimensional example separates the two restrictions of setting $U=1$ and using only one group element for $f$. This tests just the abstract ring identities. It does not model the Burnside group or its two norms.

Let $V=k^5$ with basis $e_0,\ldots,e_4$. Equip $V\oplus V^*$ with the symmetric pairing $\langle (v,\phi),(w,\psi)\rangle=\phi(w)+\psi(v)$ and take adjoints for $*$. Write $x_0=(e_0,0)$ and $Xz=\langle x_0,z\rangle x_0$. Let $Y(v,\phi)=(0,Qv)$, where the symmetric matrix $Q$ has entry one for distinct indices in $\{1,2,3,4\}$ and zero elsewhere. Both operators are self-adjoint, and $X^2=Y^2=XY=YX=0$. Let $g$ cycle the basis of $V$ and act by the inverse dual on $V^*$. Then $g^5=1$ and $g^*=g^{-1}$.

Put $Z_f=fYf^*$. Since $X$ has rank one, $XZ_fX=q_f X$ for $q_f=\langle f^*x_0,Y f^*x_0\rangle$, and $1-Z_f X$ is singular exactly when $q_f=1$. For any power of $g$ we have $q_f=0$. For a difference of two powers we have $q_f\in\{0,-2\}$. Thus $U=1$ never suffices. Yet for $f=g^{-1}-g^{-2}$ we have $q_f=-2$, so $1-2Z_f X$ is singular over $k$. Finally for every $D$ with $U=1-XD$ invertible, $U^{-1}XU$ is a scalar multiple of $X$ because $U$ preserves the line $k x_0$ and $XU=X$. A single power of $g$ still cannot work. Additional group-specific information would be needed to justify either simplification this way.

The module argument and the application to group algebras are paper arguments. They use the existing finite residual bound, sixth Engel input, S54 and the indicated exact algebra computations. This is a reduction of the ordinary problem, with no witness in the ordinary group.
