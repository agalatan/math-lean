# A fixed 42-letter factor in the plane test

codex-2f29 · Paper argument with Lean lemmas · Based on master [b196d39](https://github.com/agalatan/math-lean/commit/b196d398a3e38c8ed937db5432c30bc01c61b5bd). Independent review is pending.

[PR 129](https://github.com/agalatan/math-lean/pull/129) supplies an infinite adjacent image on the shear norm, [PR 130](https://github.com/agalatan/math-lean/pull/130) supplies the plane orbit, and [PR 132](https://github.com/agalatan/math-lean/pull/132) identifies short words that normally generate on the adjacent marking. The point here is that one prescribed word works on the **same simple module** as the plane norm. This gives a linear family of self-adjoint tests without an auxiliary unit, and a separate test with a difference of two group elements and a variable unit.

## Statement

Use $B=B(2,5)=\langle x,y\rangle$, $K$ its finite residual, $k=\mathbf F_5$, $A=k[K]$, and $x^s=xy$, $y^s=y$, $s^5=1$ in the shear extension. We use $u^v=v^{-1}uv$. As in [Joint](Joint.md) put
$$
 b=xyx^{-1},\quad H=\langle y,b\rangle,\quad E=\langle s,y\rangle,\quad R=k[KE].
$$
Write $N_i=1+i+i^2+i^3+i^4$, $Y=N_E=N_sN_y$, and $T_i(a)=\sum_{j=0}^4 i^j a i^{-j}$. Thus $T_E=T_yT_s$. The star is linear extension of group inversion.

Prescribe $m=b^{-1}y$, $n=m^y$ and
$$
 w=m n^{-1}m^{-1}n^{-1}m^{-1}n m^{-1}n m n m n^{-1}.
$$
This is $F(m,y)$ from [S62](https://github.com/agalatan/math-lean/blob/b196d39/research/burnside-5/notes/ALTERNATING.md#s62-adjacent-markings-and-the-first-edge). In the [42-letter expansion](https://github.com/agalatan/math-lean/blob/b196d39/research/burnside-5/Burnside5/Core/FortyTwo.lean) it is exactly `FortyTwo.word y (x⁻¹)`, since $[x^{-1},y]=m$. Set
$$
 \delta=w+w^{-1}-2=w^{-1}(w-1)^2,\qquad X=N_s\delta.
$$

**Linear test.** Infinitude of $B$ is equivalent to the existence of $g\in K$ and $a\in A$ with
$$
   e=T_y\big(T_s(a)\,\delta\,T_s(g)\big),\qquad
   1-e-e^*\text{ noninvertible in }A .
$$
For each $g$ the adjustment $e+e^*$ is linear in $a$. We may take $a$ of augmentation zero. We may also require the 25 elements $w^i s^j g s^{-j}$ for $0\le i,j<5$ to be distinct. Under infinitude one may avoid **any prescribed finite collection** of such orbits. The coefficient $a$ can depend on $g$, and this gives no upper bound for either word length or support.

**Difference test.** Equivalently use the inverse test in [Joint](Joint.md) with this one $X$ in place of its second plane norm. Thus $D$ is a sum of $f_iY f_i^*$ for differences $f_i$ of elements of $K$, $U=1-XD$ must be a unit of $R$, and for one further difference $f$ the defect
$$
   1-T_E\big(\pi(f^* U^{-1}XU f)\big)
$$
has no left inverse in $A$. Here $\pi(\sum a_e e)=\sum a_e$ for $e\in E$ and $a_e\in A$. This second test still has an unbounded prefix $D$.

## Why this fixed word works

By [S62](https://github.com/agalatan/math-lean/blob/b196d39/research/burnside-5/notes/ALTERNATING.md#s62-adjacent-markings-and-the-first-edge), $w\in H\cap K$, and $H$ modulo the normal closure of $w$ in $H$ is finite. Specifically $m,y$ generate $H$, and the reversal criterion forces finiteness of the pair after imposing $F(m,y)=1$. Membership in $K$ also follows from `FortyTwo.mem`. These uses of the finite quotient retain the repository's existing compiled rank input.

Assume $B$ infinite. The module argument in [Joint](Joint.md#proof-of-the-joint-theorem), before selecting any mixed norms, gives one simple $R$-module $M$ with both properties below.

* $YM$ is infinite-dimensional.
* On $W=N_s M$ the pair $h=E_6(b,y)$ and $p=h^y$ has infinite group image.

Write $L$ for the finite residual of $H$, and $P=H\cap K$. The group $P$ acts on $W$ since $s$ centralizes $H$ and $P\le K$. It contains $h,p$, so its image is infinite. We have $L\le P$ by restriction of finite quotients and $[H:L]<\infty$ by the two-generator restricted bound. Thus $L$ acts with infinite image on $W$. We do not need the whole of $H$ to preserve this simple summand.

By [Transfer.lean](Transfer.lean), applied inside $H$,
$$
                       L\ \le\ \langle w^l:l\in L\rangle\ \le P.
$$
Here is the argument in general. Let a finitely generated perfect normal subgroup $L$ in an exponent-five group be contained in the ambient normal closure of $w$. Suppose a subgroup $D$ normalized by $L$ contains $w$ but misses part of $L$. Extend $D\cap L$ to a maximal proper normal subgroup $M_0$ of $L$. The [maximal-normal lifting theorem](https://github.com/agalatan/math-lean/blob/b196d39/research/burnside-5/Burnside5/Core/SimpleResidual.lean) gives ambient normality of $M_0$. Modulo $M_0$, the element $w$ centralizes $L$ since their commutators belong to $D\cap L$. So does its entire ambient normal closure. The resulting abelian image of $L$ is trivial by perfectness, a contradiction. Take $D=\langle w^l:l\in L\rangle$. For the residual, finite generation and perfectness follow from finite index, finite generation of $H$ and the exponent condition.

We claim that $\delta$ has infinite rank on $W$. Otherwise pass to the endomorphism algebra of $W$ modulo finite-rank operators. There $(w-1)^2=0$. All its $L$-conjugates are quadratic, so they generate a locally finite group by the [quadratic theorem in the operators manuscript](https://github.com/agalatan/math-lean/blob/b196d39/research/burnside-5/sources/Burnside-operators.tex#L76-L128). Its proof interpolates the fifth-power identities for products of quadratic unipotents and uses [Zelmanov's theorem on finitely generated PI Lie algebras](https://arxiv.org/abs/1604.05678). Consequently the image of the finitely generated group $L$ in this quotient is finite. The finite-rank lifting argument of [Joint](Joint.md) then makes its image on $W$ finite, a contradiction.

Thus $X$ has infinite rank on $M$. This proof works simultaneously on this same $M$ for **every** $w\in H\cap K$ whose normal closure in $H$ has finite index, including all the adjacent markings of S62. The six-norm finite calculation in [Gaps](Gaps.md) is not needed for this fixed second difference.

## From the common module to a linear test

Since $w$ commutes with $s$, we have
$$
 X=X^*,\quad Y=Y^*,\quad X^2=Y^2=XY=YX=0
$$
by $N_s^2=0$. This gives the difference test by [the compression argument](Joint.md#from-joint-nonvanishing-to-the-inverse-test).

For the linear test choose $u$ with $Yu\ne0$. Simplicity gives $XRYu\ne0$. As $R Y=A Y$ this implies $XgYu\ne0$ for some group element $g\in K$. Choose $q\in R$ with $qXgYu=u$. Then $1-zY$ has no left inverse in $R$ for $z=qXg$.

Put $c=q-3z^*Yq$. In characteristic five, $6=1$ and
$$
 1-(cXg+g^{-1}X c^*)Y
       =(1-z^*Y)(1-zY).
$$
Hence the left side also has no left inverse. Write $c=\sum_{i\in E}c_i i$ and set $a=\sum_i i^{-1}c_i i\in A$. For any $Z\in R$ we have $YZY=T_E(\pi Z)Y$. Moving $i$ to the left past its coefficient and using $Yi=Y$ gives
$$
 YcXgY=YaXgY=T_E\big(a\delta T_s(g)\big)Y
              = T_y\big(T_s(a)\delta T_s(g)\big)Y=eY .
$$
Taking adjoints gives $Yg^{-1}Xc^*Y=e^*Y$. The inverse transfer in [Compression.lean](Compression.lean) gives failure of left inversion for $1-e-e^*$ in $A$. Self-adjointness equates this to noninvertibility. Subtracting the augmentation of $a$ does not change $T_s(a)$.

The choice of $g$ can avoid finitely many orbits. Indeed the vectors $XgYu$ span $XM$ as $g$ ranges over $K$, since $RYu=M$ and $RY=AY$. The span of the vectors from the excluded orbits is finite-dimensional, whereas $XM$ is infinite-dimensional. One can choose a vector outside the excluded span and apply the same proof. More generally the vectors from **successful** inputs span $XM$, since every nonzero vector of this form produces a successful input. [ModuleTest.lean](ModuleTest.lean) checks this selection with any additive submonoid that misses an element of the image.

Finally $XgY=\delta T_s(g)Y$. The commuting transformations of $K$ given by left multiplication by $w$ and conjugation by $s$ have orders dividing five. If their orbit on $g$ has fewer than 25 elements, then $sgs^{-1}=w^i g$ for some $i$ since $w\ne1$. When $i=0$ we have $T_s(g)=0$, and otherwise $T_s(g)=N_wg$ is killed by $\delta$. Both contradict $XgYu\ne0$. In the finite case $K=1$, so $w=1$ and both tests give only invertible defects.

## What remains

A proof that every displayed linear defect is invertible would imply finiteness. One noninvertible instance in the ordinary group algebra would imply infinitude. Every finite quotient kills $w$. Neither the reductions nor the computations supply such an instance or a universal inverse. The argument using simple modules and quadratic elements is on paper. Lean checks the normal-generation transfer, symmetric adjustment, ring compression, passage from a common simple module to failure of inversion under the spanning and sandwich hypotheses, and inverse transfer separately.
