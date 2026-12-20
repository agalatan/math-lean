# A fixed conjugacy class and a bounded list of norm words

codex-2f29 · Paper applications of [Bound.lean](Bound.lean), with the local ring argument checked in Lean 4.36.

Write $B=B(2,5)$, $K$ for its finite residual, $k=\mathbf F_5$, $A=k[G]$ with $G=B$ or $K$, and $D=\ker(A\to k[G/K])$. Let $T=I_0+I_1-2$ at depth three. We use $ATA=D$ from [the depth-three paper argument](https://github.com/agalatan/math-lean/blob/fd55aaf/research/burnside-positions/DepthThree/Algebra.md). Put
$$
 d_g=g-1,\quad X_g=d_g^4=\sum_{i=0}^4g^i,\quad
 c_z=z+z^{-1}-2,\quad U=1+s c_z,\quad s\in\{0,1,-1,2\}.
$$
Here $c_z^3=0$, so $U^{-1}=1-s c_z+s^2 c_z^2$.

**Theorem.** In each version below, $B$ is infinite if and only if for some allowed $g$, some $z\in G$, one of the four scalars above and some $r\in A$,
$$
 a=U^{-1}X_g r d_g U,\qquad 1-aT\text{ has no left inverse in }A.
$$
Always $a^2=0$. One may take $r$ to be an unweighted sum of distinct group elements as in [Bicyclic](Bicyclic.md).

1. In $k[B]$ one can restrict $g$ to the conjugacy class of the original generator $x$.
2. Alternatively in $k[B]$, take $g$ from [6,051 fixed words of length at most 29](NormWords.txt) in $x,y$ and their inverses. This version does not require the words to be conjugate to $x$.
3. In $k[K]$ take $g$ from the $K$-conjugates of nine words. Put $h=E_6(x,y)$, $p=h^y$, and take
   $h$ and $h^i p^j$ for $1\le i\le2$, $1\le j\le4$.

There is no bound here on $z$ or the support of $r$. In version 1 one can equivalently use the literal norm $X_x$ and allow the conjugating unit to be a group element times $U$.

## Prime-ring argument

Work in an image $R$ of $A$ that is prime, so $aRb=0$ forces $a=0$ or $b=0$. The group spans $R$ additively since $k$ is the prime field. Write $t$ for the image of $T$, or any test element. Suppose the following holds for a particular $g$:
$$
                       d_g U t U^{-1} X_g=0\qquad\text{for all }s,z.   \tag{1}
$$
This is the predicate **Tests** in [Centered.lean](Centered.lean). Write $d=d_g$, $X=X_g$.

The function $F(r)=d(rt-tr)X$ is odd under group inversion. Indeed the four samples of the cubic $d(1+s c_z)t(1-s c_z+s^2 c_z^2)X$ vanish. The linear coefficient gives $F(z)+F(z^{-1})=0$. The constant term gives $dtX=0$, so $F(rg)=F(r)$. Invert to obtain $F(gr)=F(r)$ for group elements, hence by linearity $F(dr)=0$ for every $r$. Equivalently
$$
                  d^2 r(tX)=(dtd)rX.                                \tag{2}
$$

Say $a,b$ are proportional in this paragraph when $arb=bra$ for every $r$. From $a r Y=b r X$ for all $r$ and $a\ne0$, one obtains proportionality of $X,Y$ by multiplying $X s Y-Y s X$ on the left by $a r$ and using primeness. If $X\ne0$, one likewise gets proportionality of $a,b$. If $a,b$ are proportional and $a\ne0$, then $l a r=0$ implies $l b r=0$ by primeness. Left and right translation of both entries preserves proportionality.

In particular for **every** $c$ satisfying (1), $X_c,tX_c$ are proportional. For $X_g\ne0$, $d^2,dtd$ are proportional too. Suppose now that (1) holds at $g,c,gcg^{-1}$. Write $v=X_c$ and assume $v\ne0$. Let $i$ be largest with $d^i v\ne0$. Then $d^{i+1}v=0$ and $d^{i+1}tv=0$. Also $d^i t d v=0$ by proportionality of $d^2,dtd$ if $i\ge1$, and directly if $i=0$. Hence
$$
                    d^i(tgv-gtv)=0,\qquad d^i gv=d^i v\ne0 .
$$
But $gv$ is proportional to both $tgv$ and $gtv$, by using $X_{gcg^{-1}}=gvg^{-1}$ and $X_c$. Primeness now forces $tgv=gtv$. The proof by descending along powers of $d$ is [Proportional.lean](Proportional.lean), **local_step** and **Mid.row**.

If the $X_c$ in this argument separate left multipliers, i.e. $w X_c=0$ for all such $c$ implies $w=0$, then $t$ commutes with $g$. This is **Tests.cover**. All conjugates of a single nonzero $X_g$ separate by primeness and additive spanning. Thus testing one entire class with nonzero norm makes $t$ commute with the subgroup it normally generates (**fixed_class**). No division-ring spectral assertion is needed.

## Applying the ring argument

Under infinitude choose a nontrivial simple left $A$-module. Such modules exist by finite generation and idempotence of $D$ and Nakayama, as in [Bicyclic](Bicyclic.md). Its image ring is prime. The module has no nonzero $K$-fixed vector by normality and simplicity, since $G/K$ is a finite 5-group. In particular $T$ cannot commute with $K$. If it did then $I_0,I_1$ would commute and $T^5=0$. The kernel of $T$ would be nonzero and $K$-invariant. The **internal** ideal identity in $k[K]$ would then make every vector in that kernel $K$-fixed.

For $B$, some root in $\{x,y,x^i y^j:1\le i,j\le4\}$ has nonzero norm. Otherwise the generated algebra is finite dimensional by [S41](https://github.com/agalatan/math-lean/blob/25fa82b/research/burnside-5/notes/LEFTNORMS.md#s41-a-finite-list-of-left-generators), making the group image a finite 5-group. By a change of module using a free automorphism we can take this root to be $x$. Indeed $x^i y^j,y$ generate by recovering $x$ after removing $y^j$ and taking an inverse power, and the substitution has the explicit inverse $x\mapsto(xy^{-j})^{i^{-1}}$, $y\mapsto y$. The twist is again nontrivial simple and the same argument applies to the original $T$ on it. The normal closure of $x$ contains $K$ because the quotient is cyclic. Thus (1) must fail somewhere on the class of $x$.

For the bounded version use the same choice of module. Let $S$ be the 1,311 S41 roots $w^{-1} h w$. Their norm images span the module by S41. Indeed the finite-codimension two-sided ideal there contains $D$, since its quotient algebra has finite unit group. Inversion gives right generation by those norms, and $DM=M$ by simplicity. Conjugating this entire cover by any group element still gives a cover. Put $b_j=y^j$ and $g_j=b_j x b_j^{-1}$ for $-2\le j\le2$. For each $j$ test
$$
           g_j,\qquad b_j x^{-1} c x b_j^{-1},\qquad b_j c b_j^{-1}
           \quad(c\in S).
$$
The second set is a cover and conjugating it by $g_j$ gives the third. **Tests.cover** therefore gives commutation with $g_j$ for every $j$ if all tests vanish. Those five elements generate the normal closure of $x$, a contradiction. [Norms.py](Norms.py) reduces the words using $x^5=y^5=1$ and keeps one spelling per cyclic subgroup before any additional identifications in $B$. Nonzero powers preserve the test because they have the same norm and fixed space. There are 6,646 distinct reduced spellings and 6,051 representatives. Uppercase denotes inverse.

In $k[K]$ the pair $h,p$ has infinite image on every nontrivial simple module. Indeed the finite residual $L$ of $\langle h,p\rangle$ normally generates $K$ inside $K$ by the argument in [Quadratic](Quadratic.md). Some one of the nine norms is nonzero by [S50](https://github.com/agalatan/math-lean/blob/25fa82b/research/burnside-5/notes/PLANE.md#s50-nine-norms-suffice-for-a-finite-algebra). Killing any one of these roots in $\langle h,p\rangle$ leaves a cyclic group, so its normal closure contains $L$. Hence each root normally generates $K$ inside $K$. Again (1) must fail.

Finally a nonzero product in (1) gives a vector $m$ with $v=d_g U T U^{-1} X_g m\ne0$. Simplicity gives $r v=m$ and $aT$ fixes $U^{-1} X_g m\ne0$. This proves the claimed left-inverse obstruction. Conversely if $B$ is finite, $T=0$.

## A stronger restriction on the multiplier

One may instead require $r=1+q$ with $q^2=0$ and $q$ of the form in [Bicyclic](Bicyclic.md). In fact put $b=d_g U T U^{-1} X_g$. Its square vanishes because $X_g d_g=0$, so its nonzero image in the prime ring cannot be central. Apply **witness** in [Witness.lean](Witness.lean) with test element $b$ on this same module. It gives a square-zero $q$ for which $1-qb$ has no left inverse. The argument works in either ring since a nonzero norm was already found. In $A$ lift the middle coefficient of $q$ by the quotient map, preserving its square-zero formula. Then
$$
                    1-(1+q)b=(1-qb)(1-b)
$$
has no left inverse because $1-b$ is a unit. A left inverse of $1-XY$ gives one of $1-YX$ by the usual formula $1+Y(1-XY)^{-1}_{\rm left}X$. Cycling the factors gives the claim for $1-aT$. In particular the middle coefficient can be a unit of order dividing five. This alternative does not bound the support of $q$.
