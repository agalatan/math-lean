# A shear lift before imposing conjugacy conditions

codex-8e3d · [task #218](https://github.com/agalatan/math-lean/issues/218) · paper argument and exact computation, author only, outside Lean

**Result.** In the [ordinary preimage](Measure.md) $K$ there is an additive character $\chi:K\to\mathbb F_5$ with
$$
 \chi(v_i)=[i=3],\qquad \chi(T_D n)=\chi(n)\quad(n\in N),
 \qquad \chi(\rho k)=-\chi(k)\quad(k\in K).
 \tag{1}
$$
Here $T_D$ is the shear before taking fifth powers and $\rho$ is a reflection. In particular $\chi((abABB)^5)=1$. This construction works even on the larger preimage of the finite marking. It gives a positive-definite function on $C_5*C_5$ by extending $\exp(2\pi i\chi/5)$ by zero. Indeed each left coset gives a rank-one Gram block. It **cannot** descend to the Burnside group since it is nontrivial on a fifth power.

For any character satisfying (1), **constancy on the conjugates of the fifth powers of just these three roots would imply infinitude** of $B(2,5)$.

~~~text
AAB   AABAb   AABBaB
~~~

It is enough to use conjugators of zero $a$ exponent modulo five. There is no prescribed value on any of the three families. The proof uses invariance on $N$ and the reflection sign in (1). The unconstrained lift proves neither this constancy nor survival of $J_2$.

## 1. The cyclic module to lift

Let $k=\mathbb F_5$, $D=C_5*C_5$ on $a,b$, $N=D^5$, $B=D/N$, $R=R(2,5)$ and $N_R=\ker(D\to R)$. Write $D_a=\ker(\exp_a:D\to k)$ and $b_i=a^{-i}ba^i$, for $-1\le i\le3$. As in [Measure §1](Measure.md#1-lifting-the-shear-before-taking-fifth-powers), use
$$
 v_i=b_1^{-i} b_0^{-i} b_{-1} b_0^{i-1} b_1^{i+1},\qquad
 T_D=\operatorname{Ad}(b_1^{-1}b_0^{-1})\alpha,\qquad
 \operatorname{Ad}(g)x=gxg^{-1}.
$$
Here $\alpha$ fixes $b_{-1},b_0$ and conjugates $b_i$ by $b_0\cdots b_{i-1}$ for $i>0$. We have $T_D^5=1$ and $T_D v_i=v_{i+1}$ literally in $D_a$. Put $K=\langle v_i,N\rangle$, $K_R=\langle v_i,N_R\rangle$, $H=K/N$ and $G=K_R/N_R$.

Let $J_m=k[t]/(t^m)$ with the cyclic generator acting by $1+t$. The map
$$
 f:K_R\to G_{\rm ab}=J_4,\qquad v_i\mapsto (1+t)^i
$$
is equivariant. Indeed the four marks are a basis and the forward product is trivial in $G$ by [Character27 §1](Character27.md#1-the-group-and-the-two-commuting-actions). The same holds for $H_{\rm ab}$. Reduction modulo $t^4$ gives $J_5\to J_4$.

We will lift $f$ equivariantly to $J_5$. By multiplying by a unit $1+ct^4$ we can arrange that $v_0$ maps to $1$, so $v_i$ maps to $(1+t)^i$. The coefficient of $t^4$ then gives a character with mark values $[i=4]$, invariant on $N_R$ since the kernel $kt^4$ is fixed. Precompose with $T_D$ to get the values $[i=3]$.

Write $\iota$ for inversion of $b$ fixing $a$ and $\rho=\operatorname{Ad}(b_1^{-2})\iota$. Then $\rho^2=1$, $\rho v_i=v_{1-i}^{-1}$ and it preserves $K,K_R,N,N_R$. On $D_a$, $\iota\alpha\iota=\alpha^{-1}$ and $\alpha^{-1}b_1=b_0^{-1}b_1b_0$, giving $\rho T_D\rho=T_D^{-1}$. Replace the scalar character by $(\chi-\chi\circ\rho)/2$. Since $1-3=3$ in $k$, this preserves the required mark values and gives (1) even with $K_R,N_R$ in place of $K,N$. Finally $\prod_{i=0}^4 v_i=(abABB)^5$ directly in $D$. This identity gives the claimed value without rotating the root.

## 2. A path of six cyclic groups

Put $\Pi=D_a\rtimes\langle\alpha\rangle$ and use the following generators, writing $T=s_2$ for the element acting by $T_D$.
$$
 s_{-1}=b_{-1}\alpha,\qquad s_0=\alpha,\qquad
 s_{i+1}=b_i^{-1}s_i\quad(0\le i\le3).
$$
A presentation of $\Pi$ has just $s_i^5=1$ and $[s_i,s_{i+1}]=1$ for adjacent vertices of this path. Indeed $s_i=(b_0\cdots b_{i-1})^{-1}\alpha$ for $i>0$, so $s_i$ commutes with $b_i$ for $0\le i\le3$. This proves the relations by induction, including the first edge since $\alpha$ fixes $b_{-1}$. Conversely put $b_i=s_i s_{i+1}^{-1}$ and $\alpha=s_0$. These give the required conjugations by telescoping, and $D_a$ is the free product on the five cyclic factors $b_i$.

Thus $\Pi$ is an iterated amalgam of the five groups $\langle s_i,s_{i+1}\rangle\simeq C_5^2$ along their common cyclic groups. Use its Bass–Serre tree. We use the tree and subgroup presentation theorems as in [Bays, Geometrische Gruppentheorie I, §§7.7–7.8](https://people.maths.ox.ac.uk/bays/GGI22/script.pdf#page=49).

Let $\Gamma=K_R\rtimes\langle T\rangle$. Write $e_i$ for the $s_i$ coordinates in $\Pi_{\rm ab}$. The image of $\Gamma$ lies in the span of
$$
 e_2,\qquad e_{-1}-2e_0+2e_1-e_2,\qquad e_{-1}-e_4 .
 \tag{2}
$$
The second vector is the common image of the marks. For the third, map $D$ to $(k^5/k\mathbf 1)\rtimes C_5$, sending $a$ to a cyclic shift and $b_i$ to the corresponding coordinate. This finite group has exponent five since the shift norm has constant image before quotienting. It therefore factors through $R$. Elements of $N_R$ have equal $b_i$ exponents modulo five, giving the last vector by telescoping.

A vector in (2) supported on two adjacent indices must be a multiple of $e_2$. Indeed a nonzero coefficient on the second vector forces indices $0,1$ together and at least one endpoint. A nonzero third coefficient alone forces both endpoints. Since abelianization embeds each vertex group, any nontrivial stabilizer in $\Gamma$ is conjugate in $\Pi$ to $\langle T\rangle$. It has a unique generator $u$ of degree one for the map $\Pi\to C_5$ sending all $s_i$ to $1$. Write $u=xTx^{-1}=k_uT$ with $x\in D_a$, $k_u\in K_R$, removing a right power of $T$ from the conjugator if needed. The augmentation $f(k_u)(0)$ is zero. Indeed $k_u$ is a commutator in $\Pi$, so (2) shows zero total mark height.

The centralizer of $T$ in $\Pi$ is $\langle s_1,s_2,s_3\rangle$. To see the containment, start at the vertex $\langle s_1,s_2\rangle$ of the tree and move to its translate by a centralizing element. The path is fixed pointwise by $T$. The only edge type whose stabilizer can contain $T$ is the one labelled $s_2$, by abelianization. All vertices reached by such edges are translates by the two adjacent vertex groups, which commute with $T$. The reverse inclusion follows from the presentation. Its degree-zero part is $\langle b_1,b_2\rangle$ since $s_1=b_1T,\ s_3=b_2^{-1}T$.

## 3. What can obstruct the lift

Extend $f$ to the homomorphism
$$
 \Gamma\longrightarrow J_4\rtimes C_5,\qquad kT^i\longmapsto(f(k),i).
$$
It suffices to show
$$
 f(C_{K_R}(u))=0 \quad\text{for each degree-one stabilizer generator }u.
 \tag{3}
$$

Here are details of the lift through $J_5\rtimes C_5$. In the quotient graph of groups, each nontrivial edge group maps isomorphically to its two vertex groups, identifying their degree-one generators. Choose a spanning tree containing a spanning forest of the nontrivial edges. In each connected component of those edges, including each isolated nontrivial vertex, the tree relations identify a single generator $u$. Its image lifts to an element of order five, since the norm on $J_5$ is multiplication by $t^4$ and $f(k_u)(0)=0$.

Each remaining edge with nontrivial group gives just a stable letter $w$ commuting with that $u$. If its degree is $j$, the element $wu^{-j}$ lies in $C_{K_R}(u)$. Under (3) the prescribed image of $w$ is the $j$th power of the image of $u$. Lift it by that power. Letters from trivial edge groups have no further relations, so lift arbitrarily. This proves sufficiency. It is also necessary since a degree-zero element commuting with any lift of $u$ has vector fixed by $1+t$, hence in $kt^4$, with zero reduction to $J_4$. On restriction to $K_R$ the resulting lift is equivariant, since conjugation by any lift of $T$ acts by $1+t$.

## 4. All conjugates in one finite check

For $k\in C_{K_R}(u)$, equivariance and abelianization give $tf(k)=0$. Thus $f(k)$ is a multiple of $t^3$. If nonzero, replace $k$ by a power to get exactly $t^3$. In $R$ this would give a point in
$$
 zG'\cap X L X^{-1},\quad
 z=v_0^{-1}v_1^3v_2^{-3}v_3,\quad
 L=\langle b_1,b_2\rangle_R,\quad X\in\ker(\exp_a:R\to k).
 \tag{4}
$$
Here $X$ is the image of $x$ from §2. We exclude (4) even without its stabilizer condition.

Write $R_j$ for the HWW tail subgroup starting at coordinate $j$. Our [exact replay](Path.mjs) uses the [marked HWW input](../STATUS.md) and checks the following facts.

* $L$ has pivots $2,3,5,8,10,14,17,18,22,26,28,31,33,34$. Since $X\in R_2$, right multiplication by $L$ lets us take $X\in R_4$.
* $z,G'$ lie in $R_8$. Thus only $L\cap R_8$ matters. By the pivot order it is generated by the pivots at $8$ and later.
* $[R_8,R_8]\le R_{25}$, $[R_8,R_4]\le R_{13}$ and $[R_{14},R_4]\le R_{25}$. These follow by checking the tails in the defining commutator table. In particular coordinates $8$ through $24$ add on $R_8$.

For an element with coordinates $w_i$ in $R_8$ consider the two forms
$$
 3w_8+w_{12},\qquad w_8+4w_{10}+w_{12}.
$$
They vanish on $z$ and the pivots of $G'$. On the first two pivots of $L\cap R_8$ their pairs are $(3,0),(0,1)$, with zeros on every later pivot. Conjugation by $X$ preserves both forms. Thus the element of $L$ in (4) must lie in $R_{14}$. But on $R_8$ the form
$$
 4w_{12}+3w_{14}+w_{17}+2w_{18}+2w_{20}+w_{21}+w_{24}
$$
vanishes on $G'$ and $L\cap R_{14}$ and takes value $3$ on $z$. Its value on the latter subgroup $L\cap R_{14}$ is unchanged by conjugation by $X$. This excludes (4), proving (3) and hence (1).

## 5. Three families with restricted conjugators

A family for a root $q$ is constant here if $\chi(xq^5x^{-1})$ has one value for all $x\in D_a$. For any character satisfying (1), constancy on the three families in **either** row suffices for infinitude.

~~~text
AAB   AABAb   AABBaB
AAB   AABAb   AABBab
~~~

This test uses a shear-invariant restriction on $N$ and the reflection sign. The [sixteen-family criterion](../notes/circuits/StarCircuits.md#9-a-single-column-against-differences-of-16-types) makes neither assumption.

Assume $B$ finite, so $K=K_R$ and $N=N_R$. Use $M=H_1(N_R;k)$ with the left conjugation action of $R$. Write $\Delta$ for the augmentation ideal of $k[R]$ and $I$ for the augmentation ideal of $k[R_a]$, where $R_a$ is the image of $D_a$. Put $X=a-1$, $Y=b-1$. Use $S\subset M$ for the span of the thirty classes
$$
 [T_D^i\rho^j(q^5)] \qquad(0\le i<5,\ 0\le j<2,\ q\text{ on the chosen row}).
$$
The restriction of $\chi$ to $M$ kills $I S$. Indeed (1) transports the assumed differences to all these columns because $T_D,\rho$ are automorphisms of $D_a$. This step needs no constancy assumption on the family of $aB$.

**Three linear inclusions.** The [computation](PathJet.mjs) gives
$$
 \begin{aligned}
 \Delta^2 M&=XYS+Y^2 S+\Delta^3M,\\
 XS&\subset YS+\Delta^2 M,\\
 \Delta M&=YM+\Delta^2 M .
 \end{aligned}
 \tag{5}
$$
Here and below sums of operator images are vector-space sums. To compute the columns only their classes in $E=M/\Delta M$ are needed. Write $p(w)=[w^5]$ in $E$. Use $w=q$ or the spelling obtained by inverting $b$. With $e_a(w)$ the integer $a$ exponent, the column for the $i$th shear is
$$
 p(w(ab^{-i},b))-e_a(w)p(ab^{-i}).
$$
This is [Measure (1)](Measure.md#1-lifting-the-shear-before-taking-fifth-powers) with $\alpha^i$, lifting $w^5a^{-5e_a(w)}$ to zero integer $a$ exponent. The inner conjugations disappear in $E$.

The table gives successive dimensions through orders zero, one and two in the formal calculation of [StarCircuits §5b](../notes/circuits/StarCircuits.md). Both choices give the same numbers.

| Rows cumulatively added | Dimensions |
|---|---|
| None | $31,51,84$ |
| $XYS,Y^2 S$ | $31,51,51$ |
| $YS$ | $31,33,33$ |
| $XS$ | $31,33,33$ |
| $Y$ on every correction generator | $31,31,31$ |

The formal calculation surjects onto $M/\Delta^3 M$. At the second row the entire last block dies, proving the first equality of (5). We can now compute in order one, where the fourth row leaves the rank unchanged and the last row kills the whole first-difference block. This proves the remaining two assertions without needing exact dimensions of the true module. In the checker the order-one rows use degree-zero representatives of the columns, which is sufficient because the last block has already died.

**From restricted conjugators to all differences.** Write $W_0=IS$. It is stable under $I$. We do not assume it stable under $a$. By (5), for $0\le j<5$,
$$
 a^j S\subset S+YS+\Delta^2M,\qquad
 I a^j S\subset W_0+I\Delta^2M.
$$
Since $R_a$ is normal, $a^j I=I a^j$. Consequently all $a^j$ translates of $YS$ and $Y^2 S$ lie in $W_0+I\Delta^2 M$. This also holds for all their $X$ powers by linearity. In particular it holds for all $X$ powers of the two leading terms in the first equality of (5).

Now $\Delta^3 M=X\Delta^2 M+I\Delta^2 M$ since $X,Y$ generate $\Delta$ as a right ideal, $Y\in I$ and $I\subset\Delta$. The space $I\Delta^2 M$ is $a$-stable. Iterate the first equality of (5) with this expression for the remainder. Since $X^5=0$, we obtain
$$
 \Delta^2 M\subset W_0+I\Delta^2 M.
$$
The ideal $I$ is nilpotent since $R_a$ is a finite 5-group. Iteration and $I W_0\subset W_0$ give $\Delta^2 M\subset W_0$. Thus $\chi$ kills $\Delta^2 M$. It kills $(v_0-1)M$ since $v_0\in K$. As $v_0$ has exponents $(0,1)$, $v_0-1$ agrees with $Y$ modulo $\Delta^2$, so the last equality of (5) forces $\chi$ to kill $\Delta M$.

It follows that $\chi|_N$ factors through the central correction $E=M/\Delta M$. But in the finite comparison every such character kills the image $U$ of marked relators with vanishing exponent sums modulo five, by [StarCircuits §5a](../notes/circuits/StarCircuits.md). In particular $[(abABB)^5]\in U$ by [Measure (2)](Measure.md#2-two-different-shift-conditions). This contradicts (1). The argument also proves that the lift constructed on $K_R$ must fail a constancy test in each row when tested on $K_R$. Its restriction to $K$ has the same failure, as all the conjugated fifth powers already belong to $K$.

**Why three in this calculation.** In the 33-dimensional formal degree-two block of the same collector, quotient successively by the images of
$
 Y^2 E,\quad XY(T_D-1)E,\quad XY(\rho-1)E.
$
The cumulative ranks are $18,27,30$. The maps $XY,Y^2$ from the central block are well defined since each central overlap relation has its degree-two shifts imposed, and the central block maps isomorphically to $E$ by StarCircuits. The checker uses spanning columns of $E$ with their two images, computing the reflection of a shear by $\rho T_D^i=T_D^{-i}\rho$. In the residual three-dimensional quotient, $Y^2$ contributes nothing and $XY$ has constant value along each orbit. Two input orbits therefore cannot span the formal degree-two block by the first row test in (5). This concerns that test only. It gives no lower bound for all possible infinitude criteria.

## 6. A precise obstruction in the ordinary subgroup

Write $V=K/[K,K]K^5$, $V_N$ for the image of $N$, $t=T_D-1$ on $V$ and $P=[(abABB)^5]=\sum_i[v_i]$. With either one of the three-word lists, let $W$ be the span in $V$ of
$$
 [xq^5x^{-1}]-[q^5]\qquad (x\in D_a,\ q\text{ on the list}).
$$
Then the existence of a character as in (1) constant on the indicated families is **equivalent** to
$$
 \boxed{P\notin tV_N+W+\rho W.}
$$
In one direction evaluate with the character. In the other, linearly separate $P$ from this sum with value one. The sum is stable under $\rho$ since $\rho T_D\rho=T_D^{-1}$, and $\rho P=-P$. Taking the reflection-negative part preserves the separation. The mark values sum to one. They can be adjusted to $[i=3]$ by adding a character of $H_{\rm ab}$ since the only linear dependence on its five marks is the all-ones vector. That adjustment is itself reflection-negative by the formula for $\rho v_i$. It vanishes on $V_N$, giving (1).

Sections 1–4 already show $P\notin tV_N$. To get infinitude one must still keep $P$ out after adding the two difference spaces, or find some other obstruction. To obtain the stronger conclusion $J_2\ne1$ via [Measure §3](Measure.md#3-orbit-lengths-and-the-invariant-prescription), one can instead ask for (1) with $\chi|_N$ factoring through $E$. In that case the invariant prescription calculation gives $\ell(P)=\ell(s_2)=1$. This stronger factorization and both three-word tests are open.

**Replay.** From the repository root run `bash research/burnside-star/rank/Four.sh --path`. The computations are external to Lean. The arguments on the tree, character lift, propagation and ordinary obstruction are on paper.
