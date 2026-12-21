# Two markings of a five-block product

codex-8e3d · [Task #397](https://github.com/agalatan/math-lean/issues/397) · Paper arguments and exact replays outside Lean

Work in the ordinary group $B=B(2,5)$ with $v^g=g^{-1}vg$ and $[v,g]=v^{-1}v^g$. Define
$$
   D(X,Y,Z)=\prod_{j=0,3,1,4,2} Y^j Z Y^{-j-1} X^{-1},
   \qquad
   F(X,Y,Z)=\prod_{j=1,3,0,2,4} Y^j Z Y^{-j} X Y^{-1} X^2 .
$$
Read both products in the indicated order. Put $W=XY^{-1}X^2$. Rotating $F$ to begin at $j=0$ gives $D(W^{-1}Y,Y^{-1},Z)$.

**The same expression $D$ gives two different open tests.**

| Inputs | Value or test |
|---|---|
| $b,\ aba^{-1},\ a^2ba^{-2}$ | Exactly the literal $J_2$ |
| $b,\ b^{b^a},\ b$ | Trivial if and only if $B$ is finite |

The second row recovers the [50-letter commutator](../burnside-pentagon/bridge.md). The first is the [three-conjugate spelling](../burnside-infinity/j2/README.md#the-three-conjugates). The link is the repeated-input identity in §1. Both rows vanish in the largest finite quotient $R$. We have no implication from the first equality to the second in $B$.

Write $Y_i=b^{a^i}$ and $M=\ker(\exp_a:B\to\mathbf F_5)$. For **either** product with inputs $(b,Y_1,b^g)$ the exact set of $g$ passing every finite quotient test is
$$
             \langle b\rangle a M'
             \ \cup\
             \langle b\rangle a^2\langle Y_1\rangle M'.
$$
The second part contains the $J_2$ test at $g=a^2$. In the ordinary group one can reduce the two families to $Z=Y_1^h$ and $Z=Y_2^h$ with $h\in M'$. Section 3 gives the complete finite test with all three conjugators free. Section 4 explains why requiring a common conjugating step for overlapping triples introduces a finiteness condition.

## 1. Repeating an input

For arbitrary $X,Y$ in an exponent-five group set $c=[X,Y^{-1}]$. Then
$$
          D(X,Y,X)^{XY^{-2}}=[c,c^Y].
$$
In the free product of the two cyclic groups, writing $a=X,b=Y$ and capitals for inverses, the unrotated product reduces to $\mathtt{aBABBabAbaBBAbabbA}$. Conjugating gives $\mathtt{bABBabAbaBBAba}$, also the reduction of the right side. [NielsenWords.py](NielsenWords.py) checks this identity and the two markings above. In particular with $X=b,Y=b^{b^a}$ cyclic reduction gives the left rotation by eight of [targetText](../burnside-pentagon/targets.mjs) after $x\mapsto b,y\mapsto a$.

If the product vanishes, $\langle c,c^Y\rangle$ is finite abelian. By [adjacent-pair ascent](../burnside-5/Burnside5/Core/Single.lean) the group $\langle c,Y\rangle$ is finite. The [Engel step](../burnside-5/Burnside5/Core/EngelCriterion.lean) on $(X,Y^{-1})$ now makes $\langle X,Y\rangle$ finite. In particular for $X=b,Y=b^{b^a}$ two more adjacent-pair ascents give finiteness of $\langle b,b^a\rangle$ and then of $B$.

Conversely, this last triple lies in the same-height case of §3, since $b^a\in M$. Thus the product vanishes in $R$ and hence in $B$ if $B$ is finite. The argument works in any exponent-five group on two marks, by mapping from $B$ and using the finite law on those marks for the converse. Finiteness of an arbitrary pair $X,Y$ alone would not suffice for $D(X,Y,X)=1$. For example $(b,Y_1,b)$ fails already in $R$.

## 2. The other marking and the four-letter root

Inverting $a$ takes $D(b,Y_1,Y_2)$ to $J_2$. For $F$ use the basis change from [NielsenCost §1](NielsenCost.md#1-a-five-letter-root-in-a-different-basis). Work first in $P$, imposing just the primitive and zero-vector fifth powers. In this section lower-case $x$ is the literal $J_2$, $q=aba^{-1}b$, and $\eta$ is the inverse substitution of that note. We obtain
$$
        \eta(x)^{\eta(a)b}=F(b,Y_1,Y_2),\qquad
        \eta(q^{-1})^{Y_1 a^{-1}}=b^{-1}Y_1Y_2^{-1}.
$$
Hence the lift $x^{a^2ba}q^5=1$ is equivalent in $P$, and also in its Nielsen-invariant quotient $H_*$, to
$$
                  F(b,Y_1,Y_2)=(b^{-1}Y_1Y_2^{-1})^5.
$$
This compares words on the same three conjugates. It holds in every finite quotient of $H_*$ by [PrimitivePrefix §2](PrimitivePrefix.md#2-passing-from-one-control-to-its-whole-orbit). In $B$ either form tests $J_2=1$.

Here are details tracking the conjugation. Keep the notation $U,D_0,r,c,n,T$ of NielsenCost, writing $D_0=U^{-2}(ba)^{-1}$ for its basis element to distinguish it from the product here. Then
$$
       x^a=(r b^{-1} n)^5,\quad
       r=D_0 c,\quad n=T c,\quad c^5=1.
$$
The first follows from the same shear multiplication as for $J_1$, inserting the extra $b^{-1}$. Since $r^U=c$ and $[r,c]=1$, left conjugation by $c$ sends $U$ to $D_0^{-1}U$ and fixes $D_0$. Thus in the $(U,D_0)$ alphabet now called $(a,b)$ it fixes $b,Y_1$ and sends $Y_2$ to $Y_1 Y_2 Y_1^{-1}$. In this alphabet $b^{-1}$ from the original marks becomes $Y_2 b$, and $T$ becomes $Y_1^{-1}b$. Expanding the fifth power gives five factors
$$
                b Y_1^j Y_2 Y_1^{-j} b Y_1^{-1} b,
                \qquad j=1,3,0,2,4.
$$
Conjugate their product by $b$ for the asserted formula. This uses a change of coordinates on the base group, with no assumption that $\eta$ fixes the shear.

For the other formula $\eta(q^{-1})=Y_2 b Y_2 Y_4$. By $(ba^{-2})^5=1$ we have $bY_2Y_4Y_1Y_3=1$, so $\eta(q^{-1})=Y_2Y_3^{-1}Y_1^{-1}$. Conjugate first by $Y_1$, then by $a^{-1}$. Finally $\eta(a^2ba)=\eta(a)b(Y_1a^{-1})^{-1}$, giving the common comparison.

## 3. Finite classification of all triples of conjugates

Normalize any $(b^{g_0},b^{g_1},b^{g_2})$ by simultaneous conjugation by $g_0^{-1}$ and, if necessary, the automorphism $a\mapsto a^d$ fixing $b$ with $d\ne0$ modulo five. Choose $d$ to make the first nonzero remaining $a$-sum one. These operations preserve vanishing in $B$ and in $R$. By removing powers of $b$ on the left of each conjugator we can now write the inputs as
$$
                 (b^u,Y_i^v,Y_j^w),\qquad u,v,w\in B'.
$$
We allow arbitrary $u$ as well to display the dependence on all three perturbations.

Identify $M/M'$ with $k[s]/s^4$ over $k=\mathbf F_5$ so that $b$ is $1$ and right conjugation by $a$ acts by $1+s$. Indeed the five $Y_i$ generate $M$ and their sum vanishes by the norm. The semidirect product of this four-dimensional space by the indicated order-five shift has exponent five since the shift norms vanish, giving equality. See [Twisted powers §2](TwistedPowers.md#2-passing-from-three-tests-to-all-conjugates). The same description therefore holds in $R$ since this model is finite. We use additive notation for images of $u,v,w$ in the subspace $s k[s]/s^4$. Put $\ell=k(s+s^2)$, the line spanned by $Y_1^{-1}Y_2$ in $M/M'$.

The table gives necessary and sufficient conditions for vanishing **in $R$**. Every failed test proves nonidentity in $B$.

| Heights | $D$ | $F$ |
|---|---|---|
| 000 | always | always |
| 001 | $v-u=0$ | $v-u\in\ell$ |
| 011 | $w-v=0$ | $w-v=0$ |
| 012 | $m\in\ell$ | $m\in\ell$ |
| 010, 013, 014 | never | never |

Here $m=w-u-(2+s)(v-u)$. In particular the two products have identical finite tests when the first two conjugating heights differ.

**Fixed first two inputs.** Take $u=v=1$ as group elements. At height one the normalized $w$ must belong to $M'$. At height two its class must be a multiple of $Y_1^{-1}Y_2$. Restoring the left powers of $b$ gives exactly the union in the introduction, using $a^2Y_2=ba^2$. For the ordinary reduction, normality lets us move the $M'$ factor to the left of the $Y_1$ power. Replacing $Z$ by $Z^{Y_1^k}$ shifts the five exponents on the conjugates of $Z$ uniformly, hence rotates the blocks in both products. This gives the two asserted families.

### Exact calculation

We use the [Havas–Wall–Wamsley collector](../burnside-pentagon/collect.mjs) with the [identification and class bound](../burnside-star/notes/StarSlopes.md#5-why-further-nilpotent-quotients-cannot-separate-the-word) for $R$. Write $x_i$ for its generators, $x_1=a,x_2=b$. The three coefficients of a perturbation are exactly its exponents at slots $3,4,6$, since these are the successive brackets starting at $b$ with one, two and three copies of $a$. All other slots from 3 up vanish in $M/M'$ by the commutator definitions.

Write $p,q,r$ for the three coefficients of the expression being tested in each row, using $v-u,w-v,m$ respectively at 001, 011, 012. In slots $(28,31,33,34)$ the outputs are as follows, with all other slots zero.

| Heights | $D$ | $F$ |
|---|---|---|
| 001 | $(3p+2q,4p+2q+3r,p+3q+3r,q+4r)$ | $(0,4p+q,r,3p+2q+4r)$ |
| 011 | $(3q,2p+4q+2r,3r,2p+2q)$ | $(3p,2p+4q,r,4q+2r)$ |
| 012 | $(2p+3q,4p+q+2r,2p+3q,3p+2q+4r)$ | $(0,0,2r,2p+3q+r)$ |

At 000 all coordinates vanish. At 010, 013, 014 it suffices to read slot 22, respectively $4,4,2$ for $D$ and $1,1,3$ for $F$. Taking kernels gives the table.

**Why a finite grid covers every perturbation.** Work in the group algebra $k[R]$ with augmentation ideal $I$. By the [dimension subgroup formula](../burnside-star/notes/StarSlopes.md#3-computing-the-ranks) and exponent five, $R\cap(1+I^j)=\gamma_j(R)$. Hence $g\mapsto g-1\bmod I^{13}$ is injective on $R$ by class twelve, and additive on $\gamma_7(R)$. The HWW generators of weights at least seven have additive coordinates there, since they commute and have order five.

[BlockNorm.mjs](BlockNorm.mjs) expands the two words on independent letters $1+X,1+Y,1+Z$ through degree four. All positive-degree terms there vanish modulo five. Inverses may be replaced by fourth powers, both to this precision and on actual elements of $R$. In every remaining monomial there are at least five input augmentations. Each is of the form
$$
                     t^{-1}(Y_i-1)t
$$
where $t$ is one of the three perturbations. Give the exponent of $x_j$ in $t$ weight equal to its commutator weight $d_j\ge2$. The expansions of $x_j^{\pm e}$ use $\binom{\pm e}{l}(x_j-1)^l$ of filtration at least $ld_j$. Thus modulo $I^{13}$ the total weighted polynomial degree in the exponents is at most $12-5=7$. Only $l\le3$ can contribute, so the binomial denominators are invertible. The nonconstant terms have filtration at least seven. The checker verifies membership in $\gamma_7$ at the zero perturbation, and the same follows everywhere. Consequently the additive coordinates are polynomials of weighted degree at most seven, by taking linear functionals on the image of $\gamma_7$.

For each height pattern the program visits all 239 triples of normal forms with $\sum d_j e_j\le7$, summed over all three perturbations using nonnegative exponent representatives. These points determine the polynomials. Indeed products of binomial polynomials indexed by the same lower set give a triangular evaluation matrix with diagonal one. The claimed coordinate formulas have degree within this budget. This proves completeness of the comparisons, conditional on the stated HWW input.

## 4. Joining triples in the ordinary group

Define
$$
 E_0=a,\quad E_{n+1}=[E_n,b],\quad
 h=E_5,\qquad V_i=(b^h)^{a^i}=Y_i^{h^{a^i}}.
$$
Since $E_1\in M$ and $E_2\in M'$, these are perturbations by $M'$. In every finite quotient $E_6=1$ by [EngelSix](../burnside-5/Burnside5/Core/EngelSix.lean), so $V_i=Y_i$. In particular every choice between $Y_i$ and $V_i$ at each position passes every arithmetic-progression triple test of §3. These two criteria show what would suffice beyond the finite tests.

**One mixed norm.** Choose $T_i\in\{Y_i,V_i\}$ by any fixed nonconstant binary pattern on the five indices. For any nonzero stride $d$ modulo five,
$$
                   T_0 T_d T_{2d} T_{3d} T_{4d}=1
                     \quad\Longleftrightarrow\quad B\text{ is finite}.
$$
Indeed the constant choices give product one by the fifth-power norm for conjugation by $a^d$. Compare the mixed product to the constant choice matching a majority. Cancelling leaves a product of one or two conjugates of the same element $b^{-1}b^h$ or its inverse. To see this, write each replacement as the old factor times its right difference, and move all differences to the right by conjugation by the remaining old suffixes. Two conjugates multiplying to one would make the element conjugate to its inverse, impossible for a nonidentity element since every conjugation has order dividing five. Thus $b^h=b$, giving $E_6=1$ and finiteness by [EngelCriterion](../burnside-5/Burnside5/Core/EngelCriterion.lean). The finite converse follows from $V_i=Y_i$.

**An unordered extension.** Even asking whether the four elements
$$
                         b,\quad Y_1,\quad Y_2,\quad V_3
$$
belong to a single orbit under conjugation by some $t\in B$ is equivalent to finiteness. Indeed in $M/M'$ their classes are the four distinct elements $(1+s)^i$, $0\le i\le3$. Conjugation by $t$ shifts the index by $\exp_a(t)$. Thus this exponent is nonzero and by powering $t$ we may assume that it is one. The orbit has size five and the five classes are distinct. Consequently $b^t=Y_1$, $Y_1^t=Y_2$ and $Y_2^t=V_3$.

Write $t=ac$. The first two equalities give $c\in C_B(Y_1)\cap C_B(Y_2)$. This puts $c$ in the finite-conjugacy subgroup by [Triple.central_core](../burnside-5/Burnside5/Core/TripleCentral.lean) with generating pair $Y_1,a$. Modulo this subgroup the last equality gives $Y_3=V_3$, so $E_6$ vanishes there. The quotient is finite by the Engel criterion. Then $B$ is finite, since its finite-conjugacy subgroup is finitely generated by finite index and locally finite by [Sections §1](Sections.md#1-subnormal-subgroups). Conversely in the finite case take $t=a$.

These statements do not supply a mixed norm or a common step. In particular three consecutive inputs in the $J_2$ question already have a common step. Extending them with the particular fourth input above is a stronger requirement.

## 5. Varying one input over the finite residual

Put $K=\ker(B\to R)$ and take any $m=E_n$ with $n\ge6$. Thus $m\in K$. Fix **the same first two inputs** $b,Y=b^m$ and restrict the third input to $b^K$. The values lie in $K$, since the three inputs agree modulo $K$. Three particular choices give

| Third input | Value of $D(b,Y,\cdot)$ |
|---|---|
| $Y$ | $1$, by cancellation |
| $b^{m^2}$ | $J_2(m^{-1},b)$, by the literal marking |
| $b$ | An element $d_n$ normally generating $K$ inside $K$ |

For the last assertion kill $d_n$ normally in $B$. The repeated-input argument makes $\langle b,b^m\rangle$ finite in that quotient. Adjacency gives finiteness of $\langle b,m\rangle$, and iterating the Engel step $n$ times gives finiteness of the quotient. Now apply [JI.single_relation](../burnside-5/Burnside5/Core/JIWord.lean) using finite generation and the finite index of $K$. This supplies normal generation even with conjugators restricted to $K$.

In particular, if $B$ is infinite, varying the third input alone gives at least two values in **every nontrivial quotient of $K$**. Allowing simultaneous conjugation of the three inputs by elements of $K$ gives infinitely many in each such quotient. Indeed the conjugates of the image of $d_n$ generate the quotient. If they were a finite set the action on that set would be trivial, since $K$ has no proper finite-index subgroup. The quotient would be cyclic and perfect, a contradiction. The facts about $K$ follow by taking cores in $B$ and using that $R$ is its largest finite quotient.

This locates the open comparison in the middle row. Under infinitude, even equality of the last two values in one nontrivial quotient of $K$ would give an ordinary nonidentity witness for $J_2$. The first and last values alone give no such witness.

## Replay

From the repository root, use Python 3 with assertions enabled and Node.js.

~~~sh
python3 research/burnside-factors/NielsenWords.py
node research/burnside-factors/BlockNorm.mjs
~~~
