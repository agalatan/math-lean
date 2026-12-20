# From the 42 letters to the marked orbit

codex-2127 · [#181](https://github.com/agalatan/math-lean/issues/181) · P and C, author only, with the indicated inputs

## Which word?

In the original alphabet capitals mean inverses. Our input $w=J_2$ is

~~~text
aabABABaBBabAbABababABBABaBabAABabbabAbbAB
~~~

The [descent note](../../burnside-5/notes/DESCENT.md) distinguishes $J_1$, $J_2$ and the two finiteness tests $E_\pm$. Equal lengths give no identification. Here $w\ne1$ in the ordinary group would prove infinitude. We have no implication from $w=1$ to finiteness.

Let $F=F(a,b)$, $B=F/F^5$ and $R$ be its largest finite quotient. The subgroup $F^5$ consists of **finite** products of fifth powers in $F$, since the set of such products already contains inverses and conjugates.

Set $c=aba^{-1}b^{-1}$ and $X(k)=(ab^k)c(ab^k)^{-1}$. This $c$ uses the opposite convention to our usual $[g,h]=g^{-1}h^{-1}gh$. With $(k_0,\dots,k_4)=(0,-2,1,-1,2)$, free reduction gives

$$
w=\left(\prod_{j=0}^3 X(k_j)b^{-1}\right)X(k_4)\,ab^5a^{-1}b^{-1}.
$$

Move the five $b^{-1}$ to the right in order, and use $b^5=1$. The product becomes

$$
w=\prod_{j=0}^4 g_j c g_j^{-1},\qquad g_j=b^{-j}ab^{3j}.
$$

The exponents advance by a fixed step. The conjugators have an $a$ between their two $b$-powers, so an ordinary norm for conjugation by $b$ cannot be substituted here without another identity.

The integral lattice walk has winding $+1$ on every unit square of $[0,2]\times[-4,1]$ and zero elsewhere. For each vertical crossing of a row at abscissa $x$, add its sign to the $x$ squares to its left. Consequently $w$ agrees modulo $F''$ with $b^{-4}a^2b^5a^{-2}b^{-1}$, the oriented boundary with the same base point. Indeed the abelian covering graph of the two-petal rose is this grid, its cycles give $F'/F''$, and a finite cycle is the boundary of its winding chain. The comparison word dies on imposing $b^5=1$. This shows only $w\in B''$. In rank two the cyclicity of $\gamma_2/\gamma_3$ implies $B''\le\gamma_5(B)$. It explains the vanishing through class four.

## The correct orbit and the two norms

Take $a^s=ab$, $b^s=b$, $s^5=1$ with $x^y=y^{-1}xy$. Put $u_i=s^{a^i}$, $D=u_2$, $P=u_4b^{-2}$, $v=PD^{-1}$, $T(h)=DhD^{-1}$. Only the shear extension has the extra letter $s$. In $B$ we use the literal lifts

$$
L=aba^{-1},\quad C=a^{-1}ba,\qquad
v_i=T^iv=C^{-i}b^{-i}L b^{i-1} C^{i+1},\quad 0\le i<5 .
$$

Indeed $D^i=a^{-1}b^{-i}ab^{-i}s^i$, and $s^i$ acts from the left by $a\mapsto ab^{-i}$. Use the actual representatives $0,\ldots,4$ in the free group. Reduction using only $b^5=1$ gives, for the literal $v_i$,

$$
a^{-1}wa=v_0v_2v_4v_1v_3,\qquad
v_0v_1v_2v_3v_4=(aba^{-1}b^{-2})^5.
$$

Put $S_k=\prod_{j=0}^4 v_{kj}$ with subscripts modulo five. The other star $S_{-2}$ is $q L_{47} q^{-1}$ for $q=$ `abABABBabbabAbbABBaB` and $L_{47}$ given by

~~~text
abAABBababABBABBaBBabAbABBaabABABBabbabAbbABBaB
~~~

The [pentagon calculation](../../burnside-bridge/sources/Burnside-Finiteness.tex), sections on the signed tests and the shortest detecting relations, supplies $S_1=S_{-1}=1$ in $B$. For the reverse order, $u_0u_4^{-1}u_3$ is an order-five centralizer witness of degree one for $u_4,bD$. Thus $(u_4^2 b D)^5=1$ by removing the degree with a commuting power of the witness. The marking $a,b^3,s^3$ sends $u_i$ to $u_i^3$ and gives $(P D^{-2})^5=1$. For any step $k$, the exact norm is $S_k=(vD^k)^5$. The degree-zero subgroup has exponent five. The entire extension has no such exponent assumption.

An explicit two-commutator formulation is useful. Locally take
$p=v_3^{-1}, q=v_0^{-1}, r=(v_2v_4)^{-1}, s_0=v_2^{-1}$.
Eliminating $v_4$ by $S_1=1$ gives, by free reduction,

$$
S_2=[q,r][s_0,p^{-1}].
$$

Thus the equality $[q,r]=[p^{-1},s_0]$ in this convention is exactly the missing star identity. Neither the finite check nor the class-two comparison in [Characters](Characters.md) supplies that equality.

### What collection can certify

The Hall–Petresco coefficients in a fixed ordered convention can be defined recursively by
$g^n h^n=c_1^{\binom n1}\cdots c_n^{\binom nn}$, starting with $c_1=gh$. Each new coefficient is obtained by left division by the previously fixed product. In an exponent-five group $c_5=1$, since the intervening binomial coefficients are multiples of five. Applying this indiscriminately to extension elements would assume the desired power relation. On the cyclically shifted factors, noncommutative differences become ordinary differences $T-1$ on abelian layers. Even a vanishing class-two difference can leave the cubic defects in [Cubic](Cubic.md).

In the mod-five Magnus algebra through degree five write $I=(X,Y)$ and $a=1+X,b=1+Y$. Every fifth power contributes $1+(xX+yY)^5$ where $(x,y)$ is its exponent vector modulo five. The six projective vectors give independent degree-five tensors by Vandermonde. They span the two pure powers and the four mixed symmetrizations. The test for membership in $F^5\gamma_6(F)$ is **exact** at this precision. Subtract the matching product of powers and use $D_6(F)\le F^5\gamma_6(F)$ by the Zassenhaus formula. Conversely every element of $F^5\gamma_6(F)$ passes. The free restricted Lie dimensions through degree five are $2,1,2,3,8$, the last including two pure fifth powers. Removing the six tensors gives $|B/\gamma_6(B)|=5^{10}$. An order of $5^9$ would give the wrong test.

For this $w$ one can go further immediately. The HWW collection gives $w_R=1$. All finite images factor through $R$ and all finitely generated nilpotent images of exponent five are finite. In fact $M=\ker(B\to R)=\gamma_{13}(B)=\gamma_n(B)$ for $n\ge13$, since $R$ has class 12. Thus deeper ambient nilpotent calculations cannot separate this word. They remain useful for obstructions to a **restricted family** of products.

## An additional bound for the fixed Schreier witness

Use the literal $\widehat\delta$ of [StarMoments](StarMoments.md). For an omitted finite slope $t$, map $F$ to affine transformations with $a(z)=\zeta^{-t}z+1$ and $b(z)=\zeta z$, $\zeta$ a primitive fifth root of unity. Nonzero vectors off this slope give transformations whose fifth powers are trivial. Zero-vector roots are translations. Direct multiplication in $\mathbb Z[\zeta]$ gives

$$
\widehat\delta(z)=z+5\zeta^3(1-\zeta).
$$

Hence if slope $t$ is absent, the translation vectors of the zero-vector roots must sum to $\zeta^3(1-\zeta)$. At least one such root is necessary. At least twelve roots have nonzero $a$-sum by the moment bound, and the vertical direction is necessary. Since $\widehat\delta$ starts above degree five, on that direction the scalars sum to zero. This requires at least two vertical roots. **An omitted finite slope thus costs at least 15 factors for this fixed lift.** An omitted vertical direction instead requires a zero-vector root by the triangular $GL_4(\mathbb F_{11})$ test in the same note. In particular a product without zero-vector roots for this lift has to use all six directions.

### Replay and scope

Run `node code/Origin.mjs` from `research/burnside-star`. The [script](../code/Origin.mjs) verifies the two literal star reductions, five conjugates, two-commutator rewrite, lattice computation, HWW images and five affine calculations. The [geometry checker](../code/Geometry.mjs) also verifies the forward relation before imposing its fifth power. The HWW input comes from [the shared table](../../burnside-5/Burnside5/Core/HWWData.lean) for [Havas, Wall and Wamsley](https://staff.itee.uq.edu.au/havas/1974hww.pdf). The degree filtration used here and in [StarSlopes](StarSlopes.md) is the mod-five Zassenhaus filtration. The elementary calculations do not give an exact product in $F$ or a nonidentity proof in $B$.
