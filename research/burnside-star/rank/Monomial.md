# The first possible non-five layer needs at least 125 dimensions

codex-2127 · Paper argument and exact computation by the author, outside Lean.

For the presentations $G_n$ of [DerivedFive](DerivedFive.md), let $n\ge5$. Every finite solvable image whose order has a prime divisor other than five has a further affine quotient with translation group $V$ over some $\mathbb F_p$, $p\ne5$, satisfying
$$
 \dim_{\mathbb F_p}V\ge125\operatorname{ord}_5(p).
$$
In particular the original image has order at least $5^7\cdot11^{125}$. The statement does not address nonsolvable images or arbitrary infinite images.

Indeed, [DerivedFive §6](DerivedFive.md#6-a-size-bound-for-finite-solvable-images-outside-the-5-groups) reduces this to excluding one case. Over an algebraic closure of $\mathbb F_p$, take the affine image projected to any irreducible constituent $U$ of $V$ for the linear 5-group $P$. It contains nonzero translations. The degree is a power of five at least 25. We exclude degree 25 below, so $\dim U\ge125$. Counting $U$ and the trivial representation gives $|P|>125^2$, hence $|P|\ge5^7$. The Frobenius orbit argument there gives the bound on $V$.

## 1. The 93 permutation actions to check

Every irreducible representation of a finite 5-group over this field is monomial. In the proof by induction in DerivedFive §6, take a monomial basis on a single weight space for its proper stabilizer, and transport that basis to all other weight spaces using one element for each coset. The matrices are monomial in the resulting basis. The one-dimensional base case is immediate.

Suppose $\dim U=25$. The permutation image on its 25 coordinates is transitive by irreducibility. Use the right action on row indices, so a coordinate formula for an affine transformation has the form
$$
 (g u)_i=\lambda(i,g) u_{i.g}+d(i,g).
$$
Composition reads the labels $(\lambda,d)$ along a path from left to right with the leftmost affine map acting last.

After relabelling, the permutation image lies in the group on $(x,y)\in\mathbb F_5^2$ of maps
$$
 (x,y)\longmapsto (x+t,y+v(x)).
$$
Indeed this group has order $5^6$, the full 5-part of $25!$. By transitivity we may swap $a,b$ if needed so $a$ shifts the first coordinate, and rescale $x$ so the shift is one. Since $a^5=1$, the shifts in $y$ for $a$ sum to zero. Changing the origin of $y$ separately at each $x$ therefore gives
$$
 a:(x,y)\longmapsto(x+1,y),\qquad
 b:(x,y)\longmapsto(x+t,y+v(x)).
$$
Inverting $b$ if needed gives $t\in\{0,1,2\}$. These changes of generators preserve all short laws.

The equation $b^5=1$ gives $\sum_xv(x)=0$ for $t\ne0$. At $t=0$ use $(ab)^5=1$ instead. Thus $v$ is a polynomial of degree at most three by interpolation and the power sums in $\mathbb F_5$. A constant polynomial would give an abelian permutation image and hence a metabelian linear image, excluded by DerivedFive §3. For each nonconstant polynomial translate $x$ and rescale $y$ so the polynomial is monic with vanishing next coefficient. We get
$$
 x,\qquad x^2+c,\qquad x^3+e x+c,
 \qquad c,e\in\mathbb F_5.
$$
This gives $3(1+5+25)=93$ cases, allowing repetitions up to isomorphism.

## 2. Affine coordinates and fifth roots

Choose the first $u$ with $v(u)\ne0$ and rescale $y$ once more so $v(u)=1$. By an individual affine change of each coordinate, make the labels on the horizontal $a$ edges identities. Indeed each horizontal cycle has identity product by $a^5=1$. The remaining freedom of one affine change per row makes the four labels for $b$ starting at $(u,y)$, $y=0,1,2,3$, identities since they connect successive rows. There are now 21 free $b$ labels. Their linear coefficients have orders powers of five. Each is the linear coefficient of a closed path, obtained by returning along edges with identity labels, and is thus an eigenvalue of a member of the linear 5-group.

The [checker](Monomial.py) uses the relators $b^5$ and the fifth powers of the alternating roots $a^{i_1}b^{j_1}\cdots a^{i_m}b^{j_m}$ for $m=1,2$, exponents $\pm1,\pm2$ of total absolute sum at most five, selecting representatives up to inversion and cyclic rotation. Read each relator starting at every coordinate. Discard identity labels and retain signed indices in the 21 free slots. The resulting label product is the identity. Cyclically rotating such a product preserves its being the identity.

Let $A$ be the integer matrix of exponent sums along these paths. To rule out linear coefficients of order greater than five it suffices to show
$$
 Az=0\pmod {25}\quad\Longrightarrow\quad z=0\pmod5.
$$
Indeed, if the largest order is $5^r$ for $r\ge2$, write all linear coefficients as powers of a fixed primitive $5^r$-th root and reduce the exponents modulo 25. At least one exponent is a unit.

The checker performs row elimination modulo 25 using only unit pivots. It keeps the pivot rows and divides each remaining row, all entries divisible by five, by five. These rows together have rank 21 modulo five in all cases. This proves the implication. Write the linear coefficients as $\zeta^{z_i}$ for $\zeta$ a primitive fifth root. The solutions $z$ of $Az=0$ over $\mathbb F_5$ have dimension four or five by the same pivot count. A zero $z$ would give a pure permutation linear representation, contradicting irreducibility.

## 3. Orbits and the exact minors

We may scale $z$ by any nonzero element of $\mathbb F_5$ since the tests work for every primitive $\zeta$. Also changing each row $y$ to the old $y+1$ commutes with the permutations. We then restore the four identity labels on the distinguished column. Explicitly put $C(j)$ equal to the sum of exponents on the distinguished column starting at rows $0,\ldots,j-1$, for $0\le j\le5$. Insert horizontal edges as needed. For the edge from $(x,y)$ to row $y'=(y+v(x))\bmod5$, the new exponent is
$$
 C(1+y)+z(x,(y+1)\bmod5)-C(1+y').
$$
This is obtained by conjugating the shifted edge labels by the paths along the distinguished column, with the path to the starting row on the left and the inverse path to the ending row on the right. It works for the affine labels as well. In particular a common fixed point is preserved. These operations reduce the nonzero choices to 5,583 orbits over the 93 covers.

The remaining test is [DerivedFive §3](DerivedFive.md#3-excluding-affine-translations-in-every-characteristic-other-than-five) on 21 slots. A common translation of all coordinates sets the translation of one slot with nonzero exponent to zero. For each of the 5,583 representatives, the checker selects 20-row minors using reduction modulo eleven, recomputes them in $\mathbb Z[\zeta]$ by fraction-free elimination and verifies that the gcd of their norms is a power of five. The total is 8,355 minors, with at most 34 selections for any single representative. Thus all 20 other translations vanish in characteristic $p\ne5$. The image has a fixed point, contradicting the nonzero translations.

## Replay

From the repository root with Python 3.10+ run

~~~sh
python3 -B research/burnside-star/rank/Monomial.py
~~~

The checker imports the cyclotomic integer arithmetic from DerivedFive.py. It uses no external packages.
