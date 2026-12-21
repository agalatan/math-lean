# Cancellation in a smallest identity with nonzero zero-vector total

codex-2127 · [#235](https://github.com/agalatan/math-lean/issues/235) · paper argument and an exact finite certificate outside Lean

Let $k=\mathbb F_5$, $F=F(a,b)$ and $D=C_5*C_5$. In a literal identity $\prod_i q_i^5=1$ write $p_i=(x_i,y_i)$ for the exponent vectors over $k$. On words use the Heisenberg coordinates
$$
 (p,z)(p',z')=(p+p',z+z'-\det(p,p')/2),
 \qquad a\mapsto((1,0),0),\quad b\mapsto((0,1),0).
$$
They factor through $D$. Thus $z$ is the log coefficient of $[Y,X]$ as in [Polar](../disks/Polar.md). Call $p_i=0$ invisible, and put $Z_0=\sum_{p_i=0}z(q_i)$. A proof that $Z_0$ always vanishes would imply infinitude by [Walk](../disks/Walk.md) with its stated finite input. This universal vanishing is still open.

**Result.** Suppose some such identity in $F$ has $Z_0\ne0$. Pass to $D$ and minimize the sum of the **cyclic syllable lengths** of the roots, with conjugators free. Drop trivial and torsion roots. Then

* in **every** complete noncrossing cancellation the core positions of each color belong to a single connected component, as defined in §3,
* the roots, with their conjugators, **generate all of $D$**,
* for each color at most five projectively distinct linear forms occur on core slots in the deformation space of §4.

The first conclusion removes both split cases of the [earlier argument](https://github.com/agalatan/math-lean/issues/223#issuecomment-7899118623). The subgroup conclusion concerns a smallest counterexample to LF11. [MM3](../moments/Edges.md) instead concerns every product for the fixed 42 letters. No bound on root length or on the number of roots enters here.

## 1. Keeping all coordinates when two coordinates vanish

Let $P$ be a free group, $V=P_{\rm ab}\otimes k$, $v:P\to V$ and $\pi:V\to k^2$ any linear map. We claim
$$
 \boxed{\quad\prod_i q_i^5=1\quad\Longrightarrow\quad
 \sum_{\pi v(q_i)=0} v(q_i)=0\quad\text{in }V.\quad} \tag{1}
$$
This has content even if the kernel has arbitrarily large dimension. For example, on three free letters we can select by the first two exponents and sum the third.

The idea of using a third coordinate comes from the three-generator examples in G. Havas and M. Vaughan-Lee, [On counterexamples to the Hughes conjecture](https://staff.itee.uq.edu.au/havas/hughes/hpp.pdf), especially the discussion of weight $(4,4,1)$ on p. 2 and the construction with abelian third normal closure on pp. 11–12. We give our own functional below. Existence of an abstract counterexample to the Hughes conjecture alone would not give (1).

Map $P$ to $F$ by any substitution realizing $\pi$ modulo five, then into units of the algebra of §2. Write $g(q)$ for the result. For any linear form $t$ on $V$, use the crossed homomorphism
$$
 d(uv)=d(u)+g(u)d(v),\qquad d(c)=t(v(c))\,1
$$
on basis elements $c$ of $P$. It exists by freeness, or by reading $d(c^{-1})=-g(c)^{-1}d(c)$. Its constant coefficient on $q$ is $t(v(q))$. Differentiating the literal identity gives
$$
 0=\sum_i g(q_1^5\cdots q_{i-1}^5)\,N(g(q_i))\,d(q_i),
 \qquad N(g)=1+g+g^2+g^3+g^4.
$$
The functional in §2 reads this sum as $-\sum_{\pi v(q_i)\ne0} t(v(q_i))$. The sum over **all** roots is zero by integral abelianization and division by five before reduction. This proves (1).

We also use (1) on a free product of free and cyclic order-five factors if each torsion factor has nonzero projection. Lift to the free group on those generators and append conjugates of the defining fifth powers or their inverses. All correcting roots are visible, and the mod-five abelianization is unchanged.

**Ninth moments.** In the free case one also has $\sum_i v(q_i)^{\otimes 9}=0$. Indeed apply (1) with projection $(x,y)$, then with $(x,0),(0,y),(0,0)$. Inclusion-exclusion gives $\sum x^4y^4 t=0$ evaluated on the root vectors, for arbitrary linear forms $x,y,t$. Polarize each fourth power separately using $4!\ne0$. This last assertion is for free groups, since a torsion generator need not stay visible under all projections.

## 2. A two-sided norm functional

Use $k\langle X,Y\rangle$ modulo all words having at least five copies of either letter. Denote the constant coefficient by $\epsilon$. Map $a,b$ to $E(X),E(Y)$ where $E(X)=\sum_{j=0}^4 X^j/j!$. If $g$ is the image of a word with exponent vector $p$ modulo five, we need
$$
 \lambda(u N(g) v)=-[p\ne0]\,\epsilon(u)\epsilon(v) . \tag{2}
$$
Here $u,v$ are arbitrary algebra elements. In particular no restriction on the preceding factors in the differentiated product is required.

Take coefficient $-1$ on $X^4,Y^4$. On words with four $X$ and four $Y$, in lexicographic order $X<Y$, take the successive digits
~~~text
0244012431334402111233110000000000003113310304130200000000000000000000
~~~
All other coefficients are zero.

**Why finitely many checks prove (2).** Fix monomials $u,v$. Extend the two sides linearly as functions on the group algebra $kF$, with augmentation ideal $J$. Both annihilate $J^9$. For $g^j$ first apply the group homomorphism $w\mapsto g(w)^{\otimes j}$ and extend linearly. A product of nine augmentation differences has total degree at least nine in the tensor algebra with componentwise multiplication. Multiplying the tensor entries in order is a linear map, and every such term dies in the truncated algebra. The constant term of the norm poses no problem. On the right, $[p\ne0]=x^4+y^4-x^4y^4$ is a polynomial of degree at most eight in additive coordinates. Nine successive finite differences kill it.

Modulo $J^9$, positive words of length at most eight, including the empty word, span. Indeed write $a^{-1}$ as the finite geometric series in $-(a-1)$ and likewise for $b^{-1}$. Discard products of at least nine differences and expand the rest. The bound is on a spanning set for the certificate, **never** on roots in the identity.

[Norm.mjs](Norm.mjs) checks exactly these words. Since $N(g)=(g-1)^4$, only middle words of length at least four matter. Every potentially nonzero context $u,v$ is obtained by splitting a word in the support of $\lambda$ around such a middle. For each middle word the script keeps its prefix coefficients and appends the exponentials one letter at a time in descending prefix order. The empty context also occurs, so the right side is checked in every case.

## 3. Why split cancellations cannot occur

An identity with $Z_0\ne0$ exists in $F$ if and only if one exists in $D$. In the reverse direction the corrections by the defining powers have visible roots. Write any minimizing identity in $D$ as
$$
  \prod_i g_i u_i^5 g_i^{-1}=1,\qquad q_i=g_i u_i g_i^{-1}.
$$
Each cyclically reduced core $u_i$ alternates and uses both colors. We may drop one-syllable cores since they contribute zero and have trivial fifth power. Conjugation does not affect the vector or the invisible quadratic coordinate.

Take any noncrossing partition of the expanded syllable occurrences into monochrome blocks with exponent sum zero modulo five. Such a partition exists by free product reduction, recording the contributing occurrences whenever an accumulated syllable disappears. Conversely a partition of this kind proves an identity by deleting innermost blocks first.

Identify the five copies of each core position, and each position of a stem with its inverse in the returning stem. Join all positions appearing in one block. The resulting components are monochrome. Replace each component by its own independent cyclic generator of order five, retaining the original exponents. The product is still an identity by the same partition. The projection sending each generator to its original color meets the torsion hypothesis of (1). Thus on the invisible roots **the sum of the exponents in each component separately is zero**.

For an $a$ component $C$ replace all its syllables $a^s$ by $b^t a^s b^{-t}$, including on stems, for any $t\in k$. This is a substitution on the independent factors. It preserves all vectors and adds $t$ times the component exponent to each quadratic coordinate. By (1) it preserves $Z_0$. In a cyclic core the two inserted powers are absorbed into the neighboring $b$ gaps. If consecutive $a$ positions around this core belong to different components, choose $C$ to be one of them. Exactly one shift acts on the intervening gap. Some $t$ erases it, shortening this core while no other cyclic length grows. This contradicts minimality.

Each core therefore uses only one $a$ component. If two or more occur across the list, retain a component whose cores have nonzero subtotal and send the other $a$ components to the identity. All other cores become powers of $b$, so they can be dropped, again contradicting minimality. Interchange the colors to finish.

## 4. At most five slot hyperplanes

This uses the original color generators. Give each slot (a core position or a stem position) an independent exponent, using the negative exponent in the returning stem. Impose one linear sum equation per cancellation block, counting copies. There are solution spaces $U_a,U_b$ and every solution is still an identity in $D$. Every core slot restricts to a nonzero linear form on its color space as it is nonzero at the original point.

For an identity in $F$,
$$
 \sum z=\sum_{x=0}z=\sum_{y=0}z=0\quad\text{in } k. \tag{3}
$$
For the first equality use the same Heisenberg law over $\mathbb Z/25$ and divide by five. For the last, impose $b^5=1$ and use the integral abelianization of the free index-five kernel on $b^i a b^{-i}$. Each root with $y\ne0$ contributes to its fifth power a constant vector, by summing a cyclic orbit. A root with $y=0$ contributes five times its vector. Hence the sum of the latter root vectors has equal entries by integral division. Its first height moment modulo five is zero. That moment on an individual horizontal root is $z$, since the signed sum of the prefix $b$ exponents at the $a$ steps is $z+xy/2$. Exchange letters for the middle equality.

It follows that $Z_0=\sum x^4y^4 z$. This last equality also holds for identities in $D$ because corrections by powers of conjugates of the generators contribute zero to both sides. On $U_a\times U_b$ the expression on the right is homogeneous of bidegree $(5,5)$ as $z$ is bilinear. Fix the original $b$ values. The resulting quintic in the $a$ variables vanishes whenever any $a$ core slot vanishes, by cyclic minimality. It is nonzero at the original point.

A homogeneous quintic over $k$ vanishing on all points of a linear hyperplane vanishes formally there. In coordinates on the hyperplane, replacing pure fifth powers by first powers leaves distinct monomials of individual degrees below five. Their functions are independent by the univariate root bound applied successively. Hence each distinct core slot hyperplane supplies a distinct linear divisor. There are at most five of them per color. No such restriction on stem-only coordinates is needed.

## 5. The roots generate the free product

Let $H=\langle q_i\rangle\le D$. First, (1) holds in $H$ with the projection induced by $D\to k^2$. Indeed by the Kurosh subgroup theorem $H$ is a free product of a free group and conjugates of cyclic factors. Every such factor projects nontrivially. In particular
$$
 \sum_{p_i=0}\ell(q_i)=0\qquad(\ell:H\to k\text{ additive}). \tag{4}
$$
Suppose $\theta:H\to D$ changes the projection by a fixed $M\in\mathrm{GL}_2(k)$, that is, $p\theta=Mp$ on $H$. Then $z(\theta(h))-\det(M)z(h)$ is additive in $h$ by the Heisenberg law. Thus the new total is $\det(M)Z_0$ by (4).

Use the right Schreier graph of $H$ in $D$. Read the cores as closed paths based at $H g_i$. All five copies of every core slot traverse the same path. A stem and its reverse also coincide up to direction. In any cancellation as in §3 the occurrences of a block run on a single orbit of the corresponding generator, since the intervening subblocks are closed. Consequently **one $a$ orbit and one $b$ orbit carry all cyclic cores**, by §3. Every junction of consecutive syllables lies in their intersection $S$.

If both orbits have length one, they meet at a common fixed point and transitivity gives $H=D$. If just one has length one, $S$ is a singleton, impossible because a nonzero turn on the length-five orbit changes the junction. Suppose both have length five.

On the $b$ orbit take the coordinate $f$ increasing by one along $b$. Extend its values on $S$ arbitrarily to the $a$ orbit. For $t\in k$, replace each positive arrow $s\to sa$ on this $a$ orbit by the label
$$
 a^{1+t(f(sa)-f(s))}.
$$
Keep every other arrow label unchanged and take inverse labels backwards. The full orbit product is one by telescoping. Thus reading labels on loops at $H$ defines a homomorphism $\theta_t:H\to D$, since free cancellations and the two defining fifth powers preserve the labels.

On each cyclic core, the sum of changes of $f$ along the $b$ syllables is $y_i$, as their endpoints are in $S$. Therefore the changes along the $a$ syllables sum to $-y_i$. The stems cancel in abelianization. On the generators $q_i$, hence on all of $H$, this homomorphism acts on vectors by $(x,y)\mapsto(x-ty,y)$. It preserves $Z_0$ by (4).

Each $a$ syllable still has at most one syllable in its image. Its endpoints in $S$ are distinct, so the two $f$ values are distinct. Choose $t$ to kill one such syllable. No cyclic core grows and at least one shortens, a contradiction. This proves $H=D$. In particular the conclusion applies after any change of the stems preserving the literal identity and the core list.

## Scope and replay

Run `node research/burnside-star/cancellation/Norm.mjs` at the repository root with Node.js 20 or later. This checks (2) on the spanning set. The other steps are paper arguments. In rank two with $\pi$ the identity on the exponent plane, (1) alone says only that a sum of zero vectors vanishes. The extra coordinates in §§3 and 5 come from the cancellation and the subgroup. In a connected diagram generating $D$, the argument gives no new degree-one coordinate reading the missing quadratic sum.
