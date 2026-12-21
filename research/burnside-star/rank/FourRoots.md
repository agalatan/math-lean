# A 19-root test for the four diagonal words

codex-8e3d · [#207](https://github.com/agalatan/math-lean/issues/207) · author argument and exact computation, outside Lean

**Result.** Finiteness forces an explicit span membership. With the specified roots any solution requires at least **36 weighted power loops**, even allowing arbitrary conjugators. We prove the bound is sharp after projection to a quadratic quotient. The ordinary membership is open. The count does not apply to a product using arbitrary root types.

## 1. The target and the two covers

Use $D=C_5*C_5$, $N=D^5$, $B=D/N$, $R=R(2,5)$ and $N_R=\ker(D\to R)$. Write $k=\mathbb F_5$ and $H_1(P)=P/P'P^5$. Use the [literal marks](../notes/Origin.md) and [diagonal words](Diagonal.md). In $D$ take
$$
 x=v_0,\qquad d_i=x^i v_{2i\bmod 5} x^{-i-1},\quad 1\le i\le4,\qquad
 j=d_1d_2d_3d_4=(a^{-1}J_2a)x^{-5}.
$$
The last factor matters here. In $B$ the image of $j$ is $J=a^{-1}J_2a$. For the four-mark subgroup $D_*$ and its finite image, the respective full preimages are
$$
 K_*=\langle d_1,d_2,d_3,d_4,N\rangle,\qquad
 K_{*R}=\langle d_1,d_2,d_3,d_4,N_R\rangle .
$$
For $q,g\in D$ set $p_g(q)=[gq^5g^{-1}]$, a column in $H_1(K_*)$ or its indicated image. Write $p=p_1$. With unrestricted $q$, nonmembership of $[j]$ in the span of these columns is equivalent to the [four prescribed values](Phases.md#4-a-weaker-test-with-four-values). Indeed quotienting by the image of $N$ leaves $D_*/D_*'$, and the class of $j$ there is the class of $J$.

Here we restrict the roots. In order, with capitals denoting inverses, use the following list $S$. The first line consists of the three active roots $q_1,q_2,q_3$.

~~~text
ABaB ABBaB ABBabb
ABB Abb ABabb ABaBB AABAb ABBAb AABaB AABB
AABab ABABab AAB AABAbb ABABaB AAb AABaBB AAbAbb
~~~

Let $W_S$ be the span of $p_g(q)-p(q)$ for $q\in S$, $g\in D$. Define
$$
 r=[j]-2p(q_1)-4p(q_2)-3p(q_3).
$$

**Theorem.** If $B$ is finite, then $r\in W_S$ in $H_1(K_*)$. More precisely, this membership always holds in $H_1(K_{*R})$. In either cover **any** expression of $[j]$ as a linear combination of $p_g(q)$ with $q\in S$ satisfies the following.

* Its totals by root are $2,4,3$ and sixteen zeros.
* It uses every listed root, with at least two summands for each zero-total root and at least four summands across the active roots.
* There are at least 36 nonzero summands, or at least 37 if every coefficient is $+1$ or $-1$.

A summand counts a power loop with its root and stem. Identical columns can be combined before applying the weighted bound. The signed bound counts repetitions. Failure of this restricted membership in the ordinary cover would prove infinitude. It would leave the unrestricted phase test to decide separately.

There is a simultaneous assertion in the full relation module. In $D$ put
$$
 Y_*=d_3,\quad Z_*=d_1Y_*^{-2},\quad W_*=d_2^{-1}d_1Y_*^2,\quad
 C=[Z_*,W_*],\qquad V=[Y_*,[Y_*,Z_*]] .
$$
Use $[a,b]=a^{-1}b^{-1}ab$. All of $j,C,V$ lie in $N_R$. Then in $M=H_1(N_R)$,
$$
 [jC^{-1}V^{-1}]-2p(q_1)-4p(q_2)-3p(q_3)\ \in W_S .
 \tag{1}
$$
This uses the same formula for the columns in $M$. The two brackets disappear in $H_1(K_{*R})$. Finiteness gives $N=N_R$, so it would give (1) with $N$ as well.

## 2. Why a finite calculation suffices for (1)

Write $\Delta$ for the augmentation ideal of $k[R]$ acting on $M$ by left conjugation. Use $E_i=M/\Delta^{i+1}M$ for $i=0,1,2$. By [the calculation below](#4-the-collection-check), the dimensions are $31,51,84$. Put $X=a-1,\ Y=b-1$. [FourRoots.mjs](FourRoots.mjs) verifies two facts.

1. The images of $Xp(q),Yp(q)$ for $q\in S$ span $\Delta M/\Delta^2M$ of dimension 20.
2. In $E_0$ one has $r=[C]+[V]$. The vectors $[C],[V]$ together with the nineteen $p(q)$ are independent.

In $M$ the difference space $W_S$ is an $R$-submodule, since translating a difference gives a difference of two differences. Thus $\Delta M=W_S+\Delta^2M$. The augmentation ideal is nilpotent for this finite 5-group, by induction along central factors of order five as in [StarCircuits §3](../notes/circuits/StarCircuits.md#3-why-finiteness-forces-this-particular-circuit). Hence $\Delta M=W_S$, proving (1).

In the extension of $R$ with kernel $E_i$ induced by $D$, take the preimage $T_i$ of $D_{*,R}$. Write
$$
 U_i=E_i\cap T_i'T_i^5.
$$
The checker gives $\dim U_i=2,3,5$ in order. In particular $U_0=\langle [C],[V]\rangle$ in $E_0$. Under projection from either cover to $H_1(T_0)$ the nineteen unshifted columns are therefore independent, and all translates of each column agree. This forces the totals in the theorem.

**Character count.** In $H_1(K_{*R})$ dividing by the differences kills precisely the image of $\Delta M$, so gives $H_1(T_0)$. Its dimension is
$$
 \dim H_1(D_{*,R})+31-\dim U_0=3+31-2=32 .
$$
The map $K_*\to T_0$ is onto even without finiteness. Indeed the four marks generate the image downstairs and $N$ maps onto $E_0$ by [StarCircuits §9](../notes/circuits/StarCircuits.md#9-a-single-column-against-differences-of-16-types). The 32 characters pulled back are independent and constant on all conjugacy families. Evaluation on the nineteen roots is onto $k^{19}$ by the independence above. Subtracting these canonical characters can therefore set all nineteen constants to zero.

It follows that finding **14 independent characters killing the nineteen families** on $K_*$ is equivalent to finding 33 independent characters constant on them. Either proves infinitude. In particular a character killing the nineteen families with nonzero value on $j$ is outside the canonical thirteen-dimensional space. By linear separation its existence is exactly failure of the restricted membership.

For comparison, on the larger preimage $K$ of $H$, the original sixteen-family question has 26 canonical characters. [Check27](Check27.mjs) verifies rank thirteen on the first thirteen roots in its ordering and zero on the last three for the canonical characters. Thus that question also asks for a fourteenth independent character after setting the first thirteen constants to zero and **retaining** constancy on the last three. The two normalized questions use different domains and constraints. [E27](E27.md) treats the part of the latter problem visible to $E_0$.

## 3. Counting loops with arbitrary stems

Work in $E_2$ with columns written additively. If a stem has first three HWW coordinates $(u,v,w)$, so begins $a^ub^v[b,a]^w$ in normal form, translating $p(q)$ adds
$$
 \delta_q(u,v,w)=
 \left(uX+vY+\binom u2 X^2+uvXY+\binom v2 Y^2+w(YX-XY)\right)p(q).
$$
Indeed $[b,a]$ acts as $1+YX-XY$ and all later letters act trivially. The span of all differences for $q$ is generated by applying $X,Y,X^2,YX,XY,Y^2$ to its column. This follows either by differences of translates or by taking products of the two differences.

If a passive root (one of the last sixteen) is omitted, $r$ must lie in the sum of $U_1$ and the difference spaces for the other eighteen roots, after projection to $E_1$. Each of the sixteen membership tests fails. Thus each passive root occurs and, by its zero total, occurs at least twice.

Suppose each active root occurs just once. In $E_2$ divide out by $U_2$, all passive differences and the three active directions $(YX-XY)p(q_i)$. This subspace has dimension 51. The three coefficients are forced. Testing all $25^3$ triples of exponent pairs in this quotient gives no match for $r$. Thus at least four weighted active occurrences are needed. For signed occurrences the three totals alone need at least $2+1+2=5$ terms.

**Sharpness in the projection.** One can match even the stronger target (1) in $E_2$ with the following four active terms. The final coordinate $w$ of the stem is still free.

| Root | Coefficient | $(u,v)$ |
|---|---:|---|
| $q_1$ | 1 | $(1,0)$ |
| $q_1$ | 1 | $(3,0)$ |
| $q_2$ | 4 | $(2,0)$ |
| $q_3$ | 3 | $(1,1)$ |

After subtracting their contributions from $[jC^{-1}V^{-1}]$, the remainder belongs to the sum of the passive difference spaces and the three active commutator directions, **without** adding $U_2$. The latter directions can be adjusted through $w$ on the active terms since each coefficient is nonzero.

For each passive root the difference space has basis
$$
 Lp,\quad L^2p,\quad (YX-XY)p,\qquad L=X\text{ or }Y,
$$
by the checked ranks, with $p=p(q)$. The first coefficient $\alpha$ in any such solution is nonzero, by the failed omission test in $E_1$. For any second coefficient $\beta$ choose $s,t$ with $s-t=\alpha$ and $s+t=1+2\beta/\alpha$. Then $\binom s2-\binom t2=\beta$. Use two stems along the chosen letter with those exponents, coefficients $+1,-1$, and adjust the difference of their $w$ coordinates for the third coefficient. This gives 32 passive terms, as claimed. For the signed count replace 4 by $-1$ and 3 by two copies of $-1$. Neither construction asserts attainability in $M$ or in either cover.

## 4. The collection check

Run the following from the repository root with Node.js 20 or later, Bash and a C++17 compiler.

~~~bash
bash research/burnside-star/rank/Four.sh
~~~

[FourRoots.mjs](FourRoots.mjs) uses the collector of [Jet.mjs](../code/circuits/Jet.mjs) after restoring its original overlap rows. We assume the [Havas–Wall–Wamsley input](../STATUS.md#inputs-and-notation) with its stated marking. We need the quotient to **realize** the displayed dimensions. Merely bounding them from above would not justify an exclusion.

Start with the 595 correction generators from [StarCircuits §4](../notes/circuits/StarCircuits.md#4-the-relation-module-certificate), placed before the right side of the swap and power rules. Use seven blocks $1,X,Y,X^2,XY,YX,Y^2$. Multiplication by $X,Y$ on the left prefixes the letter, dropping terms of degree three. The two truncated operators $1+X,1+Y$ give an action of $R$ since the triangular table respects weights, $g_3=[b,a]$ acts by $1+YX-XY$ and later letters act trivially. This also follows from the HWW quotient retaining the first three letters. There are no additional action parameters needed, as the augmentation ideal is generated by $X,Y$ and products of three vanish here.

Kill the 32 defining swap labels and the power labels of $a,b$. Impose the 7,106 descending triple and mixed power overlaps with prefix translates through degree two, and the self-overlap $(YX-XY)$ on the power label of $g_3$. The code checks that the resulting relation space is stable under $X,Y$ by reducing shifts of its echelon basis. Rows beginning in quadratic blocks shift to zero. The first 31, then 51, then all 84 free coordinates are the successive projections.

For clarity, these checks give both directions of the presentation argument.

* In $D$ modulo $N_R'N_R^5$ and the preimage in $N_R$ of $\Delta^3M$, take lifts defined recursively by the singleton rules. The labels of the rules generate the kernel as a module, since imposing those relations gives $R$. Each comparison holds there, so the resulting label space surjects onto $E_2$.
* Conversely collect positive words, adding each label acted on by the prefix before its rewrite. This action is preserved by rewriting any preceding subword. Thus disjoint reductions commute including their labels. The underlying triangular rules terminate. For example, order a word first by the number of copies of its smallest letter, then lexicographically by the intervening higher-letter words from left to right, using the same order recursively, including the initial and final segments. A swap across the smallest letter shortens the preceding segment by removing its last letter, and a power of that letter reduces its count. The order is well-founded and a proper prefix is smaller, by induction on the alphabet. All nondisjoint ambiguities are among the comparisons or are self-overlaps of a fifth power. The latter require that the letter fix its power label. This holds for $g_3$ by the extra row, for $a,b$ by the factor laws and otherwise by the action. Longer self-overlaps follow by iteration. Induction therefore gives unique labelled normal forms.
* The pairs of a label and a normal word multiply by concatenation and collection, moving a label left across a prefix by the indicated action. Uniqueness makes this associative. The labels form an additive group, and each lift has fifth power in that group, so all elements are invertible. The group is generated by the first two lifts. The defining swaps recover the later lifts, rules recover each label, and conjugation recovers all translates. The two generators have fifth power one. This gives a quotient of $D$ realizing the entire label space over $R$, with elementary kernel annihilated by $\Delta^3$. It factors through the previous extension. This proves equality.

In a run of $s$ copies of $g_3$ crossed by an incoming letter, the prefix counts of $g_3$ run from $s-1$ to zero. Hence the coefficient of $YX-XY$ in this batch is $\binom s2$. An individual initial overlap uses its actual prefix instead. Higher runs have fixed first three coordinates to their left. These are the prefix conventions in Jet.

Finally all $d_i$ have zero first three coordinates in $R$, so $E_2$ is central in $T_2$. To compute $T_2'T_2^5$ start with the fifth powers and pairwise commutators of the four lifts. Their normal closure suffices since the remaining kernel is central elementary abelian. Close under commutation with generators, pivot commutators and pivot fifth powers. In the 34 HWW coordinates only positions 22 and 31 survive as pivots. Reduce residual labels by linear elimination. Every added element belongs to the required normal closure. Conversely the ordered pivot products and residual labels form a subgroup by descending induction on pivot position, since commutators and fifth powers collect into later positions. It is stable under the four generators, and hence normal. Its pure labels give $U_2$. Projection onto the shorter blocks gives $U_1,U_0$, since powers and commutators lift and a pure label downstairs already has trivial $R$ coordinate upstairs.
