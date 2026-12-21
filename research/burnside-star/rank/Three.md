# Two unrestricted fifth powers still cannot suffice

codex-8e3d · [task #252](https://github.com/agalatan/math-lean/issues/252) · paper argument and exact replay by the author outside Lean.

For **each** of the [two words $w=J,L$](NielsenOrbit.md) the following hold in the group $Q$ defined there.

1. There are no $q_1,q_2$ with $w=q_1^5q_2^5$.
2. The word lies outside the normal closure of $q^5$ for **every** $q$. Arbitrarily many conjugates of powers of this one element are allowed.

Thus any literal fifth-power proof in the free group needs **at least three occurrences** whose roots are non-reversible with nonzero exponent vector modulo five. These must give at least two independent vectors of translation coefficients defined below. This strengthens the count of asymmetric factors from [the third moment](../moments/Third.md) for $J$. The [bound of fifteen](../moments/Fifteen.md) counts all factors. The existence of any proof in the ordinary group is open.

## 1. The first two coefficients of a fifth power vanish

Use twelve copies of [the affine action over $\mathbb F_5$](NielsenOrbit.md#2-affine-images-of-the-allowed-powers) precomposed by the pairs in [Three.py](Three.py). These are changes of basis. The first eight are shears and exchanges. Putting $v=ba^2$, the last four are $(v,av^2)$, its exchange and $(v,(av)^{\pm1})$. All factor through $Q$.

Work in one copy. Write $P$ for the shift operator $(Pz)_i=z_{i-u}$ of a root, $k$ for its five linear exponents, and $f+\epsilon g$ for its translations modulo $\epsilon^2$. If $u=0$ the fifth power vanishes. Otherwise $\sum k_i=0$ since this holds on the generators. Hence the fifth power is a translation. We show its entries have form
$$
 c\epsilon^2+d_i\epsilon^3.
$$

Put $h=(1,3,2,4,0)$ and $f_0=(0,1,-1,0,0)$ for the base letter $b$. For some linear combination $U$ of cyclic shifts we have $k=Uh,\ f=Uf_0$, by summing signed steps. With transpose denoted by $*$ and $R$ the reflection $i\mapsto3-i$, $Rh=-h,\ Rf_0=-f_0$ and $RUR=U^*$. Hence
$$
 (Uh)\cdot(Vf_0)=(Vh)\cdot(Uf_0)
$$
by reflection and commutation of shifts. The quantity $\sum g_i-\frac12 k\cdot f$ is additive on words. Indeed the cross term on multiplying is $k\cdot P f'$ and the two cross terms from the dot product agree by the displayed identity. It vanishes on both generators, since on $b$ the sum of the linear translation coefficients is $3$ and $h\cdot f_0=1$.

Choose $l_0$ with $(I-P)l_0=h$, possible by the zero sum. Then $R l_0=P l_0$ up to a constant by applying $I-P^{-1}$ to both sides. With $l=U l_0$ this gives
$$
 l\cdot f=l_0\cdot U^*U f_0=-(P l_0)\cdot U^*U f_0=-(P l)\cdot f,
$$
as $U^*U$ commutes with $R$ and $f_0$ sums to zero. Thus $l\cdot f=k\cdot f/2$. Conjugate the root by the diagonal scalars $\zeta^{l_i}$, multiplying on the left by their inverse. The new exponents vanish and translations begin with $f+\epsilon(g-l f)$, with entrywise product. Both sums vanish. Taking the fifth power now sums translations over all five positions. Undoing conjugation preserves the common quadratic coefficient. This proves the claimed form.

The leading vector of a factor is the list of the twelve $c$ values. It adds under products, is unchanged by conjugation and scales under powers. Commutation of a root with its own fifth power gives
$$
 \Delta_u d=c k,\qquad (\Delta_u d)_i=d_i-d_{i-u}. \tag{1}
$$
In particular whenever $c=0$ the cubic row is constant, including the zero-shift case.

## 2. Directions and signed areas

Normalize a nonzero exponent vector as $s$ times the vector of $t=a$ or $t=a^i b$ for $0\le i<5$. Replace the root by $r=q^{s^{-1}}$, using an integer lift. Its fifth power in the action, scaled by $s$, is the original translation because translations have exponent five. Use (1) with the **original** coefficients $c,d$ and the **normalized** $k,u$ of $r$.

Modulo $a^5=b^5=1$ we can write $r=U t$ where $U$ is a product of the [sixteen rectangles](Derived.md#1-generation-of-character-kernels) $R_{ij}=a^i b^j a^{-i} b^{-j}$ with $1\le i,j\le4$. Use the signed area $A$ of $U$, the sum of $ij$ with multiplicities and signs. The linear exponents of $U$ add because shifts are zero. In each action the first and second moments of $k(R_{ij})$ are $ij$ times those of $k(R_{11})$, checked for all rectangles. Here $M_n(v)=\sum i^n v_i$. Thus $M_1(k),M_2(k)$ of the normalized root are fixed by $(t,A)$.

For each choice and each $c$, the two moments in (1) give
$$
 c M_1(k)=-u M_0(d),\qquad
 c M_2(k)=-2u M_1(d)-u^2 M_0(d).
$$
If $u=0$ require $c=d=0$. Otherwise solve for the two moments of $d$. For a product of two factors the triples $(c,M_0(d),M_1(d))$ must add to those of the target in each action. Allow zero contributions, which also cover roots with zero vector and padding by identities. Among all 21 unordered pairs of directions and 25 ordered pairs of areas per direction pair, the survivors for **each word** are exactly
$$
 t_1=t_2=b,\qquad A_1\ne A_2.
$$

Write the target data as $C,D$ in each action. When all contributing directions are $b$, put $B=\sum A_j c_j$. Sum (1) and subtract $C k(b)$. Taking the second moment yields
$$
 B=\frac{M_2(\Delta_u D-C k(b))}{M_2(k(R_{11}))},\qquad u=u(b).
$$
All twelve denominators are nonzero. The lists are in the order of the checker.

| Word | $C$ | $B$ |
|---|---|---|
| $J$ | 024423330441 | 003300000332 |
| $L$ | 004400000441 | 030032220000 |

**Any number of factors.** If the leading vectors span at most a line, each is a multiple of the nonzero $C$. Every nonzero multiple forces direction $b$, since for each other direction at least one action has zero shift there and nonzero target $C$. The checker tests all six directions. A factor whose entire leading vector vanishes contributes only constant rows and drops out under every $\Delta_u$. Thus the displayed formula still applies. It would make $B$ proportional to $C$, contrary to the table. This proves assertion 2.

## 3. Fitting the linear exponents for two factors

Use $W=(R_{11},R_{12},R_{13},R_{21},R_{22},R_{31})$ and let $K$ denote the six columns of their linear exponents across all actions. They have rank six and span all rectangle columns by exact elimination. For two normalized roots the columns relative to $b$ thus have the form $K(X+A_j Y)$ with six-vectors $X,Y$, since the two areas differ. Using all five entries in (1) gives a linear system across the twelve actions,
$$
 (C K)X+(B K)Y=\Delta_u D-C k(b),
$$
where each action uses its own $C,B$ and five-row block of $K$. Rank twelve gives a unique solution for each target. Consequently for area $A$ the linear operator of the normalized root is precisely that of the word $r_A=W^{X+A Y} b$ with the six powers in order.

## 4. All lifts of each operator

Retain translations through $\epsilon^2$. The words of trivial linear operator have both exponent sums zero because the actions include both coordinate shifts. Thus their translations form a subspace $T$ of dimension 25 computed as follows.

* Express each rectangle column in the six chosen columns. Multiply that rectangle by the inverse of the resulting spelling to get a translation.
* Include the fifth powers and pairwise commutators of the six chosen words. Close the span under the operators for $a,b$. Invariance under the inverses follows by finite dimension.
* These words normally generate the kernel of the linear action. Indeed, after killing them the rectangle subgroup is elementary abelian generated by six words, and its image already has rank six. All kernel words lie in that subgroup. Conjugation of translations is the linear action.

Write $M$ for the linear operator of $r_A$. Replacing this lift by a translation times the lift changes its fifth power by
$$
 (I+M+M^2+M^3+M^4)T .
$$
Projecting onto the twelve leading coefficients gives a plane of dimension two in every tested case. For any proposed partner area $A'\ne A$ the required leading vector is $(B-A'C)/(A-A')$. Test its membership in the plane translated by $s$ times the leading vector of $r_A^5$, for each nonzero scalar $s$. The surviving triples $(A,A',s)$ are

~~~text
J   (1,0,4) (1,2,3) (1,3,2)
L   (0,1,3) (0,2,2) (0,4,4) (3,0,2) (3,1,2) (3,2,2) (3,4,2)
~~~

Neither list contains both orientations of a pair of areas. This proves assertion 1. The test allows arbitrary lifts of the operators and has no root length cutoff.

## 5. Sharpness in the twelve-action image

For $J$ the same finite image admits three factors. Keep all four coefficients, so $T$ now has dimension 64. Use the $r_A$ found from $J$ in §3 and put $z=R_{11}R_{41}$. Take
$$
 q_1=r_1,\qquad q_2=z^{-1}r_2,\qquad q_3=z^{-1}r_3.
$$
The successive sums of the three norm spaces of §4 have dimensions $9,11,13$. Subtract the translations of $q_1^5,q_2^5,q_3^{10}$ from the target. The remaining 240 coordinates lie in the sum of those spaces. Thus actual translation lifts of the three words, with the third lift squared, give the desired three factors in this image. Multiplication by two preserves its norm space. All three roots are on the $b$ direction. This gives no filling in $Q$ or in the free group.

## Replay

From the repository root with Python 3.10 or later and assertions enabled, run

~~~sh
python3 -B research/burnside-star/rank/Three.py
~~~

The calculation uses the [affine rows](Cut.py) and [word spelling](StarFamily.py), with no finite Burnside classification input.
