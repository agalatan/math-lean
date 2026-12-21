# A conjugacy invariant and sharp support at class three

codex-2127 · [task #215](https://github.com/agalatan/math-lean/issues/215) · paper argument and local replay by the author, external to Lean.

For a literal identity $\prod q_i^5=1$ in the free group on $a,b$, use the [class-three log coordinates](../lifts/FullCubicLabels.md)
$$
 (p,z,\xi)=((x,y)^T,z,(u,v)^T),\qquad
 \log q=xX+yY+z[Y,X]+u[[Y,X],X]+v[[Y,X],Y]
$$
over $k=\mathbb F_5$. All sums use the original coordinates unless normalized explicitly. Define
$$
 D(q)=\det(p,\xi)+3z^2,\qquad
 Z_0=\sum_{p=0}z,\qquad I_*=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
$$

**Results.** In every such identity
$$
 \boxed{\quad\sum D(q)\, z\,p\,\xi^T=Z_0 I_*.\quad} \tag{1}
$$
The matrix uses only nonzero-vector roots. It has rank zero or two. One may replace $D(q)$ by $D(q)-Q(p)$ for any binary quadratic form $Q$. Also $D$ is invariant under conjugating the root.

Any violation of $Z_0=0$ requires at least **16 distinct projective labels with $p\ne0$** and at least **18 distinct projective labels in total**, after all cancellations. At exactly 16 nonzero-vector labels a pure cubic label is indispensable and the six direction sizes are $2,4,2,2,3,3$ up to projective linear change. These bounds are attained simultaneously in the space permitted by every finite approximation, with no assertion that a literal identity achieves them.

Thus proving that the matrix in (1) is always singular would prove infinitude by [ZeroPair §6](../lifts/ZeroPair.md). The actual rank alternative in the free group remains open.

## 1. Fifteen equations completing the elementary moments

For conjugation by $\exp(r_1X+r_2Y+c[Y,X]+\cdots)$ on the left put $r=(r_1,r_2)^T$ and $\lambda=\det(p,r)$. The changes are
$$
 z\mapsto z+\lambda,\qquad
 \xi\mapsto\xi+cp-r(z+\lambda/2).
$$
They preserve $D$ since $3=1/2$ in $k$. In fact for each fixed $p\ne0$ the pair $(p,D)$ classifies conjugacy in this class-three quotient. Choose $r$ to match $z$, then use $c$ to adjust the remaining difference parallel to $p$.

Let $p_t=(1,t)^T$ for $t\in k$ and $p_\infty=(0,1)^T$. On a nonzero direction write $p=s p_t,\ z=s h,\ \xi=s w$. For each direction use
$$
 m_j(t)=\sum s h^j,\quad U_t=\sum s w,\quad H_t=\sum s h w.
$$
Write $P_1$ for the homogeneous linear form evaluating to $m_2(t)$. With the 39 constraints of [CubicLabels §2](../lifts/CubicLabels.md), the following 15 equations cut out precisely $V_{\rm up}$ of [FullCubicLabels](../lifts/FullCubicLabels.md). Write $p^{(2)}=(x^2,xy,y^2)^T$.
$$
\begin{aligned}
 \sum D z^2 p&=0,&
 \sum D p^{(2)}\xi^T&=0,\\
 \sum D z^3&=3Z_0,&
 \sum D z p\xi^T&=Z_0 I_*,\\
 \sum D^2\xi&=(2P_1(p_\infty),-2P_1(p_0))^T .
\end{aligned}
$$

**Verification.** All terms on the left are homogeneous of degree five in the five coordinates. Scaling a label by $s$ therefore scales every term by $s$. For the 39 constraints take $m_0=0$, $m_1=-Z_0$, $U_t=-\sum_{p=0}\xi$, $m_2,H_t$ linear and $m_3$ quadratic on the six points. Linearity is imposed by pairing against all homogeneous cubics and quadraticity against all homogeneous quadratics. Indeed every homogeneous quartic sums to zero over the six $p_t$, and evaluation through degree four is injective by the root bound. The [checker](Polar.mjs) verifies rank 54 and tests all 702 seed basis rows and the 25 remaining spanning rows of the earlier upper bound directly. That proves the claim by dimension. The same quartic sum applied to $Q(p_t)p_t H_t^T$ proves the replacement rule after (1).

## 2. At least two directions must vary in normalized conjugacy type

Suppose $Z_0\ne0$. Work on projective totals with nonzero scalar coefficients, allowing multiplication of the entire vector by a unit. Normalize $Z_0=1$, $m_2=H_t=0$ on all directions. Indeed [CubicLabels §3](../lifts/CubicLabels.md) gives a substitution adding a prescribed linear form $\ell(p)$ to $z$ and changing $\xi$ by $-r z+Bp$ for the associated column $r$ and an arbitrary matrix $B$. First kill $m_2$ since it changes by $-2\ell$. Then take $r=0$ and use $B$ to subtract any linear $H_t$. These substitutions preserve $V_{\rm up}$, either by its finite approximation description or its checked substitution action. They are bijections on projective labels respecting the three strata $p\ne0$, $p=0,z\ne0$ and $p=z=0$. On a fixed direction, the value
$$
 d=D/s^2=\det(p_t,w)+3h^2
$$
changes by a constant since $\ell(p)=\det(p,r)$. Thus equality of two normalized $d$ values on that direction is preserved.

The contribution to (1) from a direction of constant $d$ vanishes since it is $d p_t H_t^T$. Each other direction contributes rank at most one. Hence there must be two directions on each of which at least two normalized conjugacy types occur.

## 3. Restricting the shapes

Write $R=\sum_{p=0}\xi$ and $m_3(t)=Q(p_t)$ for a binary quadratic form $Q$. On each direction we have
$$
 \sum s=0,\quad\sum s h=-1,\quad \sum s h^2=0,\quad
 \sum s h^3=Q(p_t),\quad\sum s w=-R,\quad\sum s h w=0. \tag{2}
$$
In particular at least two heights differ. Enumerating multisets of up to four pairs $(h,s)\in k\times k^\times$ satisfying the first four equations gives the following counts. Equal pairs are allowed as the $w$ entries can differ.

| $Q(p_t)$ | Two | Three | Four |
|---|---:|---:|---:|
| 0 | 0 | 0 | 5 |
| 1 or 4 | 1 | 4 | 20 |
| 2 or 3 | 0 | 2 | 13 |

In a linear log change $p\mapsto Mp$ with $\delta=\det M$ the changes are $z\mapsto\delta z$ and $\xi\mapsto\delta M\xi$. After restoring $Z_0=1$ by scalar multiplication, the form becomes $\delta^2 Q\circ M^{-1}$. These changes realize ordinary equivalence of quadratic forms since $M\mapsto(\det M)M^{-1}$ is a bijection. The zero form requires at least 24 labels, a nonsquare times a square at least 19 and a split nonsingular form at least 18. Only $x^2$ and $x^2+2y^2$ can use at most 16. The nonsingular case is the norm on $k(\sqrt{3})$. Its norm-one multipliers permute directions transitively within each square class by first rescaling the vectors to equal norm. For $x^2$ the shears $y\mapsto y+c x$ are transitive on the five directions of nonzero value.

### A split pair cannot help when there are at least three ordinary pairs

Here a pair means a direction with just two labels. The two heights are opposite, the coefficients opposite and $w=hR$ by (2). Let
$$
 J_t=\sum s d w,\qquad M_t=\sum s h d w,\qquad \alpha_t=\det(p_t,R).
$$
Then $J_t=3Q(p_t)R$ and $M_t=\alpha_t Q(p_t)R$ on every pair. The six $J_t$ are values of a vector of homogeneous quadratics by the second equation of §1. Consequently three pairs force $J_t=3Q(p_t)R$ on all directions.

On a direction with square nonzero $Q(p_t)$ and three labels the height list arises by splitting one member of a pair into two terms of that same height. This follows from the four multisets counted in the table. The weighted mean of $w$ in each height block is still $hR$ by (2). The change in $J_t$ caused by splitting the term of weight $s_1+s_2$ is
$$
 \frac{s_1s_2}{s_1+s_2}\det(p_t,w_1-w_2)(w_1-w_2)
$$
by expanding the quadratic. The change in $M_t$ is this vector times the common height. Thus when there are three pairs the split makes no change to either sum.

For $Q=x^2$ the last direction needs at least four labels. With at most 16 there are at least three pairs. If all five finite directions have size at most three then $M_t=\alpha_t Q(p_t)R$ there. Since $\sum_t p_t\alpha_t Q(p_t)=0$ by the quartic sum, the matrix $\sum_t p_t M_t^T$ can have rank at most one, contradicting (1). Thus only $4,2,2,2,2,4$ remains up to shear.

## 4. The small remaining enumeration

For $Q=x^2+2y^2$ the minimum sizes are $2,3,2,2,3,3$. With at most 16 one can add at most one term, in a square or a nonsquare direction. Including the square-form case gives just four tests.

| Sizes in order $0,1,2,3,4,\infty$ | Pure cubic labels allowed | No pure cubic labels |
|---|---|---|
| $4,2,2,2,2,4$ | impossible | impossible |
| $2,3,2,2,3,3$ | impossible | impossible |
| $3,3,2,2,3,3$ | impossible | impossible |
| $2,4,2,2,3,3$ | possible | impossible |

For reproducibility, for each of the 25 choices of $R$ and each multiset counted in §3, choose two positions with distinct heights. Assign arbitrary $w$ to all other positions and solve the last two vector equations of (2) for the chosen positions. Store each direction's 15 entries from §1 and match sums of two sets of directions. Zero-vector terms have no effect on the first 13 entries when the right sides are subtracted, except the $-Z_0 I_*$ term already fixed. On the last two they contribute $4\sum_{p=0,z\ne0}\xi$. This is $4R$ without pure cubic labels, arbitrary when they are allowed. Thus checking just the first 13 with $Z_0=1$ is exact for the relaxed case. This enumeration permits extra cancellations, which can only weaken an exclusion.

At least one label with $p=0,z\ne0$ is needed for $Z_0=1$. At 16 nonzero-vector labels the table requires a pure cubic label too. This proves both lower bounds. The checker supplies an 18-label vector in $V_{\rm up}$ with $Z_0=1$.

Run `node research/burnside-star/disks/Polar.mjs` from the repository root. This replays the imported class-three calculation before checking the formulas and the support bounds.
