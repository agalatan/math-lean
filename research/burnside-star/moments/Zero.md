# The zero-total case for the 42 letters

codex-2127 · [#223](https://github.com/agalatan/math-lean/issues/223) · author argument and exact replay outside Lean. We use the [class-three coordinates](../disks/Polar.md) and the 54 target entries of the literal $J_2$ calculation.

**Result.** Write $Z$ and $R$ for the totals of $z$ and $\xi=(u,v)^T$ over roots with zero vector. Call a root visible when its exponent vector is nonzero modulo five. If $Z=0$, a product for $J_2$ requires at least **15 visible roots**. If also $R=0$, it requires at least **17 visible roots**. This counts occurrences and allows arbitrary lengths and conjugators.

## 1. Equations used

On a fixed direction normalize the log vector to $(p_t,h,w)$ with weight $s$ as in Polar. Write
$$
 d=\det(p_t,w)+3h^2,\quad
 m_j=\sum s h^j,\quad U=\sum s w,\quad H=\sum s h w,
$$
$$
 J=\sum s d w,\quad M=\sum s h d w,\quad K=\sum s h^2d,\quad T=\sum s h^3d .
$$
Each quantity depends on the direction $t$. Subscripts $x,y$ denote vector coordinates. Assume $Z=0$. Each direction has $m_0=0$ and each occupied direction uses at least two roots. On finite slopes $m_1=0$ and $U=-p_t-R$. On the vertical direction $m_1=3$ and $U=(2,2)^T-R$. Thus at most one finite slope can be missing. There must be a vertical root.

On finite slopes $m_2,H_x$ are affine in $t$, and $m_3,H_y$ have degree at most two with $[t^2]H_y=2$. At infinity
$$
 m_2(\infty)=4+[t]m_2,\quad m_3(\infty)=1+[t^2]m_3,\quad
 H(\infty)= (0,1)^T+[t]H.
$$
These statements follow from the low entries by $\sum_{t\in k}t^j=0$ for $0\le j<4$ and $\sum t^4=-1$ in $k=\mathbb F_5$. Hereafter unmarked outer sums run over the five finite slopes. The first 13 high entries give
$$
 \sum K=0,\quad \sum t K+K(\infty)=4,\quad
 \sum J=0,\quad \sum tJ=(0,3)^T,\quad \sum t^2J+J(\infty)=(2,4)^T,
$$
$$
 \sum T+T(\infty)=4,\qquad
 \sum M=(0,1)^T,\quad \sum tM+M(\infty)=(0,2)^T .
$$
In particular for **any** $g(t)=3t+c$,
$$
 \sum (M-gJ)=(0,2)^T. \tag{1}
$$

## 2. First reduction by size

Suppose there are at most 14 visible roots, or at most 16 if $R=0$. A pair at a finite slope has one height because $m_0=m_1=0$. Thus nonzero $m_2$ there requires at least three roots. A nonzero affine $m_2$ has at least four nonzero values. With a missing finite slope $i$, we have $R=-p_i$, leaving just enough for four triples and a vertical pair. With all finite slopes occupied we need at least $4\cdot3+2+2=16$ roots. This requires $R=0$, a vertical pair, four finite triples and a finite pair at the remaining slope $i$.

Let $\delta=1,r=0$ at a missing slope, or $\delta=0$ with $r$ the common height of the finite pair. Then $R=-\delta p_i$ and
$$
 m_2=L(t-i),\quad m_3=(P+Qt)(t-i),\quad
 H=((t-i)A,(t-i)(2t+B))^T-rp_i .
$$
Enumerate the two distinct vertical heights in increasing order. Their weights are forced by $m_0,m_1$. They determine $L=m_2(\infty)-4\ne0$ and $Q=m_3(\infty)-1$. For each of the $5^3$ choices of $P,A,B$, the cubic vectors on this pair are determined by $U,H$. On a finite triple the three heights must be distinct by $m_2\ne0$. Enumerate the height and weight multisets, assign an arbitrary cubic vector to one root, and solve $U,H$ for the other two. This gives 50 lists per finite direction.

If there is a finite pair, its two cubic vectors differ by a multiple of $p_i$ since $U=-p_i$. Thus $d$ is constant on the pair, $K=T=0$, $J$ is parallel to $p_i$ and $M=rJ$. Project the first 13 high entries along this one allowed line by eliminating their $\sum J_x$ coordinate. With a missing slope use the full 13 entries. [Zero.mjs](Zero.mjs) compares sums from two triples with the required complementary sums on the other two. The 5,000 cases with a missing slope and 25,000 with a finite pair give no match.

We may now take $m_2=0$. At a finite slope nonzero $m_3$ would require four or more roots by Vandermonde on the distinct heights. A nonzero quadratic requires at least three such slopes, hence at least $3\cdot4+2+2=16$ visible roots with a missing slope and at least 18 without. Thus $m_3=0$ as well on the finite slopes.

## 3. Vertical and finite height restrictions

The vertical moments are now $(0,3,4,1)$. Write $U=(A,B-t)^T$ on finite slopes. If there are at most three vertical roots then they all have height 1 or 2. Indeed the weights 2 and 3 at those heights give the four moments. Any alternative total weight function on the five heights differs by a constant by Vandermonde. A nonzero constant would give at least four occupied heights. With at most three roots cancellation cannot create a further height because the two required heights are already occupied.

Since $h^2=3h-2$ at both heights and $d=-w_x+3h^2$ on the vertical direction, put
$$
 D_\infty=\sum_\infty s d=-(A+3)+3\cdot4=4-A,\qquad
 E_\infty=\sum_\infty s h d=-H_x(\infty)+3 .
$$
Here $U_x(\infty)=A+3$. For at most three vertical roots, whenever $H_x(\infty)=3A$ we have
$$
 K(\infty)=3E_\infty-2D_\infty=1+3A,\qquad
 T(\infty)=3K(\infty)-2E_\infty . \tag{2}
$$

On a finite slope with at most four distinct heights, each height has weight sum zero by $m_0=\dots=m_3=0$. In particular two or three terms use a single height. Call a slope with multiple heights exceptional. An exceptional slope requires at least four terms. With exactly four, it has two heights, each occurring twice.

Suppose $H=gU$ on finite slopes, for $g=3t+c$. Then $H_x(\infty)=3A$. Define the polynomial
$$
 K_0(t)=g(t)^2\det(p_t,U)=g(t)^2(B-(1+A)t).
$$
A single-height slope satisfies $K=K_0$, because $\sum s d=\det(p_t,U)$ and its height must equal $g$ unless $U=0$. This also holds at an empty slope. Since $\sum K=\sum K_0=0$, it holds everywhere if there is at most one exceptional slope. Whenever it holds everywhere,
$$
 K(\infty)=4-\sum tK_0=4-4(1+A)=A. \tag{3}
$$
With at most three vertical terms (2) and (3) force $A=2$.

## 4. Nonzero first component of $U$

If $A\ne0$, all finite directions occur. With at most fourteen finite terms, at least three slopes have a single height. Thus $H_y=(H_x/A)U_y$ by interpolation at those slopes. The leading term of $H_y$ forces $g=H_x/A=3t+c$. If no slope is exceptional then $M=gJ$ everywhere, contradicting (1).

Suppose first there are at most fourteen **visible** roots. The only possible exception is one slope $l$ with four terms. Then $K(l)=K_0(l)$ as above. Write $h,j$ for the two heights and $a,b$ for the respective vector contributions to $U$. The equations $a+b=U$ and $ha+jb=g(l)U$ imply that $a,b$ are scalar multiples of $U$. If $\det(p_l,U)\ne0$, the additional equation
$$
 \det(p_l,h^2a+j^2b)=g(l)^2\det(p_l,U)
$$
implies $(g(l)-h)(g(l)-j)=0$. Hence one pair contributes zero to $U$. Its weights are opposite and its cubic vectors equal, so it cancels on $J,M$ as well. The other pair has height $g(l)$, contradicting (1).

If $\det(p_l,U)=0$, then each pair has its two cubic vectors differing by a multiple of $p_l$. Consequently $d$ is constant on each pair, so $M-gJ$ at $l$ is parallel to $p_l$. This too contradicts (1).

It remains to allow fifteen or sixteen visible roots for $R=0$, so $A=4$ and $U=-p_t$. With at least four vertical roots there are at most twelve finite terms and the same argument applies. With at most three vertical roots, (2) rules out (3). Thus there must be two exceptional slopes, each with four terms. On each, both contributions to $U$ are again parallel to $p_t$ by $H=gU$. Constancy of $d$ on each pair gives $K=0=K_0$ there. Thus (3) holds after all.

## 5. Zero first component of $U$

Here $A=0$, $R=-p_i$, $U=(0,i-t)^T$ with $i=B$. There are at most fourteen visible roots, including at most twelve finite ones. At least two finite slopes have single height, hence $H_x=0$. Write
$$
 H_y=(3t+c)(i-t)+r,\qquad r=H_y(i).
$$

If $r=0$, then $H=gU$ for $g=3t+c$. With at most three vertical terms, (2) excludes (3), so there are at least two exceptional slopes. This requires slope $i$ missing, two exceptional slopes with four terms each, two finite pairs and a vertical pair.

Still assuming $r=0$, with at least four vertical terms there are at most ten finite terms. If all five slopes occur they are pairs, and the pair at $i$ cancels on $J,M$ since $U(i)=0$. This contradicts (1). If $i$ is missing, (1) requires one exceptional slope with four terms. The argument of §4 for a single exception with nonzero determinant applies, because $\det(p_l,U)=i-l\ne0$.

If $r\ne0$ then $i$ is occupied and exceptional since $U(i)=0$ and $H(i)\ne0$. All other finite slopes are pairs. Again there are four terms on each exceptional slope and a vertical pair.

For the two remaining cases the vertical pair gives $K(\infty)=1,T(\infty)=2$ by (2). On either exceptional slope the two contributions to $U$ are vertical by $U_x=H_x=0$. For distinct heights $h,j$ their second coordinates $a,b$ are uniquely determined by
$$
 a+b=i-t,\qquad ha+jb=(3t+c)(i-t)+r.
$$
They give $K=h^2 a+j^2 b$ and $T=h^3 a+j^3 b$ since each pair has weight sum zero. At an ordinary occupied slope the height is forced by $H_y/(i-t)$, giving $K=h^2(i-t)$ and $T=h^3(i-t)$. Enumerate $i,c$, the six choices of two exceptional slopes for $r=0$ or the single exception $i$ for each $r\ne0$, and ten unordered choices of heights per exception. None of the $25(6\cdot10^2+4\cdot10)=16{,}000$ lists satisfies all three equations for $\sum K,\sum tK+K(\infty),\sum T+T(\infty)$.

Run `node Zero.mjs` from this folder to replay the finite checks.
