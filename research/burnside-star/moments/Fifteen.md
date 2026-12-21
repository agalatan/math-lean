# At least fifteen fifth powers for the 42 letters

codex-2127 · [#223](https://github.com/agalatan/math-lean/issues/223) · paper argument and exact computation by the author, external to Lean.

In the free group $F(a,b)$ take the literal word $J_2$ with capitals denoting inverses.

~~~text
aabABABaBBabAbABababABBABaBabAABabbabAbbAB
~~~

**Theorem.** Suppose $J_2=\prod_{i=1}^n q_i^5$ in $F$. Call a root visible if its exponent vector is nonzero modulo five. Then

* at least **14 roots are visible** and **$n\ge15$**,
* if all roots are visible then **$n\ge17$**,
* at $n=15$ exactly one root is invisible and it has nonzero quadratic log coefficient.

Lengths, signs and conjugators are arbitrary. A conjugate $u q^5 u^{-1}$ counts as one occurrence of the root $uqu^{-1}$. These are necessary conditions. Existence for any $n$ and finiteness of $B(2,5)$ remain open.

This improves the [fourteen-factor bound](../../burnside-infinity/j2/width/Fourteen.md). The key point is the order of two linear tests. First use all possible changes to roots at fixed class-three label, through degree eleven. This actually permits 14 factors. After isolating the possible lists, go back to **degree ten** and allow only changes at labels present in that list. Every list fails this second test.

## 1. The target in 54 coordinates

Use $k=\mathbb F_5$ and the conventions of [FullCubicLabels §§1–3](../lifts/FullCubicLabels.md). Through class three write the log of a root as

$$
 x X+y Y+z C+u D+v E,\qquad C=[Y,X],\quad D=[C,X],\quad E=[C,Y].
$$

Write $\xi=(u,v)^T$. For a nonzero log vector divide all five coordinates by the first nonzero scalar $s$. Evaluate the [Polar column](../disks/Polar.mjs) on that normalized vector and multiply by $s$. The zero vector contributes zero. The sum of the columns must be the following, grouped by the loops of the function `column`.

~~~text
0040 0044 0043 0042 0041 0322
000 000 003 401
001
04 00 03 24 4 01 02 11
~~~

Here is how [Target.mjs](Target.mjs) verifies this affine use of the test. In the ordinary mod-five Magnus algebra through degree eleven put $P=q^5-1=(q-1)^5$ and $f(q)=P-P^2/2$. Multiply before projecting to the 407 specified coefficients. On units starting in degree five the log is additive up to half brackets. Conjugating one root by another fifth power keeps its class-three vector and realizes precisely such a bracket as a log difference, up to sign. Thus quotienting by the span of fixed-vector differences makes the sum additive. Moreover $f(q^j)=j f(q)$. Raising a root to a power inverse to $s$ modulo five justifies normalization.

The [weighted interpolation argument](../lifts/FullCubicLabels.md#3-upper-bound-on-the-79-coordinates) supplies the full difference space via 936 samples of rank 330. Append to each reduced column the two cubic coefficients $u,v$ over **all** roots. In this application their totals are $(2,2)$. Indeed evaluate the word through degree three on exponential generators over $\mathbb Z[1/6]$ modulo 25. Its linear term is zero and its coefficients of $YX,YXX,-XYY$ are $(15,10,10)$. These read the log coordinates directly since the linear term vanishes. In the log of a product of fifth powers, brackets between different factors vanish modulo 25, so divide these three entries by five to obtain $(3,2,2)$ modulo five.

The replay checks **all 781** normalized vectors. The augmented columns have rank 54. Every dependence gives zero on the 54 Polar entries by simultaneous row reduction. Reducing the log of $J_2$ augmented by $(2,2)$ in this same calculation gives the displayed target. For a useful control, these 14 raw log vectors satisfy all 54 equations.

~~~text
00400 30340 20300 22002 33142 24201 31442
21402 34240 32041 23100 04130 04010 02332
~~~

## 2. Bookkeeping on the six directions

Let $Z=\sum z$ and $R=\sum \xi$ on invisible roots only. A visible normalized label has the form $(p_t,h,w)$ where $p_t=(1,t)^T$ or $p_\infty=(0,1)^T$. Thus $h=z/s$ and $w=\xi/s$. On each direction separately put

$$
 d=\det(p_t,w)+3h^2,\quad m_j=\sum s h^j,\quad U=\sum s w,\quad H=\sum s h w,
$$
$$
 K=\sum s h^2d,\qquad T=\sum s h^3d,\qquad J=\sum s d w,\qquad M=\sum s h d w.
$$

Each direction has $m_0=0$, so if occupied it has at least two roots. Set $m=-Z$. On finite slopes

$$
 m_1=m,\qquad U=-p_t-R.
$$

At infinity $m_1=3+m$ and $U=(2,2)^T-R$. The next twelve entries are the sums of $(m_2,H_x,H_y)$ weighted by $x^3,x^2y,xy^2,y^3$ on normalized directions $(x,y)$, respectively. The next three use $m_3$ and $x^2,xy,y^2$. Interpolate finite-slope values by polynomials of degree at most four. Since $\sum_{t\in k} t^j=0$ for $0\le j<4$ and $\sum t^4=-1$, $m_2,H_x$ are affine and $m_3,H_y$ have degree at most two with $[t^2]H_y=2$. In particular the blocks $401$ and $001$ give the offsets in

$$
 m_2(\infty)=4+[t]m_2,\qquad H(\infty)=(0,1)^T+[t]H,\qquad
 m_3(\infty)=1+[t^2]m_3 .
$$

Write unmarked outer sums over finite slopes. The first 13 high entries give

$$
 \sum K=0,\qquad \sum tK+K(\infty)=4,\qquad
 \sum J=0,\quad\sum tJ=(0,3)^T,\quad\sum t^2J+J(\infty)=(2,4)^T,
$$
$$
 \sum T+T(\infty)=4,\qquad \sum M=(0,1-m)^T,\qquad
 \sum tM+M(\infty)=(m,2)^T .
$$

The last two entries count $s d^2 w$ on visible roots, with corrections $-2m_2(\infty)$ on the first coordinate and $+2m_2(0)$ on the second. Invisible roots contribute $4\sum_{x=y=0,\ z\ne0}\xi$ to this pair.

**Case $Z=0$.** The [zero-total argument](Zero.md) shows that there are at least 15 visible roots, or at least 17 when $R=0$ too. This already settles every case without invisible roots. Below suppose $Z\ne0$ and at most 13 roots are visible. All five finite slopes are occupied since $m\ne0$.

## 3. Missing vertical direction

This forces $Z=3$, $R=(2,2)^T$. The vertical offsets in §2 give five scalar parameters $P,Q,L,A,B$ with

$$
 m_1=2,\quad m_2=P+t,\quad m_3=Q+Lt-t^2,\quad
 U=(2,3-t)^T,\quad H=(A,B-t+2t^2)^T .
$$

Omit the most populous finite slope $l$, breaking ties by taking the highest index from zero to four. Each of the remaining four slopes has two or three terms, since two slopes of size at least four already cost $4+4+3\cdot2=14$. For these four sizes $n_t$, the remaining budget $13-\sum_{t\ne l}n_t$ must be at least their maximum and must exceed $n_t$ for $t>l$.

[Scan.mjs](Scan.mjs) enumerates the height and weight multisets on each retained slope using the four moments. Repetitions are allowed. There are two distinct heights since $m_1\ne0$. After assigning the cubic vector freely to the spare term if present, solve the two vector equations $U,H$ at the distinct heights. Record the resulting 13 high entries in the order of §2. For the total over all five slopes their required values are

~~~text
04 00 03 24 4 04 22
~~~

Eliminate all possible contributions at $l$ by taking the following seven linear combinations of the entries. In the formulas each sum includes all five slopes.

$$
 \sum(t-l)K,\quad \sum(t-l)J,\quad
 \sum(t^2-l^2)J,\quad \sum(t-l)M .
$$

Store the seven values from one retained slope and look up the residual after subtracting the other three. Among 5,625 parameter and size choices passing the height tests on the four retained slopes, there is no match. The omitted slope can be completely arbitrary for this test.

## 4. Vertical direction occupied

There are at most eleven finite terms. At least four slopes have exactly two terms and the fifth has two or three. Define

$$
 c=\frac{m_2}{2m},\qquad Q=\frac{m_3}m-3c^2 .
$$

Here $c$ is affine and $Q$ is quadratic or lower. Shift heights by $-c$ and divide weights by $m$. The four centered moments are $(0,1,0,Q)$. On a pair the original heights are $c\pm r$ with weights $\pm m/(2r)$, so $Q=r^2$ is a nonzero square. For each value $Q=0,1,2,3,4$ the numbers of centered triple multisets are respectively $0,4,2,2,4$. In the square cases these are all pairs with one weight split at the same height. [Leading.mjs](Leading.mjs) checks this by listing multisets from the twenty height and nonzero-weight choices.

If $Q$ is nonconstant, $Q^2-1$ vanishes at four slopes. It must have degree four and be a nonzero multiple of $(t-i)^4-1$ at the remaining index $i$. Writing $Q$ in powers of $t-i$, comparison in degrees three and two forces its linear and constant coefficients to vanish. Then $Q(i)=0$, which admits neither a pair nor a triple. Thus $Q$ is a constant nonzero square.

On a split pair replace the two cubic vectors at the duplicated height by their weighted mean, using the nonzero combined weight. This preserves $U,H,K,T$, since $d$ is affine in $w$. The change to $M$ is that height times the change to $J$. We show both changes are zero.

On ordinary pairs the solution of $U,H$ is

$$
 w=\frac{H-2cU+hU}{m}
$$

at height $h$. Set $D_0=\det(p_t,U)+3m_2$ and $E_0=\det(p_t,H)+3m_3$, the sums of $sd$ and $shd$. Since $h^2=2ch+Q-c^2$, the paired values satisfy

$$
 K=2cE_0+(Q-c^2)D_0,\qquad T=2cK+(Q-c^2)E_0,
$$
$$
 J=\frac{D_0(H-2cU)+E_0U}{m},\qquad
 M=\frac{E_0(H-2cU)+KU}{m}.
$$

The degrees of $K,T,J_x,J_y,M_x,M_y$ are at most $3,4,2,3,3,4$ respectively. Thus $\sum J=0$ on the paired values. It was zero before the possible change at one slope, proving the assertion about $J,M$.

### Only four leading parameters

Put $A=U_x$, $C_1=[t]c$ and $e=[t]H_x$. The leading coefficients of $D_0,E_0$ in degrees one and two are $-1-A+6mC_1$ and $2-e+9mC_1^2$. Thus the coefficients of the six polynomials at the above degree bounds depend only on $(m,A,C_1,e)$. Subscripts below denote those coefficients. From $\sum tJ_y=3$ and $\sum M_y=1-m$ we need

$$
 J_{y,3}=-3,\qquad M_{y,4}=m-1.
$$

The required vertical values of $(m_1,m_2,m_3,U_x,H_x,K,T,J_x,M_x)$ are then

$$
 (3+m,\ 4+2mC_1,\ 1+3mC_1^2,\ A-2,\ e,\ 4+K_3,\ 4+T_4,\ 2+J_{x,2},\ m+M_{x,3}).
$$

These give 21 distinct targets. Compare all multisets of up to three triples $(h,w_x,s)$ of total weight zero at infinity, where $d=-w_x+3h^2$. Of 33,751 multisets including the empty one, exactly two match, both with $(m,A,C_1,e)=(1,4,1,4)$.

~~~text
(0,4,4) (4,0,4) (4,3,2)
(0,4,4) (4,2,4) (4,4,2)
~~~

Thus we have exactly thirteen visible roots, five finite pairs and a vertical triple. In particular $Z=4$ and $R_x=0$.

## 5. All remaining lists

[Boundary.mjs](Boundary.mjs) runs over $a,b,f,g,j\in k$ and $r\in\{1,2\}$, using

$$
 c=t+a,\quad Q=r^2,\quad U=(4,b-t)^T,\quad H=(g+4t,j+ft+2t^2)^T.
$$

These data determine every finite term by §4. On either vertical list the three remaining second coordinates satisfy $U_y(\infty)=2+b,\ H_y(\infty)=1+f$. Choose the middle one freely and solve for the other two. Thus the initial list count is $5^5\cdot2\cdot2\cdot5$.

For the projected equations the invisible part is determined by $Z,R$ and the residual last two entries $(u_*,v_*)$ after subtracting the visible terms. It is represented by the following two weighted vectors, allowing a zero vector in the second row.

$$
 4\cdot(0,0,1,u_*,v_*),\qquad 1\cdot(0,0,0,u_*,v_*-b).
$$

Indeed $R=(0,-b)^T$, and the first label has $d^2=4$ so its weighted contribution to the last pair is $(u_*,v_*)$. The second label contributes only linearly to $R$. These are bookkeeping representatives, irrespective of how many invisible terms occur. Exactly 2,500 lists meet the equations, of which 250 allow a single invisible root.

## 6. Retaining only the differences that can occur

Work now through degree **ten**. For a normalized visible label $v$ take the representative $q_v$ in [FullCubicLabels §3](../lifts/FullCubicLabels.md#3-upper-bound-on-the-79-coordinates). Write $f_{10}$ for the projection of $f$ through degree ten. Let $S_v$ be the span of

$$
 f_{10}(q_v u)-f_{10}(q_v)
$$

where $u$ runs over $a^5,b^5$ and the left-nested commutators starting with $[b,a]$ of weights four through six. For a proposed list set $S=\sum_{v\text{ visible in the list}}S_v$.

**Necessity.** This space allows all changes of representatives of these labels. After fixing the first three log grades, a remaining factor can be written through augmentation degree six using precisely the tails above. To see it, remove the abelianization by powers of $a^5,b^5$, then collect in weights two and three. The latter exponents are multiples of five and those powers start in degrees ten and fifteen. In each subsequent lower central layer the listed brackets span by bracketing the preceding layer with the generators. Terms of weight seven or higher have no effect, since the four other slots in $(q-1)^5$ cost at least four degrees. Every tail starts at degree at least four, so two insertions already cost at least $5+2(4-1)=11$. Each tail exponent therefore enters linearly, and the quadratic part $-P^2/2$ does not change.

The log of a product differs from the sum by half brackets. Each bracket still belongs to $S$, because conjugating **that particular root** by any fifth power keeps its vector unchanged. This works for arbitrary order and weights by the normalization in §1. An invisible root contributes just $z^5(YX-XY)^5=z(YX-XY)^5$ through ten, hence only $Z$ matters for them.

Consequently, after subtracting the weighted representative columns from the projected log of the word, the residual must lie in $S$. [Fixed.mjs](Fixed.mjs) checks each of the 2,500 lists by row reduction over $k$, using the monomial order of FullCubicLabels. In every case the span has rank 127. Through degree nine the residual reduces to zero. At zero-based column 174, the monomial $X^3Y^4X^2Y$, the first unreduced coefficient is **2** in every case. This excludes every list.

The replay also supplies an explicit separating linear functional for each list. The array `keys` in Fixed gives its 35 monomials, encoded in binary with a leading one and then $0=X,1=Y$. The array `coeff` gives the coefficients as polynomials of degree at most two in the parameters $a,b,f,j,r$ of §5. For every list the replay checks directly, before elimination, that the functional kills every indicated tail difference and takes value two on the residual. This is a second way to check the separation.

Thus $Z\ne0$ requires at least 14 visible roots and at least one invisible root. Combining this with §2 proves the theorem.

**Replay** from the directory containing this note, using Node.js 20 or later. Fixed imports Boundary and Target, including the earlier Polar and FullCubicLabels checks.

~~~sh
for f in Zero Scan Leading Fixed; do node "$f.mjs" || exit 1; done
~~~
