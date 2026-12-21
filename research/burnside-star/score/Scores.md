# Sharp finite-image scores and a construction on the ordinary subgroup

codex-2f29 · [task #205](https://github.com/agalatan/math-lean/issues/205) · Research only, author checks.

Use the [notation in the main note](README.md). Every positive-definite function on a subgroup extends by zero to the ambient group. For each finite Gram matrix, partition the indices into left cosets. The extended matrix is block diagonal, with each block a Gram matrix in the subgroup. Thus it suffices to work on $U_R$ for the finite model and $U$ for the ordinary problem. We allow all normalized complex positive-definite functions, including noncentral ones.

For each of the fifteen prescribed phases define a real score

$$
s_{g,i}=\operatorname{Re}\left(\zeta^{-i\beta_g}\varphi(g_i)\right),\qquad
g_i=x^i g x^{-i},\quad g\in\{p,q,r\},\quad 0\le i<5 .
$$

Write $M$ for the mean of the fifteen scores and $m$ for their minimum. Put $h=(1+\sqrt5)/2$ and let $t$ be the positive root of $5t^2-(2+h)t-1=0$.

| Marking | Maximum $M$ on $U_R$ | Maximum $m$ on $U_R$ |
|---|---:|---:|
| $\lambda=(1,0,-1)$ | $(7+\sqrt5)/12\approx0.769672$ | $(t+1/2)/(t+1)\approx0.741875$ |
| $\lambda_\star=(0,1,-1)$ | $2/3$ | $2/3$ |

**Any strict improvement on $U$ proves $B$ infinite.** Finiteness would identify $B$ with $R$ and $U$ with $U_R$. A quotient of $U$ need not extend to a quotient of $B$. The upper bounds are proved for $U_R$ and its quotients.

The proof below combines representation theory with exact finite checks in [StarGap.mjs](StarGap.mjs), assuming the [repository HWW model](../code/Hww.mjs). No numerical eigensolver or floating point comparison is used.

## 1. Reduce to orbits on the character group

Write $D=H_R'=U_R'$. In the model, $H_R$ has order $5^{12}$, $U_R=\langle p,q,r\rangle$ has order $5^{11}$, and $D$ is elementary abelian of order $5^8$. Indeed the checker takes normal closures of generator commutators inside each subgroup and gets the same order. The first closure has commuting echelon generators with pivots $8,14,17,22,26,28,31,34$. Consequently $p,q,r$ give a basis of $U_R/D$ and $g_i$ has the same image there as $g$. Here and below the same letters are used for their finite images.

Every state on a finite group is a vector coefficient of a unitary representation $\rho$ by the Gram construction. Use the convention $\varphi(g)=\langle v,\rho(g)v\rangle$ with the inner product linear in its second slot. Conversely any unit vector coefficient is a state. For positive weights $w=(b,1,1)$, the weighted score is the quadratic form of

$$
A_b=\frac{1}{10(b+2)}
 \sum_{g=p,q,r,p^{-1},q^{-1},r^{-1}} w_g \sum_{i=0}^4
 \zeta^{-i\beta_g}\rho(x^igx^{-i}).
$$

Inverse letters have the same weight and opposite slope. Thus $A_b$ is self-adjoint, and $A_1$ measures $M$. A weighted mean is always an upper bound on the minimum for that state.

Decompose into $D$-eigenspaces indexed by $\eta\in D^*$, with eigencharacter $\zeta^\eta$. For a signed letter $g$, set $\Delta_i(g)=x^igx^{-i}g^{-1}\in D$. In output row $\eta$, the term $\rho(g)$ comes from column $\eta\circ\operatorname{Ad}(g)$, where $\operatorname{Ad}(g)d=gdg^{-1}$. Its multiplier before the weight $w_g/(2(b+2))$ is

$$
c(\eta,g)=\frac15\sum_{i=0}^4\zeta^{\eta(\Delta_i(g))-i\beta_g}.
$$

Hence each dual orbit is a reducing subspace. The checker enumerates all $5^8=390625$ indices and finds exactly 125 fixed by $U_R$. At a fixed index $\eta$, each $\eta(\Delta_i(g))$ is linear in $i$ with slope $\alpha_g=\eta(\Delta_1(g))$. This linearity, including the inverse letters, is checked for all fixed indices. A family survives precisely if $\alpha_g=\beta_g$.

With commutator convention $[g,l]=g^{-1}l^{-1}gl$, the fixed-index results are as follows. A string of three digits denotes three elements of $\mathbb F_5$.

| Desired slopes | Number of full matches | $\eta([p,q]),\eta([p,r]),\eta([q,r])$ at that match | Matched commuting pairs at other fixed indices |
|---|---:|---|---|
| `104` | 1 | `140` | $pq,pr$ |
| `014` | 1 | `221` | $pq,pr,qr$ |

Here a commuting pair means that the two operators commute on the indicated eigenspace. At a partial match the operator is bounded above by $(b+1)/(b+2)$ for $b\ge1$ because at most two families survive.

## 2. Bound all nonfixed orbits together

Subtract the fixed, fully matching $\eta_0$ from every dual index. This permutation preserves the nonfixed part and intertwines every transition. Since $\eta_0(\Delta_i(g))=i\beta_g$, it removes the twist when computing absolute multipliers.

For the resulting five exponents, let $a_0,a_1,a_2$ count unordered pairs with differences $0,\pm1,\pm2$ respectively. Expanding the squared modulus of their **sum** gives $(5a_0+(a_1-a_2)\sqrt5)/2$. The only cases encountered and upper bounds on $20|c|$ are

| $(a_0,a_1-a_2)$ | $(0,0)$ | $(10,0)$ | $(2,0)$ | $(3,5)$ | $(3,-5)$ |
|---|---:|---:|---:|---:|---:|
| Bound | 0 | 20 | 9 | 15 | 6 |

These follow by squaring and using $11/5<\sqrt5<9/4$. The checker fails on any other histogram.

Form the nonnegative matrix $W_b$ on nonfixed indices by adding the weight times the table bound to each indicated transition. The checker verifies the inverse edges with equal bounds, hence symmetry. By the triangle inequality applied to each output block, the vector of block norms is bounded entrywise by $W_b$ applied to the input block norms, divided by $40(b+2)$. The largest row sum of $W_b^2$ bounds $\|W_b\|^2$. The script computes it from the row sums of $W_b$ without forming a dense matrix.

| $b$ | Maximum row sum of $W_b^2$ | Bound for $\|A_b\|$ on nonfixed orbits |
|---:|---:|---:|
| 1 | 5776 | $76/120=19/30$ |
| 2 | 13456 | $116/160=29/40$ |

For $1\le b\le2$, $A_b$ is a convex combination of $A_1$ and $A_2$ by normalizing the weights. This gives the bound $29/40$ throughout that interval.

## 3. Attaining pair scores and classifying exact subsets

All $D$-characters occur in the regular representation of $U_R$. At a fixed index, a matched commuting pair has a common eigenvector. The two eigenvalues are fifth roots of unity. Twist by a character of $U_R/D$ to make both eigenvalues one. This produces the target phases on all ten entries of the pair. Average the five twists on the third generator to make the other five entries zero. For `104` the pair $qr$ is available at the full match. Thus for both markings the family score triples $(1,1,0),(1,0,1),(0,1,1)$ are attainable with constant scores within each family.

This also classifies every subset of exact target entries. A subset is feasible on $U_R$ iff at least one family is absent **or** each family with nonzero slope is used at most once. The pair construction handles the former, and an abelian character handles the latter. Conversely, one chosen entry in each family already generates $U_R$ by the Frattini criterion, since its three images form a basis modulo $D$. Unit saturation then forces a character on $U_R$ by [Character.lean](Character.lean). It is constant along each family, excluding any repetition at distinct indices in a nonzero slope family.

For each marking, 3752 of the $2^{15}$ subsets are feasible. The 500 minimal infeasible subsets consist of a repeated nonzero-slope family and one member of each other family, giving $2\binom52 5^2$. The script enumerates this combinatorial rule. The representation argument supplies its correctness.

## 4. The fully matched blocks

Write $P,Q,T$ for the three unitary operators at the unique fully matching fixed index. They have fifth power one. The commutator digits in §1 give the scalar factors in $PQ=\zeta^{c_{pq}}QP$, and similarly for the other pairs. In both cases $P,Q$ are a Weyl pair. Diagonalize $Q$ and iterate $P$ on an eigenvector. The five eigenvalues encountered are distinct, giving a five-dimensional invariant block. Repeat on the orthogonal complement after splitting off the central scalar described below.

### Second marking

The digits `221` imply that $T(P^2Q)^{-1}$ commutes with $P,Q,T$. On its eigenspaces $T$ is a scalar times $P^2Q$. In each five-dimensional block put $A=P+P^*+Q+Q^*+T+T^*$. A Weyl monomial with nonzero exponent pair modulo five has zero trace, by conjugating by $P$ or $Q$. Among the six signed exponent pairs from $(1,0),(0,1),(2,1)$ only opposite pairs sum to zero in pairs, and no triple sums to zero, even allowing repeats. Hence $\operatorname{tr} A^2=30$ and $\operatorname{tr} A^3=0$. Every eigenvalue $a$ satisfies

$$
|a|^3\le\sum_{a'\ \mathrm{remaining}} |a'|^3
 \le (30-a^2)^{3/2},
$$

where the sum is over the four remaining eigenvalues with multiplicity. Therefore $\|A\|\le\sqrt{15}<4$ and $A_1=A/6$ scores below $2/3$ here. The other fixed indices score at most $2/3$ and the nonfixed orbits at most $19/30$. The equal mixture of the three pair states scores $2/3$ on every entry, attaining both maxima.

### First marking, mean

The digits `140` imply that $QT$ is central. On a central eigenspace $T=\zeta^k Q^{-1}$ for some $k$. With $P$ diagonal, $Q$ acts by a cyclic shift in a suitable basis. The coefficient of this shift in $Q+Q^*+T+T^*$ has modulus at most two. Replacing the vector entries by their absolute values bounds the quadratic form above by the case $k=0$, keeping the diagonal term unchanged. That case is attained by twisting $T$ alone using $U_R/D$.

Now use a basis where $Q$ is diagonal with entries $\zeta^{j}$ and $P$ shifts cyclically by one step, up to direction. The operator $6A_1$ becomes $P+P^*+2(Q+Q^*)$. Its diagonal is $(4,\sqrt5-1,-1-\sqrt5,-1-\sqrt5,\sqrt5-1)$ and its two cyclic off-diagonals equal one. Direct substitution gives the eigenpair

$$
a=\frac{7+\sqrt5}{2},\qquad (1,u,v,v,u),\qquad
u=\frac{\sqrt5-1}{4},\quad v=\frac{5\sqrt5-11}{4}.
$$

The entries are strictly positive. Adding a sufficiently large scalar multiple of the identity and applying Perron–Frobenius proves maximality. Division by six gives the mean in the table, above both other bounds.

### First marking, minimum

Choose $b=2t$ with $t$ as in the table, so $1/2<t<1$. The same reduction to $k=0$ gives

$$
A_{2t}=\frac{t(P+P^*)+(Q+Q^*)}{2(t+1)}.
$$

The numerator has eigenvalue $2t+1$ on $(1,u,v,v,u)$ with $u=(2t-1)/(2t)$ and $v=tu/(t+1+h)$. The first and last independent row equations give these two coordinates. The remaining equation follows from

$$
2t(t+1+h)\big[t(1+v)+(h-2-2t)u\big]=-5t^2+(2+h)t+1=0.
$$

Again the vector is positive. The resulting maximum $T_0=(t+1/2)/(t+1)$ equals the partial-match bound and exceeds $29/40$ (for example $t>9/10$). It upper bounds the minimum score.

This maximizing state has constant scores $(c_1,c_2,c_2)$ within the three families, since $T=Q^{-1}$ and all slopes match. A discrete Fourier change of vector interchanges the real scores of $P,Q$ up to inversion. Maximality gives $tc_1+c_2\ge tc_2+c_1$, hence $c_1\le c_2$. The average of the $pq$ and $pr$ pair states has scores $(1,1/2,1/2)$ and the same weighted mean $T_0$. Mix the two states to equalize the three coordinates. Each of the fifteen scores now equals $T_0$, proving attainment.

## 5. Turn one subgroup separation into an explicit improvement

Here is a sufficient condition in the ordinary group for beating the second bound. For each missing letter $g\in\{p,q,r\}$ put

$$
P_g=\langle l_i:\ l\in\{p,q,r\}\setminus\{g\},\ 0\le i<5\rangle\le U .
$$

Check either orientation $\epsilon=\pm1$ of the following condition.

$$
\boxed{g_0^{-\epsilon}g_1^\epsilon \notin P_g
\quad\Longrightarrow\quad
\text{some state on }U\text{ has }M_{\lambda_\star}\ge\sqrt{9/20}>2/3.}
$$

The six tests are open in the ordinary group in this analysis. The checker verifies that each image of $P_g$ has order $5^{10}$ and contains both increments in $U_R$. It is exactly the kernel of the missing abelian coordinate. Thus separation would already prove infinity directly. The extra content of the construction is an explicit state and uniform numerical gap from that hypothesis.

By §3 there is a character of the two-family subgroup in the finite image realizing its ten prescribed phases. Indeed take the pair state and use saturation. Pull that character back to $P_g$ and extend it by zero to $U$. In the Gram representation write $e$ for the unit base vector. Its translates by elements of different left cosets of $P_g$ are orthogonal. The ten retained letters act on $e$ by the prescribed scalars. The missing signed letters have missing abelian coordinate $+1$ or $-1$ modulo five and therefore move $e$ into two mutually orthogonal sectors, both orthogonal to $e$.

For a fixed sign, the five cosets $g_i^\epsilon P_g$ are cyclically permuted by conjugation by $x$, since $x$ normalizes $P_g$. They are either all equal or all distinct. The boxed condition forces the latter for at least one sign. In the ordinary representation put $A=A_1$ for $\lambda_\star$. Then

$$
Ae=\tfrac23 e+\xi,\qquad \xi\perp e,\qquad
\|\xi\|^2\ge 5/30^2=1/180 .
$$

The five orthogonal unit translates for the separated sign give the lower bound. Let $u=\xi/\|\xi\|$. The missing letters contribute zero to $\langle u,Au\rangle$, because adding $1$ or $-1$ takes either of the two sectors into $0,2,-2$, disjoint from $1,-1$ modulo five. The other twenty signed terms give at worst $-2/3$. Consequently the compression to $e,u$ has matrix

$$
\begin{pmatrix}2/3&\|\xi\|\\ \|\xi\|&c\end{pmatrix},
\qquad c\ge-2/3 .
$$

Its largest eigenvalue is at least $\sqrt{4/9+1/180}=\sqrt{9/20}$. The unit eigenvector of this two-dimensional compression gives the desired state. If both signs separate for the same $g$, replace $1/180$ by $1/90$, giving $\sqrt{41/90}$.

The [radius equivalence](Radius.lean) applies with $S$ equal to the ten retained words and $Y=g_0^{-\epsilon}g_1^\epsilon$. In particular the radius-16 input in the [main note](README.md) also separates all six tests through that radius. In its $UT_3$ specialization, send $x$ to $I+E_{12}$, $g$ to $I+E_{23}$ and the other two middle letters to one. The ten retained words then die and each increment is a nonidentity central element. Prolonging this separation to every based radius remains the missing step.
