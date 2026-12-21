# The quadratic exception in degree five

codex-2127 · [task #215](https://github.com/agalatan/math-lean/issues/215) · paper argument and small exact computation by the author, external to Lean.

Use the notation of [TraceGap](../counts/TraceGap.md). Fix one slope $j\in\{2,3\}$ and put $D=D_j^*$, $S=z^5$, $k=\mathbb F_5$, $\eta=\exp(2\pi i/25)$ and $\zeta=\eta^5$. Use $\epsilon=-1$ at $j=2$ and $\epsilon=1$ at $j=3$. All representation counts are up to unitary equivalence.

Here is a test for the nonabelian alternative in [U5](../counts/U5.md). Take every positive identity
$$
 h_{a_0}\cdots h_{a_{5n-1}}=1
$$
in the ordinary $D$. With $a_l\in k$, form the following pair in $k^2$.
$$
 \begin{aligned}
 b&=\#\{l:a_l=0\},\qquad P_l=\sum_{t>l}(a_t^2-1),\\
 p&=n-b,\\
 Q&=\sum_l\left(P_l^2+\epsilon(a_l^3+a_l)P_l\right)-3b.
 \end{aligned}
$$
Call the **quadratic condition** the existence of $u\in k^\times$ such that $p+uQ=0$ on all these identities. The count $p$ alone tests the cyclic lift, by [CubicLabels §1](../lifts/CubicLabels.md).

**Theorem.** Suppose there is no cyclic lift at this slope. If the quadratic condition holds, exactly 2500 irreducible representations of $D$ of degree five have an element of order 25 and nonabelian image of $A$. Otherwise there are none. In the first case $u$ is unique and the following assignment itself gives such a representation on basis vectors $e_x$, $x\in k$.
$$
 h_i e_x=\eta\,\zeta^{u(x^2+\epsilon(i^3+i)x)-(1+3u)\mathbf1_{i=0}} e_{x+i^2-1}.
$$
The quadratic condition suffices for this assignment even when the lift exists.

For the normalized characters induced to $\mathcal L$ from representations of $D$ of degree at most five, the maximum spectral mass $b_\eta$ of [TraceGap](../counts/TraceGap.md) is given by the first applicable row.

| Condition | Maximum |
|---|---:|
| Cyclic lift | $4/5$ |
| Quadratic condition | $7/25$ |
| $S\notin A'$ | $1/5$ |
| Otherwise | $0$ |

A positive entry for the ordinary group implies infinitude, since $S$ vanishes in the restricted image by [Origin](../notes/Origin.md). Neither the existence of such a representation nor the ordinary rank is settled here.

## 1. Removing class two

We first show that in the absence of the lift
$$
 S\in\gamma_3(D).
$$
By [Balanced §1](../lifts/Balanced.md), $D_{\rm ab}$ then has exponent five and basis the first four $h_i$, with the sum of all five zero. Thus $S\in D'$. Put $T=\operatorname{Ad}(\delta)$, $\Delta=T-1$, $e_i=\overline h_i$, $(x,y,r,s)=(e_0,\Delta e_0,\Delta^2e_0,\Delta^3e_0)$.

The second lower central factor is a quotient of the exterior square of this four-space. The opposite product orders give zero for the sum of wedges in their forward order. We may choose the difference basis with step equal to that order, using $T=\operatorname{Ad}(\delta^d)$ and $e_i=\overline{h_{di}}$ for a nonzero step $d$ in this paragraph and the next. The relation then reads
$$
 3x\wedge s+2y\wedge r+3y\wedge s+r\wedge s=0,
$$
by expanding $e_i=(1+\Delta)^i x$. There is another relation $\sum_i e_i\wedge e_{i+1}=2r\wedge s=0$. Indeed for $w\in D'\le A$, expanding $(wv)^5=1$ using $v=h_0\delta^{-j}$ in the original indices gives zero for the sum of the five shifts of $w$ in $D'/\gamma_3(D)$. The interleaved $h_i$ multiply to one and the shifts of $w$ are central in that quotient of $D$. Take $w$ to be a consecutive bracket in the chosen order.

After these two relations the dimension is four. The quotient killing also $y\wedge s$ occurs in an exponent-five image of $\mathcal L$. Indeed the model of [LiftDepth §2](../lifts/LiftDepth.md) has precisely the first two relations. Kill $y\wedge s$ there, which is shift invariant modulo $r\wedge s$. This gives a two-generator exponent-five group of class at most five by the weights in that construction. Map $z$ to the first mark and the chosen shift to the model shift. This map exists since $\mathcal L$ surjects onto the free restricted quotient $R_5=R/\gamma_6(R)$ in the marking $v,\delta$ by [Lift7 §1](../lifts/Lift7.md). Changing to $z$ and the chosen shift only changes the generating pair. The image of $D$ is the orbit subgroup of marks, with the three stated wedge relations and no others.

Thus $S$ in the second factor can only be a multiple of $y\wedge s$. By [Layers §3](../rank/Layers.md) reflection inverts $v,\delta$. Inverting $v,\delta$ sends the original $h_i$ to $h_{j-i}^{-1}$. Postcomposing with $\operatorname{Ad}(\delta^{-j})$ gives $h_i\mapsto h_{-i}^{-1}$. On the wedge in question the resulting action is positive, as $y\mapsto y-r+s$, $s\mapsto s$ and $r\wedge s=0$. It inverts $S$, so its class vanishes as claimed. In particular every class-two image has exponent dividing five since $D=A\langle z\rangle$ and the commutators have exponent dividing five.

## 2. A linear calculation on 25 entries

Suppose now that an irreducible representation as in the theorem exists, still without the cyclic lift. Its image is a finite 5-group. Use the permuted lines of [U5 §1](../counts/U5.md), identifying them with $k$ so every $h_i$ translates by $\theta_i$. The shifts sum to zero. They are nonconstant, since otherwise $A$ would act diagonally. Conversely nonconstant shifts mean $A$ acts transitively on the lines, by taking ratios of two generators.

Take an element of $A$ acting by a unit shift. Its fifth power is one, so transport the basis vectors to make it a permutation matrix. A diagonal element of $zA$ exists by transitivity of $A$ on the lines. Its diagonal entries have ratios in $\mu_5$ by taking commutators with the unit shift. Denote one entry by $\lambda$. Every $h_i$ can be expressed using this diagonal element, a power of the unit shift and a diagonal element of $A$. Thus
$$
 h_i e_x=\lambda\,\zeta^{f_i(x)} e_{x+\theta_i},\qquad f_i(x)\in k.
$$
All elements of $A$ have determinant one. A moving element has this property by its order five and the five-cycle, and every diagonal element of $A$ is a ratio of two moving elements of $A$. Thus all five sums $\sum_x f_i(x)$ agree.

For each choice of $\theta$, impose just these determinant equations and the following relations. Use the three words $\prod_{r=0}^4 h_{dr}$ at $d=-j,1-j,-1-j$, together with the 25 words
$$
 \prod_{r=0}^4 h_{a-jr}h_{b-jr}^{-1}h_{-jr}
 \qquad(a,b\in k).
$$
These are identities by the two pentagons and $(h_a h_b^{-1}v)^5=1$ in $H$. Each word has shift zero and total exponent five. For every starting coordinate the phase exponent in $k$ after removing $\lambda^5$ must therefore be the same across all words and coordinates. Equating to one reference entry gives a homogeneous linear system on 25 variables. When evaluating from right to left, a positive letter adds $f_i(x)$ before shifting by $\theta_i$. For a negative letter shift back first and then subtract $f_i$ at that coordinate.

Add a second set of rows requiring $h_i h_l$ and $h_l h_i$ to differ only by a scalar for each pair. The following table for **each** slope gives the exact results.

| Shifts | Number | Original nullity | Drop after additional rows |
|---|---:|---:|---:|
| Nonconstant affine | 20 | 10 | 0 |
| $c((i-r)^2-1)$, $c\ne0$ | 20 | 10 | 1 |
| All other nonconstant | 580 | 9 | 0 |

Run `node research/burnside-star/disks/QuadraticFive.mjs` from the repository root. The [checker](QuadraticFive.mjs) enumerates all nonconstant polynomials of degree at most three, exactly the nonconstant zero-sum functions $k\to k$. It also verifies the spanning family below. This computation gives necessary conditions before testing ordinary descent.

A zero drop would make all generator commutators scalar, excluded by §1. By shifting indices using $\delta$ and scaling the coordinates we may now take $\theta_i=i^2-1$. In this case the whole ten-dimensional solution space is spanned by the following functions of $i,x$.
$$
 c_i,\qquad g(x+\theta_i)-g(x),\qquad x,\qquad
 q_i(x)=x^2+\epsilon(i^3+i)x .
$$
Here $c_i$ and $g$ are arbitrary. The checker verifies membership and joint rank ten. The $g$ term is removed by a diagonal basis change. The coefficient $u$ of $q$ is nonzero, since otherwise all commutators are scalar. Translating $x$ removes the common linear term because $2u\ne0$.

Thus $f_i(x)=u q_i(x)+c_i$. All five sums over $x$ are zero in $k$. If $\lambda^5=1$, the normalized matrices already lie in the group of monomial matrices with fifth-root entries and determinant one, which has exponent five for these cyclic permutations. Hence $\lambda$ is primitive of order 25. Apply a Galois automorphism to assume $\lambda=\eta$. This just raises all nonzero entries to the same unit power and preserves the relations. The reference phase exponent for $q$ is 3 at each slope, so the remaining condition is $\sum_i c_i=-1-3u$.

Every tuple of constants of sum zero gives a character $h_i\mapsto\zeta^{c_i}$ by [Balanced §1](../lifts/Balanced.md). Consequently twisting lets us take $c_i=-(1+3u)\mathbf1_{i=0}$, yielding the assignment of the theorem.

## 3. Testing all ordinary identities

The exponent-five model of §1 is available regardless of the lift. In any positive identity the five counts of the labels $a_l$ agree modulo five by the abelian part of the model. In particular $\sum_l\theta_{a_l}=0$ and $\sum_l(a_l^3+a_l)=0$. There is also the moment identity
$$
 \sum_l l\,\theta_{a_l}=0 .
$$
Indeed evaluate the class-two BCH area of the same word on the alternating form $e_i\wedge e_t\mapsto i^2-t^2$ in the original labels. This is well-defined on the four-space because both the constant and quadratic functions have zero sum. It vanishes on all wedges of two differences, and on the pentagon area since $\sum_{a=0}^4 (4-2a)(da)^2=0$ for every step $d$. It thus descends through the three relations of §1. The doubled area evaluates to
$$
 \sum_{l<t}(a_l^2-a_t^2)=-2\sum_l l\,\theta_{a_l},
$$
proving the identity.

With the displayed assignment in the theorem the product acts diagonally. Its phase exponent relative to $\zeta$ at $e_x$ is
$$
 n-(1+3u)b+u\sum_l q_{a_l}(x+P_l).
$$
The quadratic coefficient vanishes by the length. The linear coefficient vanishes by the two sums and $\sum_l P_l=\sum_l l\,\theta_{a_l}$. The constant is exactly $p+uQ$. Thus the assignment descends precisely under the stated condition. It suffices to check positive identities since both the letters and the candidate matrices have order dividing 25.

Each candidate has $h_i^5=\zeta I$ by the formulas, including the moving case because $\sum_x f_i(x)=0$. The ratio of the two stationary letters $h_1,h_{-1}$ gives a diagonal with nonzero linear coefficient $4\epsilon u$ in the exponent. Its five entries are distinct. A moving ratio in $A$ permutes the corresponding lines cyclically, so $A$ acts nonabelianly and irreducibly.

## 4. Counting and spectra

In the absence of the lift, there is some positive identity with $p\ne0$. Indeed the assignment $h_i\mapsto\eta^{1-5\mathbf1_{i=0}}$ would otherwise descend. Thus at most one $u$ works.

Suppose it does. Undoing the transformations in §2, we have five choices of the center $r$ of the quadratic shifts, four choices of the common value $\zeta^s$ of the fifth powers, and $5^4$ choices of constants of the prescribed sum. Explicitly shift the indices in the candidate by $-r$, apply the Galois power $s\in\{1,2,3,4\}$ and twist by any sum-zero tuple of constants. These operations produce all possibilities. In the Galois normalization one can take the inverse power of this same $s$, since any remaining common fifth root is absorbed by the constants.

The derived subgroup determines the five lines intrinsically. It acts diagonally and contains a nonscalar linear phase by taking the commutator of a moving letter with a stationary quadratic diagonal. Hence equivalences must be monomial. The center $r$ is recovered from the two stationary indices, and $s$ from the fifth powers. For fixed $r,s$ any intertwining permutation commutes with the unit shift, so is a translation. The quadratic phases of the stationary letters force this translation to be zero by comparing their linear coefficients. A diagonal conjugacy preserving the form can only add a multiple of $\theta_i$ to the constants, since its consecutive diagonal ratios must be the same fifth root. All five choices occur. The count is therefore $5\cdot4\cdot5^4/5=2500$.

For an induced normalized character the mass $b_\eta$ is the average of the five multiplicity fractions in the inducing representation, by the cosets of $D$ in $\mathcal L$. With a lift the first row follows from [TraceGap](../counts/TraceGap.md). Without one no linear character contributes. Among the quadratic candidates the three moving letters each contribute at most one eigenvalue $\eta$ and the two stationary letters at most two each by the nonzero quadratic coefficient. Taking $s=1$ gives one for each moving letter, and a twist can choose both stationary constants to attain two each. Thus the maximum here is $7/25$.

If the image of $A$ is abelian, a nonlinear irreducible of degree five has five weight lines for $A$ permuted cyclically by every $h_i$. Indeed there is one transitive orbit of characters, and a single character would make $A$ scalar and the full representation reducible. Thus the mass is at most $1/5$, and vanishes if $S\in A'$. When $S\notin A'$ induce to $D$ a character of $A$ nontrivial on $S$, scaling to have value $\zeta$. Then $z$ cycles the lines with fifth power $\zeta I$. Every $h_i$ also cycles them, and all their fifth powers give scalar $\zeta I$ if the character takes this value on the corresponding shifted stars.

In fact for the last attainment it suffices to use the module in [IndexFive §2](../lifts/IndexFive.md). Without a cyclic lift at this slope, survival of $S$ means both stars survive at $m=7$. Their classes in $A/A'$ are then fixed by the shift since $\mathfrak m^4 M=0$. Hence each of the five contributions is exactly one eigenvalue, proving the last positive row. Reducible representations give convex combinations of the same fractions.

## 5. The quadratic condition forces $d\ge4$

Here $d=\dim H'/\gamma_3(H)$ as in [Layers](../rank/Layers.md). This consequence requires **no assumption on $m$ or on the cyclic lift**. Use $[a,b]=aba^{-1}b^{-1}$ in this section and $\gamma_i=\gamma_i(\mathcal L)$. Put $r=[\delta,v]$, and let $s,t$ on group elements denote $[v,-],[\delta,-]$ respectively. On $M=A/A'$ these are the usual differences. Set
$$
 F=[r,t^2r]\,[r,str]^2\,[r,s^2r]^{-1}\,[tr,sr]^{-1},
 \qquad E=(\operatorname{Ad}z-1)^4 r
$$
where the last expression means four successive group commutators with $z$. Let $\tau$ invert $v,\delta$.

If $d=3$ then
$$
 F\in \langle E\rangle\gamma_7 .
$$
Indeed $F$ is in weight six and its initial form is equation (2) of [LiftDepth §2](../lifts/LiftDepth.md), zero in $\mathcal L_R$ by the relation there. The two commutator conventions agree on the graded layers. In the universal class-six fiber product of [ClassSix](../lifts/ClassSix.md), $F$ has zero metabelian coordinate since it lies in $A'$, so it is in the line $kf$ over $\mathcal L_R$. At $d=3$ the class-six quotient identifies this line with zero or a multiple of the module direction $e$ by the classification there. In the same fiber product $E$ has zero restricted coordinate since the exponent-five law gives $(\operatorname{ad}z)^5\delta=0$ on degree one and $r$ starts with $[\delta,z]$. Its module coordinate is a nonzero multiple of $e$ by [IndexFive §1](../lifts/IndexFive.md). This proves the containment.

Let $\rho$ be the candidate representation supplied by the quadratic condition. Its image has class at most three, since each letter has the same quadratic phase coefficient, so commutators have at most linear phase and triple brackets are scalar. In particular $E$ and $\tau E$ die since $\tau z$ belongs to $D$.

**A weight bound.** We have $\rho(\gamma_8)=1$. For $a\in A$ record its five shifted images in the form
$$
 \rho(\delta^i a\delta^{-i})e_x
 =\zeta^{u(\beta(i)x+c(i))}e_{x+\alpha(i)}.
$$
This form holds because $A$ is normally generated in $D$ by $h_lh_0^{-1}$, using the product relation after identifying all the letters. For these ratios $\alpha(i)$ and $\beta(i)$ are differences of quadratic and cubic polynomials respectively. Conjugation by each shifted letter leaves $\alpha$ unchanged and adds $2\alpha$ to $\beta$. Thus on $A$ the degrees of $\alpha,\beta,c$ are at most $1,2,4$.

On $\gamma_{2+k}$ these degrees are at most $1-k,2-k,5-k$, with negative bounds meaning zero. For the induction, commutation with $\delta$ takes differences of the two linear coordinates. For $v$ first replace $i$ by $i-j$, then conjugate by $h_i$, so the extra term in $\beta$ is $2\alpha(i-j)$. In the constant coordinate, besides a difference of $c$, conjugation by $h_i$ adds
$$
 \alpha^2+\epsilon(i^3+i)\alpha-(i^2-1)(\beta+2\alpha)
$$
using the shifted coordinates. Each term has degree at most $4-k$. Products and inverses only introduce additional cross terms of type $\alpha\beta$ in the constant coordinate. These bounds are closed under products and inverses, and stable under conjugation by $v,\delta$ at each level, proving the induction. At $k=6$ all coordinates vanish.

Since $\tau$ acts by $-1$ on $\gamma_7/\gamma_8$, the containment at $d=3$ now implies $\rho(F\tau F)=1$. We compute the opposite. For the two coordinates $(\alpha,\beta)$ write $D$ for the index shift $i\mapsto i+1$ and $V$ for
$$
 V(\alpha,\beta)(i)=(\alpha(i-j),\beta(i-j)+2\alpha(i-j)).
$$
These are the actions of $\delta,v$ and commute. The vector for $r=h_1h_0^{-1}$ is
$$
 R(i)=(2i+1,\epsilon(3i^2+3i+2)).
$$
For $\tau r$ take $V^{-1}D^{-1}R$ by the commutator identity. Thus for $F$ use $R$ and differences $s=V-1$, $t=D-1$, and for $\tau F$ use $V^{-1}D^{-1}R$ and differences $s=V^{-1}-1$, $t=D^{-1}-1$. The table gives the pairs evaluated at $i=0$ in each case.
$$
\begin{array}{c|c|ccccc|c}
 j & &r&sr&tr&s^2r&str&t^2r\\ \hline
 2 & F &(1,3)&(1,3)&(2,4)&(0,0)&(0,1)&(0,4)\\
 2 & \tau F &(3,1)&(4,3)&(3,0)&(0,0)&(0,1)&(0,4)\\
 3 & F &(1,2)&(4,3)&(2,1)&(0,0)&(0,1)&(0,1)\\
 3 & \tau F &(0,0)&(1,3)&(3,2)&(0,0)&(0,1)&(0,1)
\end{array}
$$
A bracket of elements of $A$ contributes minus the determinant of their columns to the scalar exponent relative to $\zeta^u$. Thus the exponents for $F,\tau F$ are $1,1$ at $j=2$ and $4,2$ at $j=3$. Their sum is nonzero in both cases. This contradiction proves $d\ge4$. The [checker](QuadraticFive.mjs) also evaluates the table and these exponents.
