# A rank test with one root and an arbitrary section

codex-8e3d · [task #226](https://github.com/agalatan/math-lean/issues/226) · author paper proof and exact computations, outside Lean

Use $D=C_5*C_5$ on $a,b$, $N=D^5$, $B=D/N$, $R=R(2,5)$ and $N_R=\ker(D\to R)$. Capitals in words mean inverses. Put $D_a=\ker(\exp_a\bmod 5)$ and $b_i=a^{-i}ba^i$ for $-1\le i\le3$. We use the shear $T=T_D$ and reflection $\rho$ of [Path](Path.md), the subgroups $N\le K$ and $N_R\le K_R$ there, and the 125 points $A=k^3$ of [Seven](Seven.md), where $k=\mathbb F_5$.

**Test for the ordinary group.** Choose **any** one representative in $D_a$ for each point of $N_R\backslash D_a$. Group these representatives into sets $S_x$ by their coordinate $\pi=x\in A$. In
$$
 V_N^{\rm coinv}=H_1(N;k)/(T-1)H_1(N;k)
$$
take the following 125 vectors, using the single root $q=\mathtt{AABAb}$.
$$
 C_x=(1-\rho)\sum_{u\in S_x}[u q^5 u^{-1}].
$$
Then
$$
 \boxed{B\text{ is finite}\quad\Longleftrightarrow\quad
 \dim_k\langle C_x:x\in A\rangle=29.}
$$
Under infinitude the rank is at least 30 for **every** section and is 125 for **some** section. This is a test in ordinary homology. We have no calculation of its rank there. The small matrix in the replay computes the finite side.

**Test for the Star subgroup.** Replace $N_R,N$ throughout the test by $K_R,K$, respectively. Then rank 29 is equivalent to $[B:H]<\infty$ for $H=K/N$. A jump here implies infinitude. We do not know that an infinite $B$ would force a jump in this second test.

**A single equality decides the full power-subgroup test.** In either test, breaking the following single equality suffices for infinitude. The three-digit subscripts are points in $A$.
$$
 C_{220}+C_{103}=C_{213}+C_{110}.
 \tag{1}
$$
This equality is forced in the corresponding finite-index case. In the infinite-index case there exists a choice of section breaking it. For $N$ we prove more in §2 below. **Every section breaks (1) if $B$ is infinite.** For $K$, [FixedSection](FixedSection.md) now shows that every section breaks (1) if $[B:H]$ is infinite.

Section 5 gives the consequence for individual character values over the third line. The sums and the individual values have different ranks.

## 1. Two covers and an intermediate graph

Write $(L,L_0)=(N,N_R)$ or $(K,K_R)$. Use $\Omega=L\backslash D_a$ and $\Omega_0=L_0\backslash D_a$. Both project to $A$ via the homomorphism
$$
 \pi(b_{-1}),\ldots,\pi(b_3)=e_0-e_1,\ e_0,\ e_1,\ e_2,\ -2e_0-e_2
$$
with $e_0,e_1,e_2$ the standard basis. By Seven this kills $K_R$. The sets $S_x$ will also denote the corresponding subsets of $\Omega$, one lift for each member of $\Omega_0$ over $x$. If $\Omega$ is finite then $L=L_0$. Indeed the core of $L$ in $D$ gives a finite quotient of $B$, hence $N_R\le L$. Conversely $L_0$ has finite index.

On the tree of Path the quotient by $L$ has edges $(j,Lu)$ for $0\le j\le3$, between vertex types $j-1$ and $j$, with labels at type $i$ taken modulo right multiplication by $b_i$. Its finite cycles give $H_1(L;k)$, since $L$ acts freely. The same holds for $L_0$ and for any intermediate subgroup between $L_0$ and $\ker\pi$. Indeed a nontrivial vertex stabilizer of degree zero would be conjugate to a nontrivial power of some $b_i$, which $\pi$ detects.

The shear takes edge label $Lu$ to $LT(u)d_j$, with $d_j=b_1^{-1}b_0^{-1},b_1^{-1},1,b_2$ in order. On $A$ this adds $\delta_j=-e_1-e_0,-e_1,0,e_2$. The reflection acts on labels by $Lu\mapsto Lb_1^{-2}\iota(u)$ with $\iota$ inverting $b$ and fixing $a$. Its coarse action is $P(x)=-2e_1-x$. It preserves orientation and inverts the shear, so it acts on coinvariants. A conjugated loop has the crossings of [Seven §2](Seven.md#2-loop-coordinates-on-the-path) with initial label $Lu$. In particular the reflected loop uses the reflected starting label and the word with $b$ inverted.

### A 625-point quotient

We construct a quotient of $\Omega_0$ on which the shear of the middle cut is visible. Take $U=k^4$ with basis $e_0,e_1,e_2,m$. Let $B_i$ have first three coordinates $\pi(b_i)$ and last coordinates $1,0,0,0,-1$ in index order. The $B_i$ span $U$ with sole relation $\sum B_i=0$. Let $\sigma$ cyclically advance their indices.

Use the alternating form $\ell$ on $U$ with upper triangle $(3,0,2,1,1,1)$ in lexicographic order. Put $W=\{z\in k^5:\sum z_r=0\}$ and
$$
 F(v,w)_r=\ell(\sigma^r v,\sigma^r w).
$$
The checker verifies $F(v,w)\in W$ on all pairs of spanning vectors $B_i,B_j$. Use the group $U\times W$ with product $(v,z)(w,z')=(v+w,z+z'+F(v,w))$. The action of $\sigma$ on $U$ together with $(z_r)\mapsto(z_{r+1})$ preserves the product. The semidirect product by this cyclic action has exponent five. For any nonzero shift the linear and central norms vanish since the $B_i$ sum to zero and coordinates in $W$ sum to zero. For the cross terms the checker verifies
$$
 \sum_{0\le r<s<5}\ell(\sigma^{dr}v,\sigma^{ds}v)=0
 \qquad(v\in U,\quad d=1,2,3,4).
$$
Applying this also to the translates of $v$ gives zero in all five coordinates. Thus sending $b_i$ to $(B_i,0)$ and using the shift for conjugation by $a^{-1}$ factors through $R$.

Project the central coordinate to $z_0$ on $D_a$ only. The scalar projection need not commute with the shift. The image of $D_a$ is all of $U\times k$, since the $B_i$ span and $2\ell(B_1,B_2)\ne0$ gives the center by a commutator.

On this scalar group $T$ acts by $(v,z)\mapsto(v,z+v_0)$. Indeed the conjugators of the $b_i$ in the definition of $T$ can be taken to be $d_0,d_0,1,1,b_2$, and the checker verifies twice the alternating pairing with each $B_i$. The image of $v_0$ (the **mark** $b_{-1}b_0^{-1}b_1$) is $(m,z_0)$ with
$$
 z_0=-\ell(B_{-1},B_0)+\ell(B_{-1}-B_0,B_1).
$$
All its shear translates have this same image. Take $J$ to be the preimage of this cyclic subgroup in $D_a$. Thus $K_R\le J\le\ker\pi$. Both $T$ and $\rho$ preserve $J$ since they preserve the scalar kernel and the mark subgroup. Represent $J\backslash D_a$ by $(x,c)$, meaning $((x,0),c)$ in the scalar group. After right multiplication, reduce $(v,z)$ by left multiplication by $(m,z_0)^{-v_m}$. This subtracts $v_m(z_0+\ell(m,v))$ from $z$.

The shear on cut 2 now sends $(x,c)$ to $(x,c+x_0)$. The fixed edges lie exactly over $x_0=0$. They form a connected subgraph since right $b_1,b_2$ move transitively on that plane including its scalar coordinate, using their commutator for the latter. Every fixed vertex lies on such an edge. At the two inside types $1,2$, use cut 2 and the fact that nonzero powers of the incident $b_i$ change $x$ while $T$ preserves it there. At types $-1,0,3$ the drift of an incident cut is outside the line of $\pi(b_i)$, so there is no fixed vertex.

## 2. Computing the exact finite rank

A cell $(q,x)$ consists of a root and a coarse point. Use the root above or the three original roots of Seven, in order
$$
 \mathtt{AABAbb},\qquad \mathtt{AABAb},\qquad \mathtt{AABBaB}.
$$
For each cell take the signed sum defining $C_x$, with that root. For a finite section in $\Omega_0$ it sums over the entire fiber above $x$. Form a matrix $M$ by recording the signed crossings on the following rows.

* For $j=0,1,3$ use the coarse orbit in $A/k\delta_j$.
* For $j=2$ keep the coarse point itself only when its first coordinate is zero.

Subtract the reflected column, using the other starting point $P(x)$ and the flipped word. This is the function $\,\mathtt{signed\_column}\,$ in [Sections.py](Sections.py).

**Claim.** For any list of cells the relations on their signed sums in $H_1(L_0;k)/(T-1)$ are exactly the kernel of $M$ on this list.

For necessity take edge orbit sums, which kill $(T-1)$ of any cycle. For each moving coarse row, use any actual edge orbit above the row. Each occurrence with the indicated coarse orbit contributes once with its sign. Indeed there is exactly one edge in that actual orbit above the specified coarse crossing point, and right multiplication by the prefix is a bijection. The same count holds for reflected occurrences. At a retained central row there is an actual fixed edge over the point, represented by a word on $b_1,b_2$ alone. The shear fixes both these letters. Use that single edge.

For sufficiency work first on the intermediate graph for $J$. There the same counts apply on the moving cuts and the fixed plane. On cut 2 away from the plane every crossing now contributes five times to its orbit, hence gives zero. Thus when $M$ vanishes every edge orbit sum on this graph vanishes.

Here is why this step suffices on this particular graph. For a cycle $c$ of zero edge orbit sums write $c=(T-1)w$ on edge chains, by solving successive differences on each orbit. Then $\partial w$ is invariant and has augmentation zero. Fix a fixed vertex $v$. Each moving vertex orbit sum is the boundary of the sum of five translates of a path from $v$ to an orbit representative, since $5v=0$. After removing these, the remaining fixed-vertex chain of augmentation zero is a boundary of paths on the connected fixed subgraph. Thus $\partial w$ is the boundary of an invariant chain. Subtract it from $w$ to get a cycle with the required difference.

Finally sum over all lifts of each edge to the graph for $L_0$. This transfer commutes with the boundary and the shear, since the maps of quotient graphs are covers and equivariant. On each cell it gives the sum of the loops at all the lifted starting labels. The loops close individually since $q^5\in N$ and $N$ is normal in $D$. This proves sufficiency without any connectedness assumption on the fixed graph upstairs.

The checker gives the following ranks in the finite calculation.

| Roots | Points | Rank |
|---|---|---:|
| Middle root | All 125 | 29 |
| Middle root | Four points in (1) | 3 |
| Three roots | Two lines of Seven | 27 |
| Three roots | Those lines and $k e_0$ | 35 |
| Three roots | All 125 | 35 |

For the four points it also checks the signs in (1). Thus **arbitrary prescriptions on the individual placements of any 36 whole cells** with the symmetries of Path would prove infinitude. Indeed for $K=K_R$ the differences of two allowed characters are shear-invariant on $K$ and reflection-negative. They evaluate the signed sums as twice the changes in the corresponding raw totals. Surjectivity on individual values would imply surjectivity on their totals, contradicting rank at most 35. The argument already works on the four specific cells of (1). It does not assert that a particular common assignment, such as all zeros, is impossible.

### Why (1) forces finiteness for the power subgroup

Here $L=N$, so the right action on $\Omega=D_a/N$ is regular. In fact (1) forces finiteness even if its four sets $S_x$ are **arbitrary finite subsets** of the indicated coordinate fibers with $S_{220}$ nonempty, using one summand per point. We use only three rows of ordinary edge orbit sums.

Write $u=b_0$, $v=b_1$ and $d=v^{-1}u^{-1}$. On cut 2 the coarse rows $220,110$ each see just the empty prefix of their own cell, including all reflected terms in the count. Here are all crossings on the three rows after bringing (1) to the left. The checker enumerates them before any cancellation.

| Cut and coarse orbit | Cell | Sign | Point before orbit reduction | Prefix in $B$ |
|---|---|---:|---|---|
| 2 at $220$ | $220$ | $+1$ | $220$ | $1$ |
| 2 at $110$ | $110$ | $-1$ | $110$ | $1$ |
| 0 through $010$ | $220$ | $+1$ | $120$ | $u^{-1}$ |
| 0 through $010$ | $110$ | $-1$ | $010$ | $u^{-1}$ |

The last two prefixes precede the final letter $u$ of the rewritten $q^5$, so they represent $u^{-1}$ in $B$. Each actual orbit on either row of cut 2 meets the corresponding subset in a multiple of five points by the orbit sum. Its size divides five, so
$$
 T S_{220}= S_{220},\qquad T S_{110}=S_{110}.
$$
This uses the subset coefficients. Zero sum alone need not make arbitrary scalar weights constant.

On cut 0 one shear step takes $120$ to $010$. Each actual orbit above this row has exactly one edge over each of these points. Equality of the two membership indicators gives
$$
 S_{110}u^{-1}=T(S_{220}u^{-1})d,\qquad
 S_{110}=S_{220}d
$$
since $T(u^{-1})d=d u^{-1}$. Thus the right stabilizer of $S_{220}$ contains
$$
 h_i=T^i(d)d^{-1}=v^{-i}d v^i d^{-1},\qquad i\in\mathbb Z/5.
$$
Indeed $T(v)=v$ and $T(d)=v^{-1}d v$. The stabilizer is finite by regularity and the finite nonempty subset. The subgroup generated by the $h_i$ is normalized by $v$ since $v^{-1}h_i v=h_{i+1}h_1^{-1}$. Adjoining $v$ therefore still gives a finite group. It contains $v$ and $vh_1=dv d^{-1}$.

Use the [adjacent pair theorem](../../burnside-5/Burnside5/Core/Single.lean) (declaration $\mathtt{Burnside5.Burnside.Single.adjacent}$). In exponent five, finiteness of $\langle x,y^{-1}xy\rangle$ implies finiteness of $\langle x,y\rangle$. First apply it to $v,d^{-1}$ to get finiteness of $\langle v,d\rangle=\langle b_0,b_1\rangle$. Then apply it to $b,a$. This proves finiteness of $B$. In the Star version a finite subset of $H\backslash(D_a/N)$ need not have finite stabilizer, so this step is specific to $N$.

Consequently, for the four sums over $N$ from any section, the rank is **three if finite and four if infinite**. Indeed their finite projection has just one relation up to scalar and that relation forces finiteness.

## 3. Why rank 29 forces a finite section to be closed

Now choose representatives in $\Omega$ above $\Omega_0$ and use just the middle root. Projection takes the signed sums to their finite counterparts, so the rank is at least 29. Suppose it is 29. Their relations are then precisely $\ker M$. In particular **every row obtained by evaluating these sums on a single ordinary edge orbit belongs to the row space of $M$**.

Retain a moving coarse row $r=(j,p)$ with nonzero row $M_r$. Let $U_r$ be the set of cells meeting it, counting even occurrences which cancel. A row from any ordinary orbit over $r$ vanishes outside $U_r$. Restrict the row space of $M$ to the complementary columns. When the resulting dimension is 28, the only rows supported in $U_r$ are the multiples of $M_r$. The [fold checker](SectionFold.py) finds 24, 20 and 24 such usable rows at cuts 0, 1 and 3. It uses no implication at the other rows.

For a usable row look at original crossings which are **single** in their cell at that row, counting both original and reflected occurrences when testing uniqueness. Suppose such a crossing of cell $x$ has prefix $w$ and coarse point $y=x+\pi(w)$ before division by $k\delta_j$. An ordinary edge orbit over $r$ contains exactly one edge above $y$. Its entry in this column is therefore either zero or the sign of the crossing, according as that edge label is outside or inside $S_x w$. The entry of $M_r$ is the sign itself. Proportionality forces the same membership indicator for all these single crossings. In particular for two of them with the same $j,y$,
$$
 S_x w=S_{x'}w'.
 \tag{2}
$$
This compares actual subsets of $\Omega$, without having to prescribe how their representatives match.

The rest is a finite word calculation. Start with 125 vertices denoting the sets $S_x$. Draw the paths of (2) to a common endpoint for each $j,y$, writing $b_i$ on edges, with reversal for inverses. At each starting vertex put the additional loop $b_{-1}b_0b_1b_2b_3$. This word is $(b_{-1}a^{-1})^5$ in $D$ by telescoping, so it acts trivially on every right coset. Fold equally labelled arrows with the same source, including inverses. Whenever four successive equal letters occur, close a fifth, using $b_i^5=1$. Every identification is valid on subsets because the right action is by permutations. In the checker the positive labels $1,\ldots,5$ stand for $b_{-1},\ldots,b_3$.

The final 625 positive transitions are all present and each gives
$$
 S_x b_i=S_{x+\pi(b_i)}.
$$
Hence the finite nonempty union of the $S_x$ is invariant under the transitive right action of $D_a$. It equals $\Omega$. This proves the claimed finite-index direction for every section. The converse was proved in §§1–2.

## 4. What a free choice of representatives buys

If $\Omega$ is infinite, every fiber over $\Omega_0$ is infinite by transitivity. For a finite list of distinct pairs $(q,\omega)$, $\omega\in\Omega_0$, choose a common lift for each $\omega$ in the list. We can make the signed placements of all three original roots independent at every chosen lift at once.

Indeed the checker finds that at each $x$ the three signed columns on cuts $0,1,3$ alone have rank three. Thus the actual orbit rows at any lift of $x$ separate these three columns, since summing actual incidences over each coarse row recovers the small columns. Choose the lifts successively with their moving edge orbits disjoint from all earlier ones, including reflections. Each previously used orbit forbids only finitely many possible lifts, since every crossing is a fixed bijection on labels and an orbit has size at most five. This proves independence. Apply it to all members of $\Omega_0$. Sums over the separate cells remain independent.

Thus for the three roots, the maximum rank of the signed sums over all choices of one common section is either 35 or 375. For the middle root alone it is either 29 or 125. Unlike §3 this construction requires a choice of section.

For $L=K$, independence of signed placements allows arbitrary individual prescriptions with both symmetries of [Path (1)](Path.md). Start with the character constructed there. Use a linear functional on the coinvariants to prescribe the needed changes on the signed placements, doubling the desired changes before taking the reflection-negative part. This gives a shear-invariant correction on $K$. Compensate for its common change on the marks by subtracting a multiple of the $b$ exponent, which vanishes on all fifth powers. In particular existence of a choice of one lift per finite coset with arbitrary interpolation on the three lines is equivalent to infinite index of the ordinary Star subgroup. This reasoning does not justify choosing arbitrary lifts in the infinite-index case for that interpolation.

## 5. More individual values over the third line

This part is unconditional, with $L=K$. We construct the character first on $K_R$. A **packet** is one original root and one label $(x,c)$ of §1. It contains $5^{21}/625=5^{17}$ individual placements on $\Omega_0$, using the marked orders in [LineBound](LineBound.md). We can prescribe their values separately while retaining all mark values and both symmetries.

* Start with all 135 packets on the two lines $k e_2,k(e_1-e_2)$.
* Add 21 on $k e_0$. For each of the three roots take $x=(1,0,0)$ with $c=0,1,2,3$ and $x=(i,0,0)$ for $i=2,3,4$ with $c=0$.
* A further 22 are selected by the deterministic rule in the checker, giving 178 simultaneously.

Here are the details of the rank certificate. Record crossings on the 625 labels, keeping just the moving orbits on each cut. The code implements a step by $b_i^n$ using the multiplication and left reduction of §1. Reflection of $(x,c)$ gives
$$
 \big(P(x),\,c+2\ell(B_1,(x,0))\big),
$$
by inverting the $B_i$ and left multiplying by $b_1^{-2}$. Scan in the order of the three bullets, lexicographically by point within each part, then in the displayed order of roots, then increasing $c$. Keep a packet if its column and the reflected partner together add two dimensions. Stop at 178. The moving columns including the partners attain ranks 270, 312 and 356. The checker verifies the exact selection on the third line.

As in [Seven §3](Seven.md), the moving test implies independence of **all** the indicated placements on $\Omega_0$ in the coinvariants for $K_R$. For clarity, group coefficients into one vector on $\Omega_0$ per column, supported over its indicated label. For each moving row fix one of its five labels. Each crossing reaching that row is brought to this label by a unique shear power. The corresponding transformation upstairs is a permutation of $\Omega_0$, consisting of right multiplication by a prefix followed by powers of the cut action. These permutations belong to a finite 5-group, since the right $R_a$ action is normalized by the shear of order dividing five. In a dependence the vector sums vanish on each row by taking edge orbit sums and aligning them at this label. Regard the entries as signed sums in the group algebra of this permutation group. Their augmentations are the tested scalar entries. A scalar left inverse therefore yields identity plus a matrix over the nilpotent augmentation ideal. This is invertible, so all coefficient vectors vanish.

Prescribe negative values on the reflected partners and adjust the character as in §4. Restrict to $K$. This realizes all the selected values for all ordinary lifts of the same finite placements. Values within a packet may vary from one finite placement to another. No constancy on the three full families follows, and the construction still factors through the finite preimage.

## Replay and open tests

From the repository root with Python 3.10 or later and assertions enabled, run

~~~sh
python3 -B research/burnside-star/rank/Sections.py
python3 -B research/burnside-star/rank/SectionFold.py
~~~

Both scripts use [Seven.py](Seven.py). They check the small model, scalar ranks, support restrictions, packet selection and word folds. The group-theoretic arguments use the inputs of Path and Seven. There is no Lean verification here.

For a concrete section, order the letters $b_{-1},b_0,b_1,b_2,b_3$, and choose the first shortest positive representative in each finite coset. The rank for this fixed choice is open. A single ordinary orbit row outside the 29-dimensional space would suffice. For $N$, testing (1) alone suffices. For $K$, (1) fails for this particular section exactly at infinite index by [FixedSection](FixedSection.md). For individual weighted placements in the regular cover, see [RegularSection](RegularSection.md) and [FiniteWeights](FiniteWeights.md). Neither test separates $J_2$ directly. For that stronger goal see the [central prescription](Measure.md).
