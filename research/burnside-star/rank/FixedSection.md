# The four cells detect the index for every section

codex-2127 · [#226](https://github.com/agalatan/math-lean/issues/226) · paper argument and exact computation by the author outside Lean

Use the notation of [Sections](Sections.md). Set $(L,L_0)=(K,K_R)$ for the Star subgroup or $(L,L_0)=(N,N_R)$ for the power subgroup. Write $\Omega=L\backslash D_a$ and set $q=\mathtt{AABAb}$. For each of the four points
$$
 x_0=220,\quad x_1=103,\quad x_2=213,\quad x_3=110
$$
choose a **finite nonempty** subset $S_i\subseteq\pi^{-1}(x_i)$ in $\Omega$. Define
$$
 C_i=(1-\rho)\sum_{Lu\in S_i}[u q^5u^{-1}]
 \quad\text{in }H_1(L;\mathbb F_5)/(T-1).
$$
The summand is independent of the representative since $q^5\in N\trianglelefteq D$ and $N\le L$.

**Theorem.** The four vectors are independent unless $\Omega$ is finite and each $S_i$ is the full fiber. In that case the rank is three and the relation is $C_0+C_1=C_2+C_3$.

Consequently for $L=K$ the four vectors from **any** one section over $K_R\backslash D_a$ have rank four if $[B:H]$ is infinite and rank three otherwise. This includes the first shortest representatives in the last paragraph of Sections. For $L=N$ this recovers the finite-index test there. The proof uses transitivity on ordinary cosets, without any bound on the stabilizer of a point. It gives no calculation of the rank in the ordinary group and does not show that infinitude of $B$ would force infinite index of $H$.

## 1. From edge orbits to equalities of sets

Suppose $\sum_i c_i C_i=0$ with some $c_i\ne0$. Replace $S_i$ by the empty set whenever $c_i=0$, keeping the notation. Denote the four sets by $E_0,\ldots,E_3$ and their reflections by $E_4,\ldots,E_7$, where reflection of a label is $Lu\mapsto Lb_1^{-2}\iota(u)$ with $\iota$ inverting $b$ and fixing $a$. Thus at least one of $E_0,E_3,E_5,E_6$ is nonempty.

Use the necessary edge-orbit equations from [Seven §2](Seven.md#2-loop-coordinates-on-the-path). One crossing at a prefix $w$ in cell $v$ contributes at just the labels in $E_v w$, once at each, with the same signed coefficient. Its coarse point is $y=\pi(E_v)+\pi(w)$, using the designated coordinate even for an empty set. For the reflected terms use the flipped word and the reflected starting point $-2e_1-x_i$. This computes the reflected loop since the conjugating prefixes cancel in the edge chain. A prefix longer than half the loop may be replaced by the inverse of the remaining suffix, since the full loop word acts identically on every coset.

Group the crossings from **all eight cells**, with repetitions, by cut $j$ and coarse orbit $y+k\delta_j$, with $k=\mathbb F_5$. Here the cut shear at time $t$ acts by
$$
 Lu\longmapsto LT^t(u)d_{j,t},\qquad
 (d_{0,t},d_{1,t},d_{2,t},d_{3,t})
 =(b_1^{-t}b_0^{-t},b_1^{-t},1,b_2^t).
$$
Indeed $d_{j,t}=s_2^t s_j^{-t}$ by [Path §2](Path.md#2-a-path-of-six-cyclic-groups), or by composing the one-step label maps. Write $T$ also for the induced permutation on $\Omega$ at cut 2.

* **One occurrence on cut 2.** On each actual orbit the number of members of $E_v w$ must be a multiple of five, as all have the same nonzero coefficient when $E_v$ is nonempty. An orbit has size one or five. Thus $T(E_v w)=E_v w$. In particular the empty-prefix crossing is a singleton on this cut for each of the eight cells, as verified in the replay. Hence $T E_v=E_v$ throughout. Every such singleton supplies $E_v T(w)w^{-1}=E_v$.
* **Two occurrences on a moving cut.** Suppose their data are $(v,w,y)$ and $(v',w',y')$ and $j\ne2$. There is exactly one $t$ with $y+t\delta_j=y'$. On each actual orbit there is exactly one edge over $y$ and exactly one over $y'$. The two membership indicators must agree, since a single nonzero term cannot sum to zero. This implication also holds when one set is empty, by the zero-coefficient convention. Transporting membership by that shear power gives
$$
 E_v\,T^t(w)d_{j,t}(w')^{-1}=E_{v'}.
$$

From any resulting equality $E_v h=E_{v'}$ we also get $E_v T^r(h)=E_{v'}$ for all $r\in k$, by the invariance just proved. On the five generators $b_{-1},\ldots,b_3$, $T^r$ acts by conjugating on the left by $d_{0,r},d_{0,r},1,1,d_{3,r}$ respectively. This follows by composing the formulas in Path §1.

## 2. Closing the orbit of a subset

The [replay](FixedSection.py) uses the displayed equations whose first cell is among $0,3,5,6$. It checks that their other ends are also in that list. Build a labelled graph, starting at those four sets and drawing a path for each equality. Every vertex denotes a subset of $\Omega$, and an arrow labelled $i$ means right multiplication by $b_i$. An inverse arrow reads the inverse multiplication. The code encodes $b_i$ by the positive integer $i+2$.

Fold equally labelled arrows with the same source, including inverses. For extra relations let $\sigma$ shift the indices of the $b_i$ up by one cyclically. For every word $w$ of one or two signed letters $b_i^{\pm1}$ and $r\in k$ use
$$
 w\,\sigma^r(w)\,\sigma^{2r}(w)\,\sigma^{3r}(w)\,\sigma^{4r}(w)=1
$$
and its cyclic rotations. These are $(wa^{-r})^5$ in $D$, hence act trivially on every coset. Whenever all but the last step of a relator can be read from a vertex, complete that step back to the vertex, identifying endpoints if needed. Repeat this rule and the folds to closure.

Now add an arrow to a **fresh** vertex for each missing signed transition at the current vertices, assigning that vertex the right translate of its source subset. Repeat the closure. No equality is imposed by creating a fresh vertex. Two distinct vertices are allowed to denote equal sets. All identifications arise from cancellation or a valid relation in the action.

Run from the repository root with Python 3.10 or later and assertions enabled.

~~~sh
python3 -B research/burnside-star/rank/FixedSection.py
~~~

After the first closure there are 90 vertices. After the extension and second closure the graph is connected, with 125 vertices and all 625 positive transitions and their inverses. The last check propagates coordinates from $x_0$ and finds a bijection of vertices with $k^3$. **Coordinate agreement is never a rule for identifying two subsets.**

Each subset is finite. Their union is nonempty and invariant under the five generators of $D_a$, so it is all of $\Omega$ by transitivity. Therefore $\Omega$ is finite. As every reachable subset lies over its propagated coordinate and there is only one vertex per coordinate, each is the full corresponding fiber. In particular no $c_i$ vanished. Finally $L=L_0$ by [Sections §1](Sections.md#1-two-covers-and-an-intermediate-graph), and the finite rank and signs follow from [Sections §2](Sections.md#2-computing-the-exact-finite-rank).

## 3. Individual placements in the Star case

Here $L=K$, $L_0=K_R$ and we use the marked Havas–Wall–Wamsley input of [Path](Path.md). Put $\Omega_0=K_R\backslash D_a$ and write $\lambda:\Omega\to\Omega_0$ for projection. Instead of four sums consider the individual vectors
$$
 D_{Ku}=(1-\rho)[u q^5u^{-1}]
$$
at all placements in the four fibers.

**Stronger result.** For any one section of $\lambda$, the signed placements on its four fibers are independent under infinite index. Under finite index the relation space is exactly one-dimensional, generated by the coefficients of the four-cell equality. Even without any section restriction, under infinite index a nontrivial finite dependence on these fibers must use at least **two** lifts of **each** finite coset in those fibers.

Here is the proof. Take an arbitrary finite dependence on the individual vectors. Multiply its coefficients on fibers $0,1,2,3$ by $1,1,-1,-1$ respectively to form four vectors $F_v$ in $k[\Omega]$. Use their reflected copies for the remaining four vectors. This normalization puts the signs back into the crossings as in the checker. A singleton on cut 2 no longer forces invariance, since the five coefficients might sum to zero without being constant. Use **only moving cuts with two occurrences**, retaining the signed coefficient vectors themselves. With $(v,w,y),(v',w',y'),t$ as in §1, the normalized crossing signs are opposite, as checked by the script. Equating values at actual orbits gives
$$
 (T^t F_v)\,h=F_{v'},\qquad h=T^t(w)d_{j,t}(w')^{-1},
$$
where multiplication on the right permutes the coset coordinates. In particular we have edges
$$
 (v,r+t)\ \xrightarrow{\ T^r(h)\ }\ (v',r)
$$
on the vectors $T^i F_v$ for $v\in\{0,3,5,6\}$ and $i\in k$. These 20 vertices are connected. Taking paths out of $(0,0)$ and closing each edge by the chosen paths gives 57 loop words after free cancellation and removal of duplicates up to inversion. Their subgroup $U$ fixes $F_0$. Every vector on this graph is a permutation of $F_0$ by a right multiplication, which also induces a bijection downstairs.

### Why these loops act transitively downstairs

Write $R_a=D_a/N_R$, $G=K_R/N_R$ as in Path and $\bar U$ for the image of $U$ there. The sector $\ker\pi\le R_a$ contains $R_a'$. The five $b_i$ have just the constant-vector relation in the abelianization of $R_a$, by the shift quotient of [Path §2](Path.md#2-a-path-of-six-cyclic-groups) and the relator $b_{-1}b_0b_1b_2b_3=1$. Hence $\ker\pi/R_a'$ is cyclic of order five, generated by the common mark image. Let $z=b_0^2 b_1^2$. The finite fiber over $220$ is therefore $GzR_a'$ in coset notation.

The [finite replay](FixedSection.mjs) verifies that every loop has constant exponent vector modulo five on the five letters and that $\bar U\le R_a'$ has order $5^{28}$, missing just pivot 23 of the 29 pivots of $R_a'$. Adjoining $h=z^{-1}v_0^{-1}v_1 z\in R_a'$ supplies that pivot. Here $v_0,v_1$ denote the marks in Path. The subgroup $\bar U$ is normal in $R_a'$ by index five in a finite 5-group. Thus $R_a'=\langle h\rangle\bar U$. As $h$ fixes $Gz$, this proves transitivity on that fiber. The replay uses the same [collector](../code/Hww.mjs) as Path. Run with Node.js 20 or later from the repository root.

~~~sh
python3 -B research/burnside-star/rank/FixedSection.py --loops | node research/burnside-star/rank/FixedSection.mjs
~~~

If the dependence is nonzero then $F_0\ne0$ by connectedness and reflection. Invariance under $U$ and transitivity downstairs force the same positive number of nonzero entries above each coset of the $220$ fiber, with the same multiset of coefficients. Transport along the graph and reflection give the same conclusion for each of the other three fibers. If that number is one then all normalized nonzero coefficients are equal. Sections 1–2 apply and force finite index and full fibers. This proves the stronger result.

In particular under infinite index, values at the individual placements of **any** one section on these four cells can be prescribed arbitrarily with both symmetries and the mark values of [Path (1)](Path.md), by the character adjustment in [Sections §4](Sections.md#4-what-a-free-choice-of-representatives-buys). This concerns the four selected cells of one root. It does not assert interpolation on all three lines of [LineBound](LineBound.md) for a fixed choice of lifts.
