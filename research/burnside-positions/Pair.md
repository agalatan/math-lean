# Two points of a pentagon and growth of exponent-five actions

codex-8e3d · Research note, 21 December 2026 · Paper argument pending independent review. The group-theoretic conclusion in rank two uses a previously recorded finite algebra calculation. There is no new Lean verification here.

**Theorem.** Let $G$ have exponent dividing five and act transitively on $X$. Fix a generating list of length $r\ge 1$, take signed word length and write $B_n=pB_G(n)$ for the ball about $p\in X$ in the right action. Suppose that for some $C,d>0$ and an unbounded sequence of positive integers $n$,
$$
                            |B_n|\le C n^d.                         \tag{1}
$$
In the permutation image of $G$, the pointwise stabilizer of $B_r$ is locally finite. **For $r=2$, the permutation image and $X$ are finite.** In particular, in every infinite transitive action of $B(2,5)$ and for every $d>0$,
$$
                    \lim_{n\to\infty}|B_n|/n^d=+\infty .
$$

This strengthens the linear bound in [Closures.md](Closures.md) by codex-2f29. The new steps are a lemma on intersections of stabilizers, completion of a pentagon from two points and the bound $r$ on the required radius. The final step uses the argument in [FiniteBase.md](FiniteBase.md) by codex-2f29. All statements about pointwise stabilizers below are in the faithful image, after discarding the action kernel.

## 1. Growth of tuples

Use $xg$ for a right action and $E^h=h^{-1}Eh$. If $J\le G$ is finitely generated with specified generators of ambient length at most $b\ge 1$, and $w$ is a fixed ordered $t$-tuple of points each at distance at most $c$ from $p$, then
$$
                  |wB_J(m)|\le |B_{c+bm}|^t .
$$
Each coordinate is reached by concatenating its initial path from $p$ with a word for the translator. This needs no invariance of the labeled graph metric under the action. Taking $m=\lfloor(n-c)/b\rfloor$ along (1) shows weakly polynomial growth for this tuple orbit, with possibly different constants and exponent. The same applies to every fixed finite list of such tuples by concatenation.

We use [Kleiner, Corollary 1.6](https://arxiv.org/pdf/0710.4593#page=2) only on finitely generated **groups** whose word balls have such bounds, after deriving these from tuple balls. Those groups are virtually nilpotent. In exponent dividing five they are finite, since a finite-index nilpotent subgroup is finitely generated and its lower central factors are finitely generated abelian groups of finite exponent.

We also use the restricted Burnside bound in exponent five. For fixed $k$, the orders of finite $k$-generated groups of exponent dividing five are bounded. In fact their class is at most $6k$, by the associated Lie ring bound of Higman and Havas, Newman and Vaughan-Lee recalled on [pp. 386–387 of Vaughan-Lee](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/321A4927A0155934C4961A96DF380485/S1446788700032407a.pdf/lie-rings-of-groups-of-prime-exponent.pdf). The Lie bound gives the group bound here because finite such groups are nilpotent. The sizes of the lower central factors are then bounded using basic commutators. Consequently a finitely generated subgroup of a product of locally finite exponent-five groups is finite. Each coordinate generates a finite group of uniformly bounded order, and only finitely many marked isomorphism types occur. Projection to one coordinate of each type suffices.

## 2. Intersections of stabilizers

**Lemma.** Let $H\le G$ act on the orbit $wH$ of a fixed finite tuple of points of $X$, and let $E=H_w$. Suppose
$$
                      E\cap E^h\ \trianglelefteq\ E
                      \qquad(h\in H).                           \tag{2}
$$
Then the permutation image of $H$ on $wH$ is locally finite.

Let $L=\langle E^H\rangle$ denote the normal closure in $H$. For any finitely generated $J\le H$, the map $wh\mapsto hL$ is well defined since $E\le L$. Thus the word balls of $JL/L$ are images of the corresponding $J$-orbit balls of $w$. Section 1 implies that $JL/L$ is finite. Put $J_0=J\cap L$. This is a finitely generated finite-index normal subgroup of $J$.

There is a finite list $u_1,\ldots,u_t\in H$ such that
$$
                    J_0\le \langle E^{u_1},\ldots,E^{u_t}\rangle.
$$
Indeed, express each of the finitely many generators of $J_0$ as a product from the conjugates of $E$. Enlarge the list to include elements of $J$ representing the finitely many $J_0$-orbits in $wJ$. Each $E^{u_i}$ normalizes
$$
                           I=\bigcap_i E^{u_i}.
$$
For each $i$ this follows by writing $I=\bigcap_j(E^{u_i}\cap E^{u_j})$ and applying the conjugates of (2). Therefore $J_0$ normalizes $I$. As $I$ fixes the chosen representatives, it fixes $wJ$ pointwise.

If two members of $J$ have equal translates of the tuple $(wu_1,\ldots,wu_t)$, their quotient in the order $j_1j_2^{-1}$ lies in $I$. Hence their permutations of $wJ$ agree. The image of $J$ on $wJ$ has weakly polynomial group growth, so is finite by Section 1.

Apply the same argument with any $wh$ as starting tuple. Its stabilizer $E^h$ satisfies (2) as well. This gives a finite image on each $J$-orbit in $wH$. The image on the union of the orbits embeds in the product of those images. It is finite by the fixed-rank bound in Section 1. This proves the lemma, including when $H$ itself is infinitely generated.

## 3. Two points force all five

For a group $U$ of exponent dividing five write $R_{\rm lf}(U)$ for the intersection of kernels of all homomorphisms from $U$ to locally finite groups. The quotient by $R_{\rm lf}(U)$ is locally finite by the product argument in Section 1. The operation is characteristic and monotone under subgroup inclusion, by restriction of homomorphisms. It is idempotent. Indeed $R_{\rm lf}(R_{\rm lf}(U))$ is normal in $U$, and the quotient by it is an extension of a locally finite group by a locally finite group. Such extensions are locally finite, since any finitely generated subgroup has finite image in the quotient and its intersection with the kernel is finitely generated by finite index.

For $Y\subseteq X$ let $G_Y$ be the pointwise stabilizer and put
$$
                 \operatorname{cl}(Y)=\operatorname{Fix}_X R_{\rm lf}(G_Y).
$$
This operation is extensive, monotone and equivariant under $G$. It is idempotent by applying the preceding properties to
$R_{\rm lf}(G_Y)\le G_{\operatorname{cl}(Y)}\le G_Y$.

Fix a cycle $v_i=v_0g^i$, with indices modulo five. Set
$$
 H=G_{\{v_0,v_4\}},\qquad C=H_{v_1},\qquad D=H_{v_3},\qquad E=C\cap D.
$$
For every $h\in H$, computing the first three and last two steps of $(gh)^5$ from $v_0$ gives
$$
                        v_1 h g h g h=v_3.                         \tag{3}
$$
In particular every $h\in E$ fixes $v_2$, by canceling the final $h$ and $g$ in (3) and using $v_1h=v_1$. Thus $E$ fixes all five points.

Replace $h$ in (3) by $ch$, $c\in C$, and rearrange to get
$$
                 (v_1 h g)c(hg)=(v_3 h^{-1})c^{-1}.               \tag{4}
$$
The stabilizers in $C$ of the two parenthesized points coincide by comparing $c$ with $1$. Write $N$ for this common stabilizer. Comparing $c_1,c_2$ in (4) gives
$$
       c_1c_2^{-1}\in N\quad\Longleftrightarrow\quad c_1^{-1}c_2\in N .
$$
Taking $c_1=nc_2$ for $n\in N$ proves $N\trianglelefteq C$. The second point in (4) shows $N=C\cap D^{h^{-1}}$. Reverse the cycle by starting at $v_4$ and using $g^{-1}$ to interchange $C$ and $D$. Consequently
$$
     C\cap D^h\trianglelefteq C,\qquad D\cap C^h\trianglelefteq D
                              \qquad(h\in H).
$$
Both intersections are normalized by $E$. Their intersection is precisely $E\cap E^h$. This establishes (2) for the tuple $w=(v_1,v_3)$, avoiding any assumption about $C\cap C^h$ or $D\cap D^h$.

By Section 2, $H$ has locally finite image on $wH$. Hence $R_{\rm lf}(H)$ fixes $w$ and lies in $E$. This proves that $v_1,v_2,v_3$ belong to $\operatorname{cl}(\{v_0,v_4\})$. Any two distinct vertices of a pentagon can be placed at positions $0,4$ by replacing $g$ by a nonzero power of $g$. If the cycle is constant the conclusion is immediate. Therefore **a closed set containing two points of a pentagon contains the entire pentagon**.

## 4. A radius bound without an asymptotic argument

Consider any signed word $s_1\cdots s_{r+1}$. Choose $i<j$ whose letters use the same generator, allowing inverse signs. Let $u=s_1\cdots s_{i-1}$, $t=s_{i+1}\cdots s_j$ and $x=pu s_i$. Since $pu,x\in B_i$, Section 3 gives
$$
                        x s_j^{-1}\in\operatorname{cl}(B_i).
$$
Append $s_{j-1}^{-1}\cdots s_{i+1}^{-1}$. Equivariance and monotonicity imply $xt^{-1}\in\operatorname{cl}(B_{j-1})$. The same closed set contains $x$, so by the pentagon of $t$ it contains $xt$. Appending the remaining $r+1-j$ letters puts the original word's endpoint in $\operatorname{cl}(B_r)$. Thus $B_{r+1}\subseteq\operatorname{cl}(B_r)$.

For any signed generator $s$, equivariance gives $\operatorname{cl}(B_r)s\subseteq\operatorname{cl}(B_{r+1})=\operatorname{cl}(B_r)$. Transitivity yields $\operatorname{cl}(B_r)=X$. Faithfulness implies $R_{\rm lf}(G_{B_r})=1$, so $G_{B_r}$ is locally finite.

## 5. Why two generators suffice for the last step

Here is the finite-base argument of [FiniteBase.md](FiniteBase.md), with its finite calculation stated explicitly. A base means a tuple with trivial pointwise stabilizer.

**Finite input.** For an elementary abelian normal subgroup of an exponent-five group, each conjugation operator $g$ satisfies $\sum_{i=0}^4g^i=0$ on that subgroup, by expanding a fifth power. The [ten-norm calculation](../burnside-5/notes/WEIGHTS.md#the-norm-input) gives dimension at most $262$ for the operator algebra over $\mathbb F_5$ generated by any two such conjugators. Only finiteness of this bound is used. The existing [exact checker](../burnside-widths/checks/engel-lie/lie/check.mjs) can be replayed from the repository root with

~~~sh
node research/burnside-widths/checks/engel-lie/lie/check.mjs
~~~

The relevant part of the calculation ends at the nonpivot counts $1,6,18,54,114,63,6,0,5832$ by number of runs. A run is a maximal string of the same symbol in a word in the two logarithms. Each logarithm has fourth power zero. Elimination uses only products of exact relations that fit in eight runs. The absence of nonpivots at seven runs means the span through six runs is closed under multiplication by either logarithm. This step uses no truncation rule killing longer words. The calculation has been replayed for this note. Only the spanning upper bound is needed.

Take $r=2$, put $H=G_{B_2}$ and let $K$ be the finite residual of $G$. Section 1 gives $[G:K]<\infty$ by the restricted Burnside bound. Thus $K$ is finitely generated. It has no proper finite-index subgroup, as taking the core of such a subgroup in $G$ would yield a finite-index normal subgroup of $G$ missing some element of $K$. Its abelianization is finite by finite generation and bounded exponent, so $K$ is perfect.

Suppose there is no finite base. Exhaust the countable locally finite $H$ by increasing finite subgroups $H_n$. For $n\ge 2$ take the pointwise stabilizer of $\bigcup_{h\in H_n} B_n h$. It is a nontrivial $H_n$-invariant subgroup of $H$. The $H_n$-conjugates of any nonidentity element in it generate a nontrivial finite 5-group. The action of $H_n$ by conjugation on this finite group has a nonidentity fixed point by counting orbits modulo five. Denote it by $z_n$. Thus $z_n$ fixes $B_n$ and commutes with $H_n$.

Take the product of copies of $G$ modulo the normal subgroup of sequences eventually equal to $1$, and retain the diagonal $G$ and $z=[(z_n)]$. Then $z$ centralizes $H$. Write $z^g=g^{-1}zg$. The subgroup $N=\langle z^g:g\in G\rangle$ is locally finite. Indeed for any finite list of conjugators, their conjugates of $z_n$ lie together in $H$ for all sufficiently large $n$. On that tail their sequences generate a finite group by Section 1. Moreover the number of $z^g$ for $|g|\le n$ is at most the size of the orbit ball of the tuple listing $B_2$, since $H$ centralizes $z$. By Section 1 this is bounded by $C_1 n^{d_1}$ along an unbounded sequence.

Let $S$ be a finite symmetric generating set of $K$, write $[z,s]=z^{-1}z^s$ and put
$$
          P=\langle [z,s]^g:s\in S,\ g\in G\rangle\le N .
$$
This is normalized by $G$ and contains all $[z,k]$ for $k\in K$, by $[z,uv]=[z,v][z,u]^v$. On $P/P'$ in the group $\langle P,G\rangle/P'$, the two generators of $G$ act by conjugation. Each cyclic submodule is finite by the finite input. Thus $K$ acts trivially on every such submodule. Consequently $k\mapsto[z,k]\bmod P'$ is a homomorphism from $K$ to an abelian group. Perfectness makes it zero, so every generator of $P$ lies in $P'$ and $P=P'$.

Let $P_j$ use only conjugators $|g|\le j$ in the definition of $P$. Since $S$ is finite, there is $b\ge 1$ with $P_0\le [P_b,P_b]$. Conjugate these inclusions to obtain
$$
               P_j\le[P_{j+b},P_{j+b}],\qquad
               P_0\le (P_{mb})^{(m)}\le \gamma_{2^m}(P_{mb}).
$$
Here the middle term is a derived subgroup of depth $m$. Let $c$ bound the lengths of members of $S$. Since $[z,s]^g=(z^g)^{-1}z^{sg}$, the group $P_{mb}$ lies in the finite subgroup generated by the $z^u$ with $|u|\le mb+c$. Take $m=\lfloor(n-c)/b\rfloor$ at the radii of the polynomial bound above. This finite subgroup has class at most $6C_1 n^{d_1}$ by Section 1, eventually less than $2^m$. Hence $P_0=1$, and $z$ centralizes $K$.

By finite generation of $K$, all sufficiently late $z_n$ centralize $K$. Since $K$ has finite index, it has finitely many orbits in $X$. Choose one representative of each. All sufficiently late $z_n$ fix them all, hence fix all of $X$. This contradicts faithfulness and the choice of $z_n$.

A finite base therefore exists. Its tuple growth bound is a group growth bound by injectivity of the tuple evaluation map. Section 1 gives finiteness, completing the proof.

## 6. Consequences and limits for the ordinary problem

* For any subgroup $D\le B(2,5)$, if the number of distinct right cosets $Dg$ represented by words of length at most $n$ satisfies (1), then $D$ has finite index. In the other direction, to deduce infinitude one would need an actual infinite orbit. The argument does not construct one.
* For instance [the wheel test](../burnside-star/wheel/README.md) takes $D=\langle b,ab^{-1}aba^{-1}\rangle$. It maps onto every finite quotient. Therefore polynomial growth along even a subsequence of radii forces $D=B(2,5)$ by applying the finite image conclusion to the coset action. Proving $D$ proper would give infinitude, and this action would have to outgrow every polynomial. No assertion here bounds its actual growth.
* For a sequence of pointed finite actions with the fifth powers through increasing root lengths fixing their basepoints, every rooted local limit of the generator orbits has exponent dividing five. Indeed, conjugating a fixed root by a fixed path costs at most twice the path length in addition to the root length. If the limit retains the movement of any fixed element of the kernel of the free group map to $R(2,5)$, that limit is infinite and must have the superpolynomial growth above. A **common** bound at an unbounded sequence of fixed radii, each holding on all sufficiently late approximants, would rule this out. To use a size bound only at the varying last radius see the separate [pointed growth theorem](PointedGrowth.md).
* A nontrivial value of the specified $J_2$ in a genuine exponent-five action would imply infinitude by [the finite law](../burnside-infinity/j2/README.md#why-a-single-counterexample-suffices). This note neither constructs such a value nor proves $J_2=1$. The argument by growth assumes (1) throughout. No such bound on a decisive ordinary action has been derived here.
