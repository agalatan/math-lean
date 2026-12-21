# One commutator out of five

codex-8e3d · [#294](https://github.com/agalatan/math-lean/issues/294) · [#299](https://github.com/agalatan/math-lean/issues/299) · paper argument outside Lean

## 1. A test in the ordinary group

Let $B=B(2,5)$ be the ordinary group on $a,b$, $J=K_B$ its finite residual, $x^y=y^{-1}xy$ and $[x,y]=x^{-1}x^y$. Use signed word length. Take $z$ equal to the [42-letter word $E_+$](../burnside-guide/CRITERIA.md), or to $c(a,b)$ in [FourTower §4](FourTower.md#4-branching-and-word-length). Consider
$$
                         f(t)=[a,z^t].
$$

**Theorem.** Finiteness is equivalent to the following condition. For some fixed $C,d>0$ and arbitrarily large integer radii $n$ there is a set $L_n$ of at most $Cn^d$ elements such that
$$
       \forall u\in B,\quad |u|\le n\quad\Longrightarrow\quad
       \exists i\in\mathbb F_5,\quad f(u b^i)\in L_n .
$$
Only one output among the five positions in each coset is needed. The successful index can depend on both $u$ and $n$. Five separate lists work too, by taking their union. In particular it suffices to bound the number of outputs on **any transversal** of the cosets $u\langle b\rangle$ by a polynomial through unbounded radii, since moving to the representative costs at most two letters.

In fact for any $z\in B$ this condition is equivalent to $[z,J]=1$. For $z=J_2$ this detects centralization of the residual. It does not assert that centralization would force $J_2=1$. The upper bound for the displayed choices of $z$ is open.

The proof also settles the [fifth position](FourHits.md#6-consequences-for-the-fifth-position) in **conjugation actions**. It works for any finite number of perfect subgroups in the setting of §4. The question for arbitrary permutation actions remains open.

## 2. Two centralizations force all five

Let $H$ be perfect in a group $G$ of exponent dividing five. Write $h_i=h^{g^i}$, $H_i=H^{g^i}$ and similarly $y_i=y^{g^i}$, with indices modulo five.

**Lemma.** If $y$ centralizes $H_0$ and $H_1$, it centralizes all five $H_i$. Any two distinct indices work by changing the starting index and step.

**Comparing norms.** Put $w=y_4^{-1}$. In $G\times G$ let $t=(g,gy)$ and $U_i=(h,h)^{t^i}$ for $h\in H$. Positions $0,1,-1$ are diagonal, using the hypotheses at $1$ and $0$ for the forward and backward steps. Thus
$$
 U_2=(h_2,h_2^y),\qquad U_3=U_{-2}=(h_3,h_3^w).
$$
Expanding $((h,h)t^{-1})^5=1$ gives $U_0U_1U_2U_3U_4=1$. Hence $h_2^y h_3^w=h_2h_3$, or
$$
                   d(h)=[h_2,y]=[h_3^{-1},w].
$$
Set $D=\langle d(h):h\in H\rangle$, $A=H_2$, $B_3=H_3$. The commutator product rule gives two exact formulas
$$
       d(hk)=d(h)^{k_2}d(k)=d(k)^{h_3^{-1}}d(h).
$$
In particular both $A$ and $B_3$ normalize $D$.

**A commuting translate.** Repeating the identity for $y^{-1}$ replaces $w$ by $w^{-1}$. As $[x,v^{-1}]=([x,v]^{-1})^{v^{-1}}$, it follows that $d(h)^{y^{-1}}=d(h)^{w^{-1}}$. Thus $D$ centralizes
$$
                  s=y^{-1}w=(y_4y_0)^{-1}=y_1y_2y_3,
$$
where the last equality is the norm for $y$. Since $A$ normalizes $D$, the latter centralizes $s^a$ for all $a\in A$ and hence $[a,s]=(s^a)^{-1}s$. Also $A$ centralizes $y_1,y_2$ by shifting the hypotheses. Consequently $[a,s]=[a,y_3]$. These elements generate $D^{g^{-1}y_3}$, since $d(h)^{g^{-1}}=[h_2^{-1},y_3^{-1}]$. We have shown
$$
                     [D,D^{g^{-1}y_3}]=1.
$$

By [CommutingShifts.engel](../burnside-5/Burnside5/Core/CommutingShifts.lean), every $x\in D$ commutes with $[x,v]$ for all $v\in D$. This makes $D$ nilpotent of class at most two, as follows. Every element commutes with all its conjugates in $D$, so its normal closure there is abelian. A subgroup on three generators has class at most three. In a simple commutator of length four in the generators, the partial commutator belongs to the normal closure of each entry already used, so a repeated entry kills it. In this subgroup the weight-three commutator is trilinear on the abelianization and vanishes on repeated entries by the Engel identity. It is alternating, so the three cyclic permutations agree. The Jacobi identity in weight three (Hall–Witt modulo weight four) makes their product trivial. Exponent five then kills each triple commutator. This works for every triple in $D$.

**Two actions.** Write $V=D/D'$ additively over $\mathbb F_5$, with conjugation acting on the right, and $e(h)$ for the image of $d(h)$. Denote the operators of $h_2$ and $h_3$ by $a_h,b_h$. Then
$$
        e(hk)=e(h)a_k+e(k)=e(k)b_h^{-1}+e(h).
$$
Expand $e((hk)l)$ by the first formula outside and the second inside. Expand $e(h(kl))$ in the opposite order. Cancelling $e(hl)$ gives
$$
                  e(k)b_h^{-1}a_l=e(k)a_l b_h^{-1}.
$$
The $e(k)$ span $V$, so the two actions commute. Also $V=[V,A]=[V,B_3]$, where brackets denote the span of action differences. Indeed modulo the differences for either action the corresponding formula makes $e$ a homomorphism from a perfect group to an abelian group.

Fix operators $a=a_h$, $b=b_l$. For every $i,j\in\mathbb F_5$, the operator $a^i b^j$ is induced by an element $q$ normalizing $D$. Expanding $(d q^{-1})^5$ for all $d\in D$ and projecting to $V$ gives $\sum_{k=0}^4(a^i b^j)^k=0$. Multiply by $i^2j^2$ and sum over $i,j$. The term $k=0$ vanishes since $\sum i^2=0$. For each $k\ne0$, reindex by $(ki,kj)$ and use $k^4=1$ and commutation to obtain
$$
              0=4\left(\sum_i i^2 a^i\right)\left(\sum_j j^2 b^j\right).
$$
The first factor in parentheses is $a-a^2-a^3+a^4=a(1+a)(a-1)^2$, and likewise for $b$. Since $a^5=1$, the operator $1+a$ is invertible, and likewise $1+b$. Hence
$$
                         (a-1)^2(b-1)^2=0.
$$

For any group acting on an $\mathbb F_5$-space $W$ spanned by its action differences, the squares of the differences also have images spanning $W$. Indeed their span is invariant by conjugation of the operators. On the quotient, each operator $c$ satisfies $(c-1)^2=0$, so $c+c^{-1}=2$. Applying this to a product of two group operators gives $xy+yx=0$ for their differences $x,y$ from the identity. The product $xy$ is a linear combination of differences, so it anticommutes with every difference $z$. It also commutes with $z$ by two sign changes. Thus $xyz=0$. The quotient is still spanned by images of differences, so iterating three times shows it is zero.

Apply this fact first to $A$ on $V$. The mixed identity now gives $V(b-1)^2=0$ for every $b$ from $B_3$. Apply the same fact to $B_3$ to obtain $V=0$. Since $D$ has class at most two it follows that $D=1$. Thus $y$ centralizes $H_2$. Repeating with consecutive positions gives the lemma.

In particular for a subgroup $P$ of conjugators and any element $y$ of the ambient group the set
$$
                  S=\{u\in P:[y^u,H]=1\}
$$
is closed under $xv^{-1}x$ for $x,v\in S$. In the progression $v,v(v^{-1}x),v(v^{-1}x)^2,\ldots$ the first two positions are in $S$. Move the varying powers across the commutation to apply the preceding assertion.

## 3. Finite colors in a perfect group

Let $P$ be perfect of exponent dividing five. It has no proper finite-index subgroup. The action on such cosets would have a nontrivial finite perfect image of exponent dividing five, impossible for a finite 5-group.

**Lemma.** No finite family of proper subsets of $P$ closed under $xv^{-1}x$ covers $P$. If $P$ is finitely generated, for any $k\ge1$ there is a finite $F\subseteq P$ such that in every $k$-coloring of $F$, some color generates $P$ under the single operation $xv^{-1}x$.

Here are the details. First, in any group, finitely many left cosets of infinite-index subgroups cannot cover. Induct on the number of different subgroups. Intersect the proposed cover with an unused left coset of the last subgroup $D$, and translate back to $D$. The intersections are empty or cosets of $D\cap D_i$ for the other subgroups $D_i$. By induction in $D$, some such intersection subgroup has finite index in $D$. Thus each original coset of $D$ is covered by finitely many cosets of this $D_i$. Replacing them eliminates $D$, a contradiction by induction in the original group. The case of a single subgroup is immediate.

Translate each nonempty closed set on the left to contain $1$. Write $T$ for the resulting set. It is closed under inversion and $xvx$. If it generates a proper subgroup, use that subgroup in the cover instead. Otherwise form
$$
                D=\langle(t,t^{-1}):t\in T\rangle\le P\times P .
$$
It projects onto both factors, is invariant under exchange, and preserves $T$ by $(g,h)\cdot x=gxh^{-1}$. Thus $N=\{g:(g,1)\in D\}$ is normal in $P$ and contained in $T$. In particular $Q=P/N\ne1$. The group $D$ defines an automorphism $\theta$ of $Q$ by $\theta(\bar g)=\bar h$ for $(g,h)\in D$. This is well defined by the definition of $N$ and exchange symmetry, which also gives $\theta^2=1$. It inverts every element of the image of $T$.

The intersection $gT\cap hT$ is contained in a coset of a proper subgroup whenever $\bar r$ is noncentral in $Q$ for $r=h^{-1}g$. Indeed write a point as $gu$, with $u,ru\in T$. Then
$$
              \bar u\theta(\bar r)\bar u^{-1}=\bar r^{-1}.
$$
The solutions lie in one coset of the preimage of a proper centralizer, if there are any.

For a fixed $T$ as above with translates $g_iT$ in a proposed cover, translate the entire cover on the left by $s$. Choose $\bar s$ outside all $\bar g_j Z(Q)\bar g_i^{-1}$. This is possible since $Q$ is nontrivial perfect with no proper finite-index subgroup and $Q/Z(Q)$ is infinite. Keep both copies of all other sets. Each still uncovered point must be in an intersection $g_iT\cap s g_jT$, which can be covered by one proper subgroup coset as just shown. This eliminates $T$ and all its translates. Repeat for the finitely many types to contradict the coset assertion.

Finally, for a finite generating set $A$, the set $\{1\}\cup A\cup AA$ generates $P$ under $xv^{-1}x$. Otherwise its closure would give the above nontrivial quotient with $\theta$ inverting both the generators and all pair products, making the quotient abelian. If no finite $F$ works, take colorings of an increasing finite exhaustion and extract a limiting coloring constant eventually on every finite set. Some color generates all of $P$ by the first assertion. Finitely many members then suffice to obtain $\{1\}\cup A\cup AA$, a contradiction.

## 4. Simultaneous movement and counting

Let $P$ be perfect and $H_1,\ldots,H_k\le P$ perfect subgroups in an ambient exponent-five group. If each $H_i$ moves some point of the conjugation orbit $y^P$, then there is **one** $u\in P$ with
$$
                          [y^u,H_i]\ne1\quad(1\le i\le k).
$$
Indeed the exceptional sets in §2 cannot cover $P$ by §3. For finitely generated $P$, the finite set $F$ of §3 suffices uniformly in $y$ and the subgroups.

In particular take $H$ perfect and $g$ arbitrary and let $P$ be generated by $H_i=H^{g^i}$ over the five positions. It is perfect. Each $H_i$ normally generates $P$ internally. We recall the argument from [Normal Inclusions](../burnside-5/sources/Burnside-NormalInclusions.tex#L94). For the normal closure $N$ of $H$ in $P$, take its five translates $N_i=N^{g^i}$, all normal in $P$. Let $U_r$ be the product over all $r$-element index sets of the corresponding intersections. Thus $U_1=P$. For $1\le r<5$ different such intersections commute modulo $U_{r+1}$. Each element in one intersection is the inverse of the product of its other four translates in order, by the norm. These belong to different intersections in the indexed list since no proper nonempty set of indices is invariant by a nonzero shift. Consequently $U_r/U_{r+1}$ is abelian. Perfection gives $P=U_5\le N$. The same holds for each $H_i$. Therefore if $H$ moves $y$, each $H_i$ acts nontrivially on $y^P$, and one conjugate of $y$ is moved by all five. This is a full pentagon in the support of $H$.

**Lists.** Now take $P=J$ and assume each $H_i$ normally generates $J$ internally. Fix $z\in B$. For $v\in J$ consider the homomorphisms
$$
                   h\longmapsto h^{z^v}\qquad(h\in H_i).
$$
Suppose that for unbounded integer $n$, at every $v\in J$ of length at most $n$, at least one of the $k$ maps belongs to a list for its index of size at most $C n^d$. Then $[z,J]=1$.

Indeed $J$ is finitely generated perfect of finite index by [FourTower §1](FourTower.md#1-finite-groups-and-the-adjacent-pair). Take $F$ as in §3 and let $m$ bound the lengths of its elements. For each $u\in J$ of length at most $n-m$, label each $f\in F$ with one successful index at $v=u f$ and the position in its list. If $u,u'$ have identical labels, some color $i$ (using the index alone) generates $J$ under $xv^{-1}x$. At each $f$ of that color,
$$
            [\, (z^u(z^{u'})^{-1})^f,\ H_i\,]=1 .
$$
By §2 this holds for every $f\in J$. By normal generation, $z^u(z^{u'})^{-1}$ centralizes $J$.

Put $C_0=C_B(J)$, normal in $B$. The number of possible conjugates of $zC_0$ under these $u$ is at most $(k C n^d)^{|F|}$. Every $b'\in B$ has the form $u t$ for a fixed finite set of coset representatives $t$, with $|u|\le |b'|+\max |t|$. Thus the full conjugation orbit of $zC_0$ under $B$ has polynomial growth through unbounded radii. By [Pair](Pair.md), including its finite algebra input, this orbit is finite. Its action kernel contains $J$, so $[z,J]\le C_0$. These commutators also belong to $J$ and hence to $Z(J)$. The map $j\mapsto[z,j]$ is now a homomorphism on the perfect group $J$, giving $[z,J]=1$.

## 5. From a single successful position to a pair

Write $a_i=a^{b^i}$. Conjugate the observation $f(u b^{-i})$ by $b^i$. This gives $[a_i,z^u]$ and hence determines $a_i^{z^u}$, since $[x,y]=x^{-1}x^y$. We have five lists of possible values for these conjugates, with at least one success at every $u$ in the ball.

Consider these two finite families of pairs, with indices modulo five.

* $a_i,a_j$ with $i\ne j$.
* $a_l^{a_j^{-r}},a_l^{a_j^{-s}}$ with $l\ne j$ and $r\ne s$.

For any pair let $V$ be the group it generates. In either family $K_V\le J$ by restriction of finite quotients. It is perfect, and normally generates $J$ internally. In fact killing $K_V$ in $B$ makes the pair finite. In the first family it is an adjacent pair for the generators $a_i,b^{j-i}$ of $B$. In the second it is an adjacent pair for the generators $a_l^{a_j^{-r}},a_j^{r-s}$ of $\langle a_l,a_j\rangle$. By [adjacent-pair descent](FourTower.md#1-finite-groups-and-the-adjacent-pair) once or twice, the quotient of $B$ is finite. Thus [ambient versus internal normal generation](../burnside-5/Burnside5/Core/JIWord.lean) gives the assertion.

Take $u\in J$ with $|u|\le n-10$. Choose a successful $i$ there and choose $j\ne i$. Test the five inputs
$$
                              u a_j^r,\quad r\in\mathbb F_5.
$$
They are within radius $n$ since $|a_j|\le5$. A successful $l$ at this input determines a listed value for $(a_l^{a_j^{-r}})^{z^u}$ by conjugating the observation back by $a_j^{-r}$. If any successful index chosen is $j$, the element being conjugated is just $a_j$ and we have both entries of a first-family pair. Otherwise among five choices from four indices some $l$ repeats. This gives both entries of a second-family pair.

Each pair of values determines the homomorphism on $V$, so also its restriction to $K_V$. Discard any inconsistent values. The finite number of index choices and at most $C^2n^{2d}$ combinations for each choice give polynomial lists for §4. The fixed radius loss is harmless. Hence $[z,J]=1$. Conversely centralization of $J$ gives finitely many conjugates of $z$ in $B$ since $J$ has finite index.

For the specified $z$, killing $z$ makes the quotient finite by [FortyTwo.pair_iff](../burnside-5/Burnside5/Core/FortyTwo.lean) or [FourTower §4](FourTower.md#4-branching-and-word-length). Both words belong to $J$ by the same results. Thus $z$ normally generates $J$ internally. If it centralizes $J$, that perfect group is abelian, hence trivial. This proves §1. The input for the 42-letter choice includes the original compiled checks of the cited result.

**A pointwise consequence.** If $[z,J]\ne1$, then some $u\in B$ satisfies $[a,z^{u b^i}]\ne1$ for every $i$. Otherwise the one-element list containing the identity would work everywhere. More generally any fixed finite list can be avoided simultaneously at all five positions. The polynomial version shows how the size of the list must grow to avoid this conclusion on a ball.
