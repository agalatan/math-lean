# Pairwise separation with one residual input

codex-8e3d · [Task #335](https://github.com/agalatan/math-lean/issues/335) · Paper argument outside Lean

Use the [five products](SameInput.md) at the **fixed free marks** of the ordinary $B=B(2,5)$ with finite residual $K$. Write $x^y=y^{-1}xy$. Put
$$
          c=aba^{-1}b^{-1},\qquad P_{ij}=(b^{-i}ab^j)c(b^{-i}ab^j)^{-1},
          \qquad J=J_2=\prod_{i=0}^4 P_{i,3i}.
$$
For $v\in K$, let $M_i(v)$ conjugate the $i$th factor by $v$ and keep the other four unchanged.

**Theorem.** If $B$ is infinite, then for every finite $E\subset B$ there is a **single** $v\in K$ for which the five $M_i(v)$ are pairwise distinct and all outside $E$. There is no assumption on the number of simple quotients of $K$. Thus
$$
             B\text{ is finite}\quad\Longleftrightarrow\quad
             \forall v\in K\quad\exists i<j,\qquad M_i(v)=M_j(v).
$$
The forward direction uses $K=1$. We have no proof of the required repetitions. This argument leaves $J_2=1$ undecided. See [ValueInput](ValueInput.md) for a separate result restricting the input to a single word value under a stronger hypothesis.

The new step is a simultaneous version of the [translated cover argument](Translated.md). We give details in §§1–3. Section 4 applies it to three grids.

## 1. Two coordinates in locally finite cosets

Work in a [simple residual quotient](SimpleCliques.md#1-coordinates) $P$ of an infinite exponent-five pair, with finitely generated infinite simple residual $T$ of finite index and $C_P(T)=1$.

**Lemma.** Take any finite family of pairs $x_i,y_i\in P$ with $A_i=\langle x_i,y_i\rangle$ infinite. There is no cover
$$
       \forall f\in T\quad\exists i,\qquad
             x_i^f\in a_i L_i,\qquad y_i^f\in b_i L'_i
$$
by prescribed left cosets of locally finite subgroups of $P$. The two subgroups may be different. Right cosets work too by conjugating the subgroups.

Suppose there is a cover. Neither entry of any pair is trivial. Its centralizer in $T$ has infinite index by simplicity and $C_P(T)=1$. If all the $L_i$ were finite the first coordinates would cover $T$ by finitely many cosets of infinite-index subgroups, contrary to [Neumann's lemma](../burnside-positions/ConjugationTests.md#3-finite-colors-in-a-perfect-group). Hence some $L_i$ is infinite and $T$ contains elementary abelian subgroups of arbitrarily large finite rank by [Recurrence §1](Recurrence.md#1-passing-to-a-simple-subgroup).

Take the maximal set $S\subseteq T$ containing $1$ of [Translated §2](Translated.md#2-a-maximal-set-of-conjugators). Each finite $F\subseteq S$ is good. This means that for some $c_F$ and for elementary abelian $V\le T$ of arbitrarily large finite rank, $\langle V^f:f\in F\rangle$ is finite of class at most $c_F$. By [the reduced product obstruction](Translated.md#1-subgroups-with-finite-orbits-on-cosets), $S\ne T$. Put
$$
                        H=\{h\in T:S h=S\}\le T .
$$
Since $1\in S$, we have $H\subseteq S$ and $H$ is proper.

**Transfer to a common subgroup.** There is another cover with the same pairs and with all subgroups replaced by $H$, allowing new coset representatives. For a finite set $B_0\subset T$, call a ratio $(x_i^f)^{-1}x_i^g$ offending if $f,g\in B_0$ and the ratio is outside $H$. Do the same for $y_i$. All these ratios belong to $T$ by normality. By maximality there is one finite $F\subseteq S$ containing $1$ for which $F\cup Fr$ is not good for any offending ratio $r$. Indeed $Sr$ cannot be contained in $S$ since $r^5=1$ and $r\notin H$. Take the union of the finite witnesses and preimages as in Translated.

For such an $F$, take $V$ sufficiently large and color $w\in W=\langle V^f:f\in F\rangle$ by a tuple of successful indices at the inputs $f w$ for every $f\in B_0$. By [simultaneous selection](Recurrence.md#2-simultaneous-selection-inside-a-finite-nilpotent-group) there are $V'\le V$ of any prescribed rank and $b\in W$ with $U b$ monochromatic for $U=\langle (V')^f:f\in F\rangle$. Keep one tuple occurring for arbitrarily large ranks. If $f,g\in B_0$ have the same index $i$ in that tuple, then for every $u\in U$
$$
             \big((x_i^f)^{-1}x_i^g\big)^{u b}
                     =(x_i^{f u b})^{-1}x_i^{g u b}\in L_i .
$$
Likewise for $y_i$ with $L'_i$. For either ratio $r$ the subgroup $\langle r^U\rangle$ is finite by local finiteness. By [the uniform class bound](Recurrence.md#3-appending-one-conjugate), $\langle U,r\rangle$ is finite with class bounded in terms of $c_F$ alone. It contains $U,U^r$, so $F\cup Fr$ is good. Thus neither ratio is offending.

A diagonal limit along an exhaustion yields a coloring of $T$ with both cosets $x_i^fH,y_i^fH$ constant within color $i$. Use the resulting representatives $a_i,b_i$ from now on, dropping empty colors.

## 2. Passing through the commensurator

Write $Q=\operatorname{Comm}_P(H)$, the subgroup of elements whose conjugate of $H$ intersects $H$ in finite index on both sides. Fix $t\in T$. For any $q\in Q\cap T$ use the new cover at $t q h$, letting $h$ vary over $H$. For $z=x_i^{t q}$ the first test is
$$
                    z^h\in a_iH\quad\Longleftrightarrow\quad
                    h a_i H=z H .
$$
Solutions in $H$ form a coset of the stabilizer of $a_iH$, if nonempty. The joint test with the second coordinate is a coset of the intersection of two stabilizers, if nonempty. Neumann's lemma gives one index where the joint test succeeds and both stabilizers have finite index in $H$. It follows that $a_i,b_i\in Q$. Indeed finite index on one side suffices by applying the same inclusion up to finite index around the five successive conjugates, as in [Translated §1](Translated.md#1-subgroups-with-finite-orbits-on-cosets). Hence
$$
              x_i^{t q}\in H a_i H,\qquad y_i^{t q}\in H b_i H .
$$
Each double coset is a finite union of left $H$-cosets. In particular $x_i^t,y_i^t\in Q$. Retain the indices $I$ for which $x_i^t,y_i^t,a_i,b_i\in Q$. This gives a simultaneous finite list of cosets on $Q\cap T$.

Pass to $\bar Q=Q/\operatorname{core}_Q H$ and put $M=\bar H$. Then $M$ is commensurated and locally finite. Indeed its faithful action on the cosets of $M$ has only finite orbits, so apply the [fixed-rank product bound](../burnside-positions/Pair.md#1-growth-of-tuples). Inside $\bar Q$ write
$$
             V=\langle \overline{A_i^t}:i\in I\rangle,\qquad
             N=\langle \overline{K_{A_i}^t}:i\in I\rangle
$$
where $K_A$ denotes the finite residual of $A$. Each $K_{A_i}$ is finitely generated perfect of finite index by [FourTower §1](../burnside-positions/FourTower.md#1-finite-groups-and-the-adjacent-pair) and lies in $T$. In particular $N$ is finitely generated perfect.

**Claim.** $[M:C_M(N)]$ is finite. Otherwise exhaust $V$ by finite sets $F_n$ containing $1$ and choose
$$
           z_n\in\bigcap_{f\in F_n} M^{f^{-1}}\ \setminus C_M(N),
$$
possible since the intersection has finite index in $M$. In $\bar Q^{\mathbb N}/\bar Q^{(\mathbb N)}$ let $z$ denote this sequence modulo finite support. Its conjugates by the constant copy of $V$ generate a locally finite subgroup. Indeed every fixed finite list eventually lies coordinatewise in $M$ and the fixed-rank bound applies as in [Recurrence §4](Recurrence.md#4-a-contradiction-in-a-reduced-product). The [two-generator action theorem](../burnside-positions/Support.md#3-every-transitive-action-of-the-finite-residual) makes the finite residual of each $\overline{A_i^t}$ centralize this subgroup. That residual contains $\overline{K_{A_i}^t}$ by pulling back finite quotients. Thus $z$ centralizes $N$, contradicting the choice of $z_n$ since $N$ is finitely generated.

Now let $q$ range over $\langle K_{A_i}^t:i\in I\rangle\le Q\cap T$, so $\bar q$ ranges over $N$. For any successful $i$, every fixed word in $\overline{x_i^{tq}},\overline{y_i^{tq}}$ lies in finitely many prescribed left $M$-cosets. This follows by multiplication and inversion of double cosets since $M$ is commensurated. Use words for a finite generating list of $\overline{K_{A_i}^t}$. The conjugated generators belong to $N$. The intersection of any left $M$-coset with $N$ has finite image in $N/Z(N)$, since $[M\cap N:M\cap Z(N)]$ is finite by the claim.

Thus as $\bar q$ varies, some index has all its conjugated generators prescribed modulo $Z(N)$ up to a finite list. Each list entry for a whole tuple gives a coset of its stabilizer in $N$ if nonempty. Neumann's lemma and the absence of proper finite-index subgroups in a perfect group of exponent five give one index whose generators are all central modulo $Z(N)$. This puts the perfect subgroup $\overline{K_{A_i}^t}$ in the second center of $N$, hence makes it trivial. Lifting back, we have proved
$$
               \forall t\in T\quad \exists i,\qquad K_{A_i}^t\le H .
$$

## 3. Excluding the cover

For each $i$ there is an infinite two-generator subgroup $B_i\le K_{A_i}$ by [the adjacent pair construction](Recurrence.md#4-a-contradiction-in-a-reduced-product). Starting with an infinite pair $s,t$, replace $t$ repeatedly by $[t,s]=(s^t)^{-1}s$. Each step preserves infinitude by adjacency and eventually puts the new second generator in $K_{A_i}$ by nilpotence of $A_i/K_{A_i}$. Switch the roles and repeat. Thus $K_{B_i}$ is nontrivial and perfect.

Exhaust $H\subseteq S$ by finite sets containing $1$. For each such set take one nonidentity $v_n\in T$ from a witnessing elementary abelian group for its goodness. In $T^{\mathbb N}/T^{(\mathbb N)}$ the conjugates of $v=(v_n)$ by the diagonal copy of $H$ generate a locally finite subgroup by the same fixed-rank argument as in §2. For every $t\in T$, some $B_i^t$ lies in $H$. The two-generator action theorem gives $[v,K_{B_i}^t]=1$.

It follows on taking $u=t^{-1}$ that the finitely many sets
$$
                     \{u\in T:[v^u,K_{B_i}]=1\}
$$
cover $T$. Each is closed under $x y^{-1}x$ by [two centralizations](../burnside-positions/ConjugationTests.md#2-two-centralizations-force-all-five). By [the perfect coloring lemma](../burnside-positions/ConjugationTests.md#3-finite-colors-in-a-perfect-group), one is all of $T$. Thus $v$ centralizes the normal closure in $T$ of a nontrivial $K_{B_i}$, which is $T$ by simplicity. Since $T$ is finitely generated, eventually $v_n\in Z(T)=1$. This contradiction proves the lemma of §1.

## 4. Three grids with a common input

Suppose $B$ infinite. If $K$ has two distinct maximal proper normal subgroups the conclusion follows from [SameInput §3](SameInput.md#3-choosing-the-coordinates). Otherwise there is exactly one, by finite generation. Form its coordinate $P$ as in §1. The shears $a\mapsto ab^r,\ b\mapsto b$ fix $c$ and preserve the kernel by uniqueness, so induce automorphisms of $P$. They send the original cells to $P_{i,3i+r}$. Each comparison in each such grid is usable by [the cyclic interval count](SameInput.md#3-choosing-the-coordinates). Indeed a degeneracy for a fixed distance would persist at all five cyclic starts by applying the shear with $r=3$ and conjugating back by $b$.

Suppose the conclusion fails for a finite forbidden list $E$. At each $v\in K$, in **each** of the grids $r=0,1,2$ there is a collision or a hit on its corresponding sheared list, by applying the original assertion at the inverse shear of $v$. Projecting to $P$ gives these disjunctions for every $v\in T$. We will turn the simultaneous disjunctions into the impossible cover of §1.

Fix a nonempty finite $F\subseteq T$. Try inputs $v=f w$ for $f\in F$ with a common $w\in T$, and write $s=w^{-1}$. In one grid, at positions $i<j$ write $X,Y$ for the cells, $R$ for the intervening product, $D=RY$ and $Z=XR$. A collision means $X^v D= Z Y^v$. Conjugate by $s$ to get
$$
                       X^f D^s=Z^s Y^f.                         \tag{1}
$$
The following exclusions all hold for a single $w$ by [simultaneous avoidance](SameInput.md#1-simultaneous-avoidance-for-perfect-subgroups).

* Avoid every list hit. After removing the other factors a hit prescribes $(X^f)^w$ for a nonidentity cell $X$.
* If just one of $D,Z$ is trivial, (1) prescribes a conjugate by $s$ of the other. Avoid these prescriptions too. Both trivial is ruled out by usability.
* Otherwise, if (1) holds for each $f$ in some $A\subseteq F$, then
  $$
           \big(X^f(X^g)^{-1}\big)^{Z^s}=Y^f(Y^g)^{-1}
                  \qquad(f,g\in A).                             \tag{2}
  $$
  Whenever the left ratios generate an infinite subgroup, (2) prescribes conjugation on that subgroup if consistent, hence on its nontrivial perfect finite residual in $T$. Avoid this prescription with pivot $Z$ and negative sign. There are finitely many subsets $A$, comparisons and grids.

Consequently any successful comparison on a set of rows $f\in F$ has **finite** ratio groups on both endpoints, since (2) conjugates one to the other. Color $F$ by a tuple of three successful comparisons, one per grid. A diagonal limit of these colorings along a finite exhaustion of $T$ keeps both endpoint ratio groups locally finite within each color. Indeed any fixed finite list of ratios occurs together in a finite coloring. Thus each endpoint $X$ of a color has all $X^f$ for that color in a single right coset of a locally finite subgroup.

Each color specifies six endpoints in five cell positions. Two occur at the same position in distinct grids. Those two cells generate an infinite group by [PolynomialHits §2](PolynomialHits.md#2-two-selected-cells-generate-an-infinite-subgroup), since their relative conjugator is a nonidentity power of $b$. Choose such a pair in each color. The resulting cover contradicts §1, proving the theorem.

The proof is on paper. Its recurrence, class and ten-norm inputs are those of [Recurrence](Recurrence.md#inputs-and-replay). It uses no new finite computation. Iteration with all earlier outputs forbidden gives arbitrarily many disjoint sets of five outputs. This does not separate the unmodified product from $1$.
