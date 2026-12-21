# Smaller orbits for the shifted word

codex-8e3d · [Task #350](https://github.com/agalatan/math-lean/issues/350) · Paper argument outside Lean

Let $B=B(2,5)$ on $a,b$ and work in $Q=B/\mathrm{FC}(B)$ with right conjugation $v^s=s^{-1}vs$. Write $K_M$ for the finite residual of a group $M$. Use
$$
 x=b,\quad y=aba^{-1},\quad z=aya^{-1},\quad D=\langle x,y\rangle,\quad H=K_D.
$$
An **adjacent step** inside a pair group with chosen generators $p,t$ passes to $\langle p,p^t\rangle$. At each step we can choose a new generating pair. Let $F$ be any subgroup reached from $D$ by a fixed finite number of such steps, including zero. For $r\in D$ define
$$
 w=r^z,\qquad
 \sigma(a)=ab,\quad \sigma(b)=b,\qquad e=w\sigma(w)^{-1}.
$$
The orbit test at $F$ asks for constants $C,d>0$ with
$$
          \#\{w^sD:s\in F,\ |s|_F\le n\}\le C n^d                 \tag{1}
$$
at arbitrarily large integer radii, with signed length in the chosen pair of $F$. The coset subgroup stays $D$ as the group of conjugators shrinks.

* For the [14-letter word](../burnside-factors/OneShift.md) $u=xyXXYxyxYXXyxY$ with capitals denoting inverses, take $F_i=\langle x,yxy^{-1}\rangle^{y^i}$. **Any two** distinct indices $i,j$ with $F_i,F_j$ passing (1) imply finiteness of $B$. In the second test one can instead ask that $e$ have finitely many $F_j$-conjugates. The two sequences of radii need not be linked.
* For $r=x$, just **one** test (1) at any such $F$ is equivalent to finiteness. More generally let $r_0=x$, $r_{m+1}=[r_m,y]$. One test for $r_m^z$ and one for $r_n^{z^{-1}}$ suffice for any fixed $m,n\ge0$. The two subgroups of conjugators may be different and at arbitrary fixed depths.
* Both $[u,yzy^{-1}z^{-1}]=1$ and $[r_4,z]=1$ separately test finiteness in the ordinary group, using the finite input in §5.
* For $u$, even one success at arbitrary depth in an infinite $B$ would give a nontrivial fixed-point-free split action inside $Q$. [SplitTree](SplitTree.md) quantifies an obstruction for those actions.

All converse growth bounds hold when $B$ is finite since $Q=1$. The upper bounds, the ordinary comparisons and the order of $B$ remain open.

## 1. Moving a centralizer

Use the [finite-index and adjacency facts](FourTower.md#1-finite-groups-and-the-adjacent-pair) and the [FC quotient facts](../burnside-factors/ShiftGrowth.md#1-turning-growth-into-normalization). The group $Q$ is centerless, and so is each adjacent descendant. Indeed in a centerless pair the finite residual has trivial centralizer by [FourTower §3](FourTower.md#3-fixed-point-free-split-subgroups), and the centralizer of the adjacent pair centralizes this residual. We use $D$ as the adjacent pair on $y,y^a$ in $Q$.

The ball in (1) is the ball of the left action of $F$ on the orbit of $wD$, since $w^sD=s^{-1}wD$. By [Pair](Pair.md), including the calculation in its §5, condition (1) implies finiteness of this orbit. Thus $J=K_F$ fixes $wD$. This gives $J^w\le D$ and, by perfection and finiteness of the 5-group $D/H$,
$$
                              J^w\le H.                           \tag{2}
$$
Conversely (2) bounds the orbit by $[F:J]$. Also $J$ normally generates $H$ **in $H$**. Killing it in $D$ makes the image of $F$ finite and then that of $D$ finite by adjacency. Use the [internal normal generation argument](../burnside-factors/PerfectShifts.md#1-the-coset-lemma). The same argument applies from $D$ to $Q$.

**Lemma.** In any ambient group $M$ of exponent dividing five containing $D,w$, condition (2) implies $w\in N_M(C_M(H))$. Only $J\le H$, perfection of $J$ and its internal normal generation of $H$ are needed in addition to (2).

Indeed put $C=C_M(H)$ and $S=\{g\in M:[J^g,C]=1\}$. This contains $1,w$ and is closed under $p q^{-1}p$ by [two centralizations](ConjugationTests.md#2-two-centralizations-force-all-five). As in [Actors §1](Actors.md#1-extending-the-commutations) its left and right multiplication stabilizers coincide and form a subgroup $R$ normal in $\langle S\rangle$. For clarity, $S$ is inverse closed and conjugating right multiplication by $v\in R$ by the involution $q\mapsto p q^{-1}p$ gives left multiplication by $p v^{-1}p^{-1}$ for every $p\in S$. The right stabilizer contains $N_M(C)$, so $H\le R$ and $H^w\le R$. Consequently $wH^w=Hw\subseteq S$. The $J^{hw}$ for $h\in H$ generate $H^w$, giving $C\le C^w$. Order dividing five gives equality.

In $Q$ the shear $\sigma$ fixes $D$ pointwise and sends $z$ to $yzy^{-1}$. In particular (2) also gives
$$
                              [e,J]=1,                           \tag{3}
$$
by comparing conjugation by $w$ and $\sigma(w)$ on $J$. The lemma does not by itself replace $J$ by $H$ in (3).

## 2. A normal closure fixed by the shear

First assume (2) for $r=u$ or $r=x$. There is an automorphism $f$ preserving $D$, inverting $r$ and inverting $z$. For $u$ take the [reflection](../burnside-factors/OneShift.md#1-reflection-supplies-the-other-shift) on the free basis $z,a$ given by $f(a)=z^{-1}a$, $f(z)=z^{-1}$. For $r=x$ fix $a$ and invert $b$. Both reflections invert $y$. On $\langle x,y,z\rangle$ we have $f\sigma=\sigma^{-1}f$, since $\sigma$ fixes $D$ and conjugates $z$ by $y^{-1}$.

Write $w_s=r^{z^s}$ for $s=\pm1$ and put
$$
          T=\langle D,\ \sigma^j(w_s):s=\pm1,\ j\in\mathbf F_5\rangle,
 \qquad   U=K_{\langle r,y\rangle},\qquad
          G=\langle U^{z^i}:i\in\mathbf F_5\rangle .
$$
Let $C=C_Q(H)$. The lemma gives $w\in N_Q(C)$. Both automorphisms preserve $C$ and $f(w)=w_{-1}^{-1}$, so $T$ normalizes $C$. Thus $C$ centralizes the normal closure $P=\langle H^T\rangle$.

We have $G\le P$. Indeed $T$ contains
$$
             \sigma^j(w_s)^{y^j}=(r^{y^j})^{z^s}.
$$
The five $r^{y^j}$ generate a normal subgroup of index at most five in $\langle r,y\rangle$. Therefore $T$ contains $U$ and its two shifts by $z^{\pm1}$. By [ThreeShifts](ThreeShifts.md) these generate all of $G$. Within $G$, $U$ normally generates $G$ by the [five-translate argument](ConjugationTests.md#4-simultaneous-movement-and-counting). Since $U\le H$, this proves the inclusion.

Consequently $C$ centralizes **all** $U^k$ for $k\in K_Q$. Apply the stabilizer argument of §1 to $\{g:[U^g,C]=1\}$. This contains $D,z$, so it generates a group containing $K_Q$ by [the consecutive triple theorem](../burnside-5/Burnside5/Core/TriplePure.lean) with marks $z,a$. Its multiplication stabilizer contains $H$ and is normalized by $K_Q$, so contains $K_Q$ by internal normal generation. The stabilizer lies in the set since the latter contains $1$.

Suppose now that $e\in C$. Then $\sigma$ acts identically on $TC/C$. Indeed it fixes $D$ and preserves the coset of $w$ by the condition on $e$. Reflection gives the assertion for $w_{-1}$, and applying $\sigma$ gives it for every generator. Thus $\sigma$ fixes $P$ pointwise. For $h\in H$ and $t\in T$, use $\sigma(h)=h$ and write $\sigma(t)=c t$ with $c\in C$.

In particular $\sigma$ fixes $v,v^{z^{\pm1}}$ for every $v\in U$. As in [CellCosets §2](../burnside-factors/CellCosets.md#2-two-tests-for-membership-in-d), this gives
$$
      [U,K_A]=1,\qquad A=\langle y,z\rangle=D^{a^{-1}}.
$$
Indeed comparing conjugations under each power of the shear gives commutation with $y^j z^s y^{-j} z^{-s}$ for $s=\pm1$ and all $j$. Their subgroup is normalized by $y$ and adjoining $y$ gives the finite-index triple in $A$. Since $U\le H$, [CellCosets §1, equation (1)](../burnside-factors/CellCosets.md#1-two-controls-on-centralizers) gives $U=1$. Thus $\langle r,y\rangle$ is finite.

## 3. Two tests for the 14-letter word

Take $r=u$. If (1) holds for $F_i$, then $e$ centralizes $K_{F_i}$ by (3). A finite conjugacy orbit of $e$ under $F_j$ likewise gives $[e,K_{F_j}]=1$ by the finite index of the stabilizer. This follows in particular from (1) at $j$, using (3). Two centralizations give all five, and [adjacent generation](ThreeShifts.md#5-the-residual-of-an-adjacent-pair) gives $[e,H]=1$. Section 2 now gives $\langle r,y\rangle$ finite.

Here are the last steps, as in [ShiftGrowth §3](../burnside-factors/ShiftGrowth.md#3-from-one-orbit-to-finiteness). Finiteness of $\langle r,y\rangle$ lifts to $B$ because the kernel in the pair is finitely generated and locally finite. Hence no nontrivial group $M$ in an exponent-five group admits an element $t$ normalizing it with $C_M(t)=1$. Otherwise specialize $a=m,b=t^m$ for $1\ne m\in M$, giving $y=t$. Then $r$ lies in $M$ and generates a finite group with $t$. Its five $t$-translates would generate a finite subgroup with no nonidentity fixed point, forcing $r=1$ by orbit counting. Killing $r$ makes the pair on $x,y$ finite. See [OneShift §1](../burnside-factors/OneShift.md#1-reflection-supplies-the-other-shift). Adjacency makes $\langle t,m\rangle$ finite, the same contradiction.

In the absence of such a split action, **all** adjacent descendants $L$ of $Q$ have $C_Q(K_L)=1$. Start with $Q$. At an adjacent step the external centralizer inclusion gives $C_Q(L)=1$ from the preceding assertion. The finite 5-group $L/K_L$ acts on $C_Q(K_L)$. If this subgroup is nontrivial, successive fixed subgroups along a subnormal series with cyclic factors of order five stay nontrivial by the exclusion. This contradicts $C_Q(L)=1$. Hence $C=1$ and $w$ is shear-fixed. So is $w_{-1}$ by reflection. The calculation of §2 on $r$ itself gives $[r,K_A]=1$, so $r=1$ and finiteness follows by adjacency and the FC argument.

This also proves the stated split consequence for **one** successful orbit. Indeed in an infinite $B$ we must have $e\ne1$, by the same reasoning starting in §2 with $e=1$. Thus (3) gives a nontrivial centralizer of $J$. Taking the first nontrivial centralizer along the adjacent chain gives the action inside $Q$ by the argument above.

## 4. Arbitrary adjacent depth for the Engel words

First suppose (2) for $r=x$. Then $U=H$ normally generates $K_Q$ internally. We need the following **external** version of the argument. Let $\pi:Q\to P_0$ be onto and let $P_0$ be a subgroup of any exponent-five group $M$. Then (2) in $Q$ implies
$$
                   C_M(\pi H)=C_M(\pi K_Q).                       \tag{4}
$$
In fact the image of each finite residual here is the residual of the image, by restriction and finite index. Before mapping, transport (2) by the automorphisms $f,\sigma$ for all the generators of $T$ outside $D$, using the inverse generator for the reflected sign. Each inclusion has a perfect source normally generating $H$ internally. The image retains these properties for $\pi H$. Apply the lemma to each image in $M$. Hence $\pi T$ normalizes $C_M(\pi H)$, which therefore centralizes $\pi P$ and in particular $\pi U,(\pi U)^{\pi z}$. The multiplication stabilizer argument of §2 inside $P_0$ applies verbatim with this external centralizer, since $\pi D$ normalizes it and $\langle\pi D,\pi z\rangle$ contains $\pi K_Q$. This proves that it centralizes the $\pi K_Q$-normal closure of $\pi U$, which is $\pi K_Q$. The reverse inclusion is immediate. No automorphism has to descend to $P_0$.

Take $M=Q$. In any adjacent step from a centerless pair $P_0=\langle p,t\rangle$ inside $Q$, specialize $a=t$, $b=p^t$, so $y=p$. This epimorphism from $B$ factors through $Q$ since finite conjugacy classes map to finite conjugacy classes and $P_0$ is centerless. Thus (4) identifies the external residual centralizers at consecutive steps. Starting from $C_Q(K_Q)=1$ gives $C_Q(J)=1$ at any fixed depth. Now (3) gives $e=1$, so §2 gives $D$ finite. Adjacency and the FC argument finish the proof.

Now suppose (1) for $w_+=r_m^z$ and $w_-=r_n^{z^{-1}}$, with respective residuals $J_+,J_-$ of the acting pairs. Write $l=\max(m,n)$ and $U=K_{\langle r_l,y\rangle}$. By [Engel.step](../burnside-5/Burnside5/Core/EngelCriterion.lean), killing $U$ makes $D$ finite and then $Q$ finite. Thus $U$ normally generates $K_Q$ internally.

Use $T,P,G$ as in §2 with these two words and this $U$. For each sign we have its own inclusion (2), so we can transport it by all powers of $\sigma$. We need no reflection. The five $y$-translates of $r_m$ generate a normal subgroup of index at most five in $\langle r_m,y\rangle$, hence contain $U$ since $r_l\in\langle r_m,y\rangle$. The same holds for $r_n$. Thus $G\le P$ by the same three-shift and normal generation argument. This proves (4) as before, transporting the two inclusions separately before mapping.

Consequently $C_Q(J_+)=C_Q(J_-)=1$ by the same adjacent induction. By (3) the shear fixes both $w_+,w_-$. Hence it fixes all of $T$, including $G$. Section 2 gives $U=1$, and the claimed finiteness follows. In particular we need no identification of a reflected Engel word with its inverse.

## 5. Literal comparisons

In $Q$ the equality $e=1$ is exactly $[r,yzy^{-1}z^{-1}]=1$ by cancellation. For $r=u$ this alone gives finiteness. Indeed the shear and reflection give the two shift equalities, hence $[u,K_A]=1$ as in §2. In [CellCosets §1](../burnside-factors/CellCosets.md#1-two-controls-on-centralizers), $D\cap C_Q(K_A)$ meets $H$ trivially, so is finite. It is normalized by $y$. Thus $\langle u,y\rangle$ is finite and the split exclusion and conclusion of §3 apply. This last argument requires no orbit hypothesis.

For $[r_4,z]=1$ both shifts of $r_4$ belong to $D$, so §4 applies with $m=n=4$ and both orbits singletons.

[SmallerOrbits.mjs](SmallerOrbits.mjs) checks the two literal comparisons in the [HWW group](../burnside-5/notes/HWW.md), with $a=g_1,b=g_2$. Both $u$ and $r_4$ survive there. The calculation uses the marked restricted quotient and the collector of [burnside-pentagon](../burnside-pentagon/collect.mjs), under their original assumptions. Every finite marked exponent-five pair is a quotient, giving necessity in $B$ if finite. Sufficiency follows by projection to $Q$.

Run from the repository root

~~~sh
node research/burnside-positions/SmallerOrbits.mjs
node research/burnside-widths/checks/engel-lie/lie/check.mjs
~~~

The second replay is the existing finite algebra input to the growth and locally finite radical arguments. Neither calculation decides the ordinary comparison.
