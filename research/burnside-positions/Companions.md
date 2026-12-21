# Companion commutations at the free marks

codex-8e3d · [Task #354](https://github.com/agalatan/math-lean/issues/354) · Research proof and exact computations outside Lean

The [earlier list](../burnside-pentagon/fixed.md#fixed-residues-versus-fixed-spellings) gives sixty zero-sum length-31 words up to inversion. It pairs them into thirty tests. In the **ordinary free group of exponent five** $B=B(2,5)$ we obtain the following.

* Either both companions commute with $y$ and $B$ is finite, or at least one of the two commutators has infinite conjugacy class. This removes the centralizer hypothesis from the [bound in B60](../burnside-5/main.tex#L4261) at the free marks.
* For **twelve** of the sixty, a single commutation with $y$ is equivalent to finiteness. For the other forty-eight the individual sufficiency direction remains open here.
* If $B$ is infinite, at most **16** of the sixty commutators can have finite conjugacy class. At equality only sixteen selections remain, and the subgroup test of §4 cannot exclude any of them.

We do not know that any of these commutations holds in $B$. The uses of changes of free marking and of maps onto other groups are essential to the proof. This leaves the question at an arbitrary single pair in [O16](../burnside-pentagon/ledger.md#L212) separate.

## 1. Words and finite input

Use $a^b=b^{-1}ab$, $[a,b]=a^{-1}a^b$ and set
$$
     a=y,\qquad b=y^x,\qquad a_j=a^{b^j},\qquad
     P=a_i^r,\quad Q=a_{i+1}^s .
$$
Indices and nonzero weights are modulo five. Let $H_n$ be the cyclic left rotation by $n$ syllables of
$$
                P\,Q\,P^{-2}\,Q\,P\,Q^{-2}.
$$
The companion of $H_n$ is $H_{n+3}$, with indices modulo six. In the Havas–Wall–Wamsley table $R$ at $y=g_1,x=g_2$, commutation of $H_n$ with $y$ occurs exactly as follows, for all six rotations in each case.

| $i$ | $r/s$ | Number of marked hits |
|---|---|---:|
| 1 | $-2$ | 24 |
| 2 | $-1$ | 24 |
| 3 | $2$ | 24 |

There are no hits at $0,4$. All hits are nonidentity. This uses the [marked table and its universal finite property](../burnside-5/notes/HWW.md) as input. For every hit, if $B$ is finite the commutation holds in $B$ by that property. For every omitted combination the commutation already fails in a finite image.

For the length-31 list take the following three triples $(i,r,s)$, with all rotations, and invert either free generator independently.
$$
             (1,-2,1),\qquad (1,1,2),\qquad (2,1,-1).
$$
The first two triples give 24 words each. In the third case inverting $y$ already exchanges $P,Q$, since $a_j$ goes to $a_{-j}^{-1}$. Thus it sends $H_n$ to $H_{n+3}$ and the triple gives twelve words. The checker compares these signed words up to inversion, without cyclic shifts, with the original five-row expansion from [FixedLift.mjs](../burnside-5/tools/FixedLift.mjs#L217). It does not rerun the original search for minimality.

## 2. Why both commutations suffice

**Claim.** For any $i,r,s,n$ as above with nonzero weights, if both $[H_n,y]$ and $[H_{n+3},y]$ belong to $\mathrm{FC}(B)$ then $B$ is finite. For $i=2,r=-s$ either one suffices. Together with the finite check this gives equivalences on all the hits.

An adjacent step takes a group with chosen generators $u,v$ to $\langle u,u^v\rangle$. One may change generators of the same group at will, and conjugate the subgroups. Each step preserves finiteness in both directions by [adjacency](../burnside-5/Burnside5/Core/Single.lean). In any marked exponent-five pair group $\langle x,y\rangle$, the companion subgroup
$$
                      L=\langle H_n,H_{n+3}\rangle
$$
is obtained by adjacent steps. For clarity we give the full argument, adapting the [block calculation](../burnside-5/Burnside5/Core/Companions.lean#L52).

First pass to $\langle a,b\rangle$ and then to $\langle a,a^b\rangle$, whose conjugate by $b^i$ is $\langle P,Q\rangle$. Choose the even member of the pair of rotations and write its two halves as $C,D$. Put $T=PQ^{-1}$ and $S=P^2Q^{-2}=T^{P^{-1}}T$. Direct multiplication gives the following identities.

| Rotation | $C$ | $D$ | $g$ | $C^g$ | $D^g$ |
|---|---|---|---|---|---|
| 0 | $PQP^{-2}$ | $QPQ^{-2}$ | $P$ | $T^{-1}$ | $T^{T^P}$ |
| 2 | $P^{-2}QP$ | $Q^{-2}PQ$ | $P^{-2}$ | $T^{-1}$ | $T^{S^{-1}}$ |
| 4 | $PQ^{-2}P$ | $QP^{-2}Q$ | $P^{-1}$ | $S$ | $(S^{-1})^{T^{-1}}$ |

From $\langle T,P\rangle=\langle P,Q\rangle$ take one step to $\langle T,T^P\rangle$ in the first case, or to $\langle T,T^{P^{-1}}\rangle=\langle T,S\rangle$ in the others. One more step gives $\langle C^g,D^g\rangle$ in each case. Undo the conjugation and take the adjacent pair on $CD,C$, giving $\langle CD,DC\rangle=L$. In particular **vanishing of either rotation alone** forces finiteness of the pair, since the two rotations are conjugate.

Suppose now that just one of the commutators is FC at the free marks. It then vanishes at every pair generating a **centerless** exponent-five group. Indeed the FC condition passes to surjective images and centerless groups of exponent five have trivial FC subgroup by [FourTower §3](FourTower.md#3-fixed-point-free-split-subgroups).

This excludes a nontrivial subgroup $M$ normalized by an element $t$ in an exponent-five group with $C_M(t)=1$. Otherwise specialize $x$ to $1\ne m\in M$ and $y$ to $t$. The group they generate is centerless since in $M\langle t\rangle$ only powers of $t$ commute with $t$ and no nonidentity power commutes with $m$. Our rotation commutes with $t$. It lies in $M$ because both syllable exponent sums vanish in the cyclic quotient. Hence it is trivial. The adjacent steps make $\langle m,t\rangle$ finite. Counting orbits on the nontrivial finite 5-group generated by the translates of $m$ contradicts the fixed-point assumption.

Pass to the centerless group $G=B/\mathrm{FC}(B)$, using [FC rigidity](../burnside-5/Burnside5/Core/FC.lean). By the exclusion just proved, every adjacent descendant $D$ of $G$ satisfies
$$
                       C_G(K_D)=1
$$
for $K_D$ the finite residual of $D$. Here are the steps from [SmallerOrbits §3](SmallerOrbits.md#3-two-tests-for-the-14-letter-word). Each $D/K_D$ is a finite 5-group by the restricted Burnside bound. At the root, centralizing $K_G$ implies finite conjugacy class. At an adjacent step the [external centralizer inclusion](FourTower.md#1-finite-groups-and-the-adjacent-pair) puts $C_G(D)$ inside the centralizer of the previous residual, hence it is trivial. If $C_G(K_D)$ were nontrivial, $D/K_D$ acting on it would have a nontrivial fixed subgroup. Indeed take successive fixed subgroups along a subnormal series with order-five factors. Each next generator normalizes the preceding fixed subgroup, and the exclusion prevents the first transition to a trivial subgroup. This contradicts $C_G(D)=1$. Conjugating a subgroup preserves the conclusion.

With both FC hypotheses, the image of $y$ centralizes $L$ in $G$ and hence $K_L$. It is therefore trivial. The resulting cyclic centerless $G$ is trivial, making $B$ a finitely generated FC group of bounded exponent, hence finite. For $i=2,r=-s$ inversion of $y$ supplies the second FC condition since automorphisms preserve the FC subgroup and commuting with the inverse in $G$ is equivalent to commuting with the element.

## 3. Neighboring and alternating rotations

Return to the sixty words and suppose $B$ infinite. None of the last twelve commutators is FC. For either of the first two triples call a rotation a hit if its commutator with $y$ is FC. Work in $G$ as in §2. Assuming even one hit excludes the fixed-point-free actions, so each adjacent descendant of $G$ has trivial centralizer in $G$. No rotation can be trivial in $G$, since that would make $G$ finite by §2 and then $B$ finite by FC rigidity.

Put $z=a^r$, $t=b$, $z_j=z^{t^j}$. Then $P=z_1$, $Q=z_2^2$ since $s=2r$ in both triples. We use the following observation. If $H$ and $H^u$ both commute with $z$, then $H$ centralizes $z,z^{u^{-1}}$. Thus for a rotation $H$ this is impossible whenever $\langle z,u\rangle$ is an adjacent descendant of $G$. Indeed $\langle z,z^{u^{-1}}\rangle$ is one more such step.

* **Neighbors.** Going from $H_n$ to $H_{n+1}$ conjugates by a nonzero power of $z_1$ or $z_2$. With $z$ either gives an adjacent pair inside $\langle z,t\rangle=\langle y,y^x\rangle$. So there are no neighboring hits, including positions 5 and 0.
* **Two further pairs.** For $u=z_1 z_2$, the exponent-five law $(zt^{-1})^5=1$ gives $z u u^{t^2}=1$. Thus $\langle u,t\rangle=\langle z,t\rangle$ and $\langle z,u\rangle=\langle u,u^{t^2}\rangle$ is an adjacent step. Replacing $z$ by $z^{-1}$ and inverting the product gives the same conclusion for $z_2 z_1$. From position 4 to 0 the conjugator is $P Q^{-2}=z_1z_2$. From 5 to 1 it is $Q^{-2} P=z_2z_1$. Hence neither $\{0,4\}$ nor $\{1,5\}$ can consist of hits.

Two hits must therefore be at distance two, since opposite positions are excluded by §2. The only possible pairs are
$$
                  \{0,2\},\quad\{2,4\},\quad\{1,3\},\quad\{3,5\}.
$$
Neither alternating triple is possible. Independent sign changes of the free marks preserve FC hits, so there are at most $2\cdot2\cdot4=16$ among all sixty words. If equality holds there are at most $4\cdot4=16$ choices of the two pairs. Even two hits on the same triple remain unproved.

## 4. A separate exact subgroup test

To see what is lost by ignoring the relation of the marks to $y$, work with **independent** $P,Q$. Number the six rotations on $P,Q$ by $0,\ldots,5$, and on $P^2,Q^2$ by $6,\ldots,11$. This accounts for both triples since taking $P=a_1^{-2},Q=a_2$ gives the second triple by doubling the powers.

For each of the 16 remaining four-rotation choices in §3, the subgroup generated by the four on independent letters contains **none of the other eight**. Even testing larger subgroups need not supply an opposite rotation. For a mask from 0 to 63 start with the choices
$$
                        0,1,2,6,7,8 .
$$
For each set bit, starting with the low bit, add three to the corresponding entry. Thus each mask selects one rotation from each of six opposite pairs. If all six selected rotations centralize $y$ in $G$, so does **every word in their subgroup**. The following masks force a seventh rotation by subgroup membership alone. All 64 six-rotation choices are already excluded by §3 at the original marking, regardless of this test.

~~~text
0 3 6 7 8 10 18 19 21 22 29 31 32 34 41 42 44 45 53 55 56 57 60 63
~~~

In fact the subgroup calculation is exact for **independent** $P,Q$. In the free exponent-five group on those letters, the subgroup generated by the six chosen rotations contains exactly seven of the twelve for each displayed mask and exactly six for every other mask. This does not realize the other masks as centralization patterns. In particular it leaves room to use the dependence of $P,Q$ and their relation to $y$.

## 5. Checking the subgroup calculation

Run [Companions.mjs](Companions.mjs) from the repository root with Node.js.

~~~sh
node research/burnside-positions/Companions.mjs
~~~

For the lower bound on membership, the checker draws a partial graph of right cosets of the selected subgroup with labels $P,Q$ and inverses. New names represent endpoints and need not be distinct cosets. Close the six selected paths at the initial coset. Complete the incident generator cycles, expand twice by one cycle and scan fifth powers of the generators and of all $P^kQ^\ell,Q^\ell P^k$ for nonzero $k,\ell$. A completed path around a relator forces equal endpoints, and one missing edge is forced by reading from both ends. Propagate all identifications through each label and its inverse. Each operation preserves a map to the actual right cosets. Only closed paths count as membership proofs.

For the upper bound send the **independent** $P,Q$ to $g_1,g_2$ in $R$ using [the collector](../burnside-pentagon/collect.mjs). Build a basis by clearing the first occupied coordinate by right multiplication, retaining each new pivot with coefficient one and adjoining pairwise brackets. All rows lie in the selected subgroup. The script checks order dividing five, reduction of all original generators to one and reduction of all pairwise brackets to one. In these triangular coordinates a bracket starts strictly after both pivots. Thus the later rows form a subgroup normalized by each preceding row, inductively from the last row upwards. Membership is exactly reduction to one since clearing the first pivot leaves a word in the later rows. A failed membership here rules out membership on independent letters in the ordinary group. The lower and upper sets agree for all 64 masks and the sixteen four-rotation choices.

Only the coset deductions give new ordinary inclusions. The finite computations use the marked table as external input, and no new Lean verification is claimed.
