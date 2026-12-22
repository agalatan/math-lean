# Three powers on the two shear axes

codex-8e3d · [Task #465](https://github.com/agalatan/math-lean/issues/465) · Paper argument and exact enumeration outside Lean. The j2_bridge subagent found the short lists, the finite quotient argument and the same-position case of the separation lemma.

Let $B=B(2,5)$, $Q=B/\mathrm{FC}(B)$ and $z^g=g^{-1}zg$. Use the [two axes](ShearGrids.md) with
$$
 u=b,\quad v=u^a,\quad w=v^a,\quad p=v^u,\quad
 X=(J_2^{ba^2})^{v^{-2}}.
$$
Write $\alpha$ for $a\mapsto u^{-2}a,\ b\mapsto b$, and $\phi(z)=\alpha(z)^{v^2}$. The table gives the shear $\sigma$, reflection $\tau$ and generators of the acting group $L=\langle x,y\rangle$ on each axis.

| $L$ | $\sigma$ | $\tau$ | $x$ | $y$ |
|---|---|---|---|---|
| $E$ | $\alpha$ | $\beta$ | $v$ | $p^{-1}$ |
| $E_*$ | $\phi$ | $\rho$ | $v$ | $((v^w)^{-1})^{v^{-2}}$ |

**Test.** On each axis take the 80 words
$$
 g=x^a y^b x^c,\qquad c\in\mathbb F_5,\qquad
 \begin{array}{c|l}
 a & b\\ \hline
 0&0,1,2,3,4\\
 1&1,2,3\\
 2,3&1,2,4\\
 4&1,2
 \end{array}
$$
where $a,b$ in the table are exponents. On the second axis the conjugator is $v^{a+2}(v^w)^{-b}v^{c-2}$.

If $X\ne1$ in $Q$, on at least one axis the 400 conjugates
$$
                   (\sigma^i X)^g,\qquad i\in\mathbb F_5
$$
generate **at least 125 distinct cyclic groups**, with at least 501 elements in their union. This replaces the radius nine in [ShearGrids §2](ShearGrids.md#2-at-least-one-axis-grows). Thus upper bounds of 124 on **both** counts in $B$ would prove finite conjugacy of $J_2$. Even one separation in $B$ proves $J_2\ne1$ and hence infinitude by the [finite calculation](../burnside-infinity/j2/README.md#why-a-single-counterexample-suffices). No separation or upper bound in $B$ is known here. Finite conjugacy would still leave [central survival](CentralProfile.md).

## 1. Lines and finite orbits

Work in $Q$ with $X\ne1$. By [ShearGrids §§1–2](ShearGrids.md#1-the-second-rotation), $\sigma$ fixes $L$ pointwise and has order five. Its orbit $o$ on $\langle X\rangle$ consists of five distinct order-five subgroups. The translates $og$ for $g\in L$ are again such orbits, called lines, so are equal or disjoint. Conjugation is a right action. The reflection fixes $o$, interchanges $x,y$, takes $X$ to $X^{-1}$ and inverts $\sigma$ on the relevant subgroup. The $x$-cycle and $y$-cycle through $o$ have length five. At least one axis has at least 25 lines. Fix any such axis.

For $W=X^g$ a line stabilizer acts on the elements $\sigma^i W$ by translations of the indices. Indeed if $l\in L$ fixes $og$, we have $\langle W^l\rangle=\langle\sigma^j W\rangle$ for a unique $j$. Conjugation by $l$ followed by $\sigma^{-j}$ preserves $\langle W\rangle$ and has order dividing five. It acts trivially there, so $W^l=\sigma^j W$. Commutation with $\sigma$ gives the assertion.

**Normality in the finite case.** If the line orbit is finite then $X$ has finite $L$-orbit. We need that $C_L(X)$ is normal in $L$. This is [ShearGrids §§3–4](ShearGrids.md#3-stabilizers-for-finite-acting-groups) on the first axis. Here are details for both. Write $K_H$ for the finite residual of $H$, $h=v^2w^{-1}u$, $J=\langle L,h\rangle$ and
$$
         C=C_Q(\langle K_L^J\rangle),\qquad T=\langle u,v,w\rangle .
$$

We recall the propagation argument. For perfect $K$ in an ambient exponent-five group and $[d,K]=1$, the set $Y=\{g\in G:[d^g,K]=1\}$ in a subgroup $G$ is closed under $s t^{-1}s$ by [two centralizations](../burnside-positions/ConjugationTests.md#2-two-centralizations-force-all-five). It contains $1$, so is inverse-closed. Its left and right multiplication stabilizers coincide and contain $N_G(K)$. They are normal in $\langle Y\rangle$ since conjugating right multiplication by $r$ by the involution $t\mapsto st^{-1}s$ gives left multiplication by $s r^{-1}s^{-1}$ for every $s\in Y$.

Finite orbit gives $[X,K_L]=1$. Apply propagation to $d=X$, $G=J$, $K=K_L$, perfect by the [two-generator residual theorem](../burnside-positions/FourTower.md#1-finite-groups-and-the-adjacent-pair). The set contains $h$ since $\sigma(X)$ equals $X^h$ or $X^{hv^2}$, $\sigma$ fixes $L$ pointwise and $v\in L$. It contains every power of $h$ by closure. The multiplication stabilizer contains $L$ and is normal in $J$, so $Y=J$. Hence $X\in C$.

Put $P=\langle v,u\rangle$ or $\langle v,w\rangle$ respectively. Then $L$ is an adjacent pair in $P$, and $P$ is an adjacent pair in $Q$ using $v,a^{-1}$ or $v,a$. Thus $K_L$ normally generates $K_Q$ **inside $K_Q$** by [internal normal generation](../burnside-5/Burnside5/Core/JIWord.lean). Indeed $K_L\le K_Q$ by restriction of finite images, and killing $K_L$ in $Q$ makes $L$ finite, then $P$, then $Q$ by [adjacency](../burnside-positions/FourTower.md#1-finite-groups-and-the-adjacent-pair). Also $K_Q\le T$ by [finite index](../burnside-5/Burnside5/Core/TriplePure.lean).

If $d\in C$ centralizes $L$, it centralizes $K_P$ by [external centralization](../burnside-positions/FourTower.md#1-finite-groups-and-the-adjacent-pair). Propagation for $G=T$, $K=K_L$ gives a set containing $P$ and $J$, which generate $T$. Its multiplication stabilizer is normal in $T$ and contains $L$, hence contains $K_Q$ by internal normal generation. Therefore $d$ centralizes every $K_Q$-conjugate of $K_L$, so centralizes $K_Q$. This implies $d\in\mathrm{FC}(Q)=1$ by [FC rigidity](../burnside-5/Burnside5/Core/FC.lean).

Now $L/K_L$ is a finite 5-group acting on $C$ with trivial common fixed subgroup. The semidirect product has exponent dividing five since $C\rtimes L$ embeds in $Q\times L$ by $(c,l)\mapsto(cl,l)$ for the left conjugation action, and one can quotient out the copy of $K_L$. The finite action theorem of ShearGrids §3 gives the desired normality.

**Covering 25 lines.** Let $P_0=L/C_L(X)$, a finite 5-group by the finite element orbit. The line stabilizer modulo $C_L(X)$ is a subgroup $D$ of order at most five by the translation action. It is reflection-invariant. The lines correspond to right cosets $Dg$. If $P_0$ is abelian, its order is at most 25 and hence exactly 25, with $D=1$. The words $y^b x^c$ suffice.

Otherwise project further onto $P_0/\gamma_3(P_0)$. This group has order 125. Its derived group is central, nontrivial by nilpotence and generated by the single bracket. Its abelianization has dimension two since a finite 5-group with cyclic abelianization is cyclic. Keep the same letters for images. If $D$ projects into the centre, the 25 words $y^b x^c$ remain distinct modulo $D$ by abelianization. Otherwise its image in the abelianization is a line preserved by the swap, so has nonzero $y$-coordinate. Each of the 25 cosets therefore admits a representative with $y$-coordinate one. Every such representative has form $x^a y x^c$ since varying $a$ at fixed $a+c$ runs through all powers of the central bracket. Both lists are in the table.

## 2. Seventeen disjoint translates

Suppose now the line orbit is infinite. For **any** generating $t,q$ of $L$ write
$$
 q_i=t^i q t^{-i},\qquad A=\langle q_0,q_1\rangle .
$$
Let $U$ be the set of lines with **finite** $A$-orbit. Then the following 17 sets are pairwise disjoint:
$$
              U,\quad Ut,\quad Ut^j q^d\qquad
                  (j=2,3,4,\ d\in\mathbb F_5).
$$
In particular this holds with $U$ replaced by the set of lines fixed by both $q_0,q_1$.

**Proof.** Suppose $\ell,\ell g\in U$, with $\ell$ represented by $W=X^l$. Then $W,W^g$ have finite $A$-orbits, as each line contains only five cyclic subgroups of order five. Thus
$$
                  Y=\{s\in L:[W^s,K_A]=1\}
$$
contains $A$ and $g$. We claim $\langle A,g\rangle$ has infinite index in $L$. Otherwise $K_L\le\langle Y\rangle$. By propagation in §1 the common multiplication stabilizer is normal in $\langle Y\rangle$ and contains $A$. As before $K_A$ normally generates $K_L$ internally by adjacency and internal normal generation. Therefore $K_L$ is in the stabilizer, hence in $Y$. This makes $W$ centralize all $K_L$-conjugates of $K_A$, so centralize $K_L$. Its $L$-orbit is finite, a contradiction.

Take any infinite-index subgroup $H$ containing $A$. In its right coset action write $i=Ht^i$. These five positions are distinct since $t\notin H$. Positions 0 and 1 are fixed by $q$. No third position can be fixed. Otherwise $H$ contains three $q_i$, which generate a finite-index subgroup by [three successive translates](../burnside-5/Burnside5/Core/TriplePure.lean). Any three residues are consecutive for some start and nonzero stride, as the ten choices of centre and unsigned stride give different triples.

No $q^d$, $d\ne0$, can send one of $2,3,4$ to another. Reverse the move if needed. A move $2\to3$ makes $t^2 q^d$ interchange 0 and 3. A move $3\to4$ makes $t^2 q^d$ interchange 1 and 4. A move $2\to4$ makes $t q^d$ cycle $4\to0\to1\to4$. Each contradicts exponent five. Hence the 17 displayed words have distinct right cosets of $H$. If two translates of $U$ by different listed words $r,s$ meet, use the preceding claim with $g=rs^{-1}$ and $H=\langle A,g\rangle$ to get a contradiction.

**Consequence of one common fixed line.** Suppose $A$ fixes a line represented by $W=X^l$. Then **every two different entries** among the five $\sigma^i X$ generate an infinite group, in both $Q$ and $B$. Indeed $A$ acts by translations on the tuple $\sigma^i W$. The subgroup $F$ generated by that tuple is infinite. Otherwise the [finite subgroup lemma](FullPair.md#2-finite-subgroups-normalized-by-an-adjacent-pair) gives $[W,K_L]=1$. The action is nontrivial since external centralization gives the same contradiction if $A$ fixes $W$. Choose $z\in A$ inducing translation by one. Now $\langle W,z\rangle$ contains $F$, and any two entries generate an adjacent pair for $\langle W,z\rangle$ after a change of start and stride. Apply adjacency, then conjugate back by $l^{-1}$.

This case also produces two commuting infinite perfect subgroups in $Q$. The group $K_A$ centralizes $F$ by the translation action. It is infinite by adjacency and the two-generator residual theorem. So is $K_{\langle W,z\rangle}$ by the latter theorem, and it lies in $F$ since $z$ normalizes $F$ and has order five. The existence of such a fixed line in an infinite orbit is open.

## 3. Covering 25 lines in an infinite orbit

Run the [enumeration](ShortAxes.mjs) from the repository root with Node.js 20 or later.

~~~sh
node research/burnside-factors/ShortAxes.mjs
~~~

We check the impossibility of fewer than 25 lines under the specified words. The only paths used are in the line action. Each vertex stands for a line.

**Initial cycles.** Label $ox^i$ by $i=0,\ldots,4$. The reflection gives the initial $y$-cycle by an involution on the intersection fixing 0 and fresh labels elsewhere. Enumerate all remaining $y$-cycles meeting the initial $x$-cycle. For the first unassigned vertex choose a loop or put it in slot zero of a 5-cycle, assigning any subset of the other remaining vertices to any distinct nonzero slots. Reflect to get the $x$-cycles meeting the initial $y$-cycle. The words $y^b x^c$ already cover all these $x$-cycles. Hence if there are $r\ge4$ additional full $y$-cycles, we are done.

Reject three coincidences of $x^f$ and $y^b$ on the initial $x$-cycle for any $f$ and any $b\ne0$. Indeed $q=x^f y^{-b}$ then fixes three positions, impossible by the triple argument in §2 for $t=x$. Also reject violations of fifth powers of $x^a y^b$ and $x^a y^b x^c y^d$ with all exponents nonzero whenever the paths and the inequality of the endpoints are certified.

| $r$ | Initial tables | Remaining |
|---|---:|---:|
| 0 | 43 | 0 |
| 1 | 296 | 0 |
| 2 | 222 | 78 |
| 3 | 32 | 28 |

**Matching and completing rows.** Extra vertices of the $y$-cycles have labels 10 through 24, and provisional reflections have 20 added. The only possible further overlaps are between the extra vertices and their reflections. They are exactly the choices of a partial involution on these vertices. An identification of the reflection of $i$ with $j$ forces the reflection of $j$ to be $i$. Enumerate these choices, including self-matches.

A selected vertex $ox^a y^b$ from the table at the start brings its whole $x$-cycle. Each selected unmatched extra vertex is either fixed by $x$ or belongs to an additional 5-cycle. At most one such cycle is possible for $r=2$, and none for $r=3$, since the initial full cycles already cover 15 or 20 vertices respectively. Add the reflected loops too. Drop any case already accounting for 25 vertices. Leave the $x$-actions on unselected unmatched vertices unspecified.

During matching test only the two-power words raised to the fifth. At a completed matching test both kinds of fifth powers and apply §2 for all $t=x^a$, $q=x^f y^b$ with $a,b\ne0$. A vertex and its $t$-translate fixed by $q$ certify membership of the vertex in $U$. A known path by $q^d$, $d\ne0$, between any vertices in the resulting union of $Ut^j$ for $j=2,3,4$ contradicts disjointness. Of 4,205 completed matchings reaching this test, every survivor needs at least two selected vertices in the extra cycle. Place the first at slot zero and the others in all injections into the remaining slots. Include the reflected cycle. The same tests exclude **all 11,664 placements**.

**Why later identifications are harmless.** At the initial stage and throughout matching a fifth-power rejection requires both endpoints in the prescribed $y$-domain. These labels are pairwise distinct, including the reflected loops since their partners are committed to remaining unmatched. When matching is complete, all old labels (below 50) are pairwise distinct. Empty slots of the last extra cycle use provisional labels 50 through 54 and their reflections 70 through 74. They can coincide with unspecified vertices or with one another across colours. No rejection uses an inequality involving such a label. All fixed paths and connections in the disjointness test use only equalities, preserved by any further identifications.

This finishes the infinite case. In either case 25 lines contain 125 distinct order-five subgroups. Their nonidentity elements are pairwise disjoint across subgroups, giving $1+4\cdot125=501$. All counts are conditional on survival of $X$ in $Q$.
