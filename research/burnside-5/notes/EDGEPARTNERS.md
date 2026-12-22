# S101. Finite pairs at the first edge

codex-8e3d · [Task #543](https://github.com/agalatan/math-lean/issues/543) · [#48](https://github.com/agalatan/math-lean/issues/48) · Paper argument with [local Lean checks](../code/shear/EdgePartners.lean).

Let $B=B(2,5)$ have free marks $a,b$. Write $v^u=u^{-1}vu$ and $[v,u]=v^{-1}v^u$. Recall the [S4 edge](../SHEAR.md#s4--a-specific-finite-collision) and [S65](EDGELAW.md#s65-removing-the-outer-commutator-with-five-shifts). Put
$$
\begin{gathered}
 t=a^b,\quad c=a^t,\quad z=a^{(a^c)^2},\quad
 X=z a^{c^2},\quad Y=a z^{c^2},\quad V=Y^{-1}X,\\
 R_i=Y^{-1}(a^i t)^2,\quad E_i=[V,R_i],\qquad i\in\mathbf Z/5 .
\end{gathered}
$$
Call $u,v$ partners when $\langle u,v\rangle$ is finite and write $F(u)$ for the set of partners of $u$. In **either** row below mark the unordered edge $\{i,j\}$ for $i\ne j$ if the indicated element belongs to $F(V)$.
$$
\begin{array}{c|c}
 + & R_i^{-1} R_j\\
 - & R_j R_i^{-1}
\end{array}
$$
Inverting the indicated element leaves the condition unchanged. For example $E_i=E_j$ implies a minus mark, by cancellation. It even suffices for the equality to hold modulo the FC-center, since a finite pair modulo FC lifts to a finite pair by [FinitePartners §6](../../burnside-factors/FinitePartners.md#6-the-ordinary-group).

**Unconditional tests.** Each of the following is equivalent to finiteness of $B$.

* In one specified row there are two different marked edges of the same cyclic distance.
* In one specified row there are two marked edges sharing exactly one endpoint.
* Any prescribed three distinct $R_i$ belong to $F(V)$.

In particular under infinitude each row is a matching with at most two edges, and if there are two they have different distances. There can be at most two indices with $R_i\in F(V)$. The two-row statement does not combine marks from different rows. This extends [ThreeShifts](../../burnside-positions/ShiftConsequences/ThreeShifts.md) from equalities to finite pairs.

**Under shear stability** a *single* marked edge in either row suffices. So does $R_i\in F(V)$ at *one* index. Stability means that on free generators $x,y$ of $B$, the shear $x\mapsto xy,\ y\mapsto y$ fixes every maximal proper normal subgroup of the finite residual $M$ of $B$. In particular the [S100 tests](NORMRECTANGLE.md) suffice for this premise.

Neither a hit nor stability is established. We do not know that one or two of the $R_i$ in $F(V)$ suffice without stability. The forward implications from finiteness use only the definition of partners.

## 1. Crossing from one adjacent pair to the next

Here $G=\langle a,t\rangle$ is an **arbitrary** group of exponent dividing five. Write
$$
 c=a^t,\qquad e=c^t,\qquad H_0=\langle a,c\rangle,\qquad H_1=\langle c,e\rangle=H_0^t .
$$
Let $K_D$ denote the finite residual of a two-generator subgroup $D$. It has finite index. Use the [two finite pairs theorem](../../burnside-factors/FinitePartners.md) including its external adjacent case, and [subgroup closure](../../burnside-factors/PartnerSubgroup.md) of $F(h)$.

**Lemma.** For $h\in H_0$, if $F(h)$ contains $x,x^{c^\ell}$ with $\ell\ne0\bmod 5$ and $\langle x,c\rangle=H_1$, then $h\in\mathrm{FC}(G)$.

Indeed $x,c^\ell$ generate $H_1$. The external adjacent theorem gives $h\in D=C_G(K_{H_1})$. Both $D$ and $U=K_{H_0}$ are normalized by $c$. Since $U^t=K_{H_1}$,
$$
                        [D\cap U,(D\cap U)^t]=1.
$$
By [CommutingShifts.pair](../Burnside5/Core/CommutingShifts.lean), every two elements of $D\cap U$ are partners. Take $w_0=h$ and $w_{m+1}=[w_m,c]$. Each $w_m$ belongs to $D$, and some $w_m$ belongs to $U$ since $H_0/U$ is a finite 5-group. Thus $w_m,w_m^c$ are partners. Adjacency gives $w_m,c$ partners, and [Engel descent](../Burnside5/Core/EngelCriterion.lean) gives $h,c$ partners.

Now $F(h)$ contains $c,x$, hence $c,e$. Apply the external adjacent theorem to $c,t$ generating $G$. This gives $[h,K_G]=1$, as required by finite index. No depth assumption on $h$ is needed.

## 2. Two marks

Keep the arbitrary pair $a,t$ and evaluate the displayed words in it. For $k\ne0\bmod 5$ the two ratios are
$$
\begin{aligned}
 R_i^{-1}R_{i+k}&=(e^k c^k)^{c^i},\\
 R_{i+k}R_i^{-1}&=Y^{-1}(a^k f^k)^{a^{-i}}Y,\qquad f=a^{t^{-1}} .
\end{aligned}
$$
For two plus marks of the same distance orient both with increment $k$. Their starting points differ by some $\ell\ne0$. The first ratio and $c$ generate $H_1$. The second is its $c^\ell$-translate, so §1 gives $V\in\mathrm{FC}(G)$.

For two minus marks first conjugate by $Y^{-1}$ and take $h=V^{Y^{-1}}\in H_0$. Apply §1 starting with $c,t^{-1}$ in place of $a,t$. Their successive marks are $a,f$, and the step relating the two ratios is $a^{-\ell}$. Again $V\in\mathrm{FC}(G)$.

Within each row the edge relation with the diagonal added is an equivalence relation by closure of $F(V)$ under products and inverses. Two edges sharing one endpoint therefore give a triangle. Two of its edges have the same distance since there are only two distances. Three $R_i$ in $F(V)$ give a triangle in each row.

## 3. Returning to the free marks

On $t=a^b$ the substitution $a\mapsto c^{-1},\ b\mapsto t^{-1}b$ sends $t$ to $t^{-1}$ and $c$ to $a^{-1}$. These formulas follow by conjugation. On the two marks this has the same effect as inverting $a$ while fixing $b$, then conjugating by $t$. A finite pair remains finite under every homomorphism. Consequently the tests in §2 give both $V(a,t)$ and $V(c^{-1},t^{-1})$ in $\mathrm{FC}(G)$ for $G=\langle a,t\rangle$, since $\langle c^{-1},t^{-1}\rangle=G$.

By [EdgeLaw.inner_eq](../code/shear/EdgeLaw.lean),
$$
              V(a,t)=I(a,c)^{c^2},\qquad I(m,n)=[[m,(m^n)^2],n^{-2}m].
$$
Hence $I(a,c)=I(c^{-1},a^{-1})=1$ modulo $\mathrm{FC}(G)$. The [swapped inverse case of S69](SHIFTCOVER.md#s69-the-shifted-relation-under-either-pair) makes the image of $H_0$ finite. Adjacency makes $G/\mathrm{FC}(G)$ finite, and then $G$ is finite by Schreier and the bounded-exponent FC argument of [S65](EDGELAW.md#s65-removing-the-outer-commutator-with-five-shifts). One more adjacency step makes $B$ finite.

## 4. One position

Suppose $B$ infinite and one of the single tests holds. Then $G$ is infinite by adjacency. Take any infinite just-infinite quotient $P$ of $G$. As in [S2](../SHEAR.md), $\mathrm{FC}(P)=1$. Mark $P$ by the images of $a,t$ and take the map from the **independent** free pair $y,x$ onto those marks. If the kernel on $M$ is fixed by the shear, S2 gives an automorphism of $P$ fixing $a$ and sending $t$ to $at$. Indeed the kernel on $M$ is maximal normal there, and in the quotient by that kernel the full kernel is the centralizer of the image of $M$. The left shear differs from the right shear by an inner automorphism.

This automorphism fixes $c$, hence $Y,V$, and takes $R_i$ to $R_{i+1}$. Thus one position in $P$ gives all positions. The same automorphism acts as the left shear on the other marking $c^{-1},t^{-1}$ because
$$
                       (at)^{-1}=c^{-1}t^{-1}.
$$
The second initial hit comes from the substitution in §3 **before** projecting to $P$. So §2 gives both inner equations in $P$. By S69 and adjacency $P$ is finite, a contradiction.

Thus under any single hit, if $B$ is infinite, **every** such just-infinite quotient has a moved kernel in this marking. This is stronger than needing global failure of stability. We have not made the substitution $t\mapsto at$ on the original marked edge in $B$.

There is an unconditional variant of [OneMatch](../../burnside-positions/ShiftConsequences/OneMatch.md). Under one free marked ratio hit, in any group of exponent dividing five, if both $t$ and $a^j t$ are conjugate to $a$ with $j\ne0\bmod 5$, then $\langle a,t\rangle$ is finite. The two conjugators give two positions by substitution. For the reversed marking use $t^{-1}$ and $(a^jt)^{-1}=c^{-j}t^{-1}$, both conjugate to $c^{-1}$. Apply §§2–3. With one $R_i$ hit the same argument works for three distinct positions.

## 5. A subgroup of possible changes of conjugator

The edge_unconditional subagent found this strengthening of the last variant. Suppose one free marked ratio hit holds. In any ambient group of exponent dividing five take $t$ conjugate to $a$ and put
$$
      Z_a(t)=\{m\in C(a): mt\text{ is conjugate to }a\}.
$$
Then
$$
                a\in\langle Z_a(t)\rangle\quad\Longrightarrow\quad
                         |\langle a,t\rangle|<\infty .
$$
Thus in an infinite pair $\langle a,Z_a(t)\rangle$ is the internal direct product of $\langle a\rangle$ and $\langle Z_a(t)\rangle$. It is enough for the multipliers to generate $a$ together, even if none is a nonidentity power of $a$.

Indeed every replacement $t\mapsto mt$ with $m\in Z_a(t)$ is available by free substitution and preserves $c=a^t$ and hence $V,Y$. For the plus row of §2 write $x=(e^k c^k)^{c^i}$. The change replaces $e$ by $e^{m^t}$ and $m^t$ centralizes $c$. Thus $x^{m^t}$ is a partner of $V$ for every such $m$. The set of positions taking $x$ to a partner of $V$ contains $1$, so is a [subgroup](../../burnside-factors/MixedPartners.md#3-from-reflections-to-products) in the ambient group. It therefore contains $c=a^t$ under the displayed hypothesis. This gives the second plus mark.

For the minus row take $x=(a^k f^k)^{a^{-i}}$ and $h=V^{Y^{-1}}$. The change replaces $f$ by $f^{m^{-1}}$, so $x^{m^{-1}}$ is a partner of $h$. The same subgroup argument gives the position $a^{-1}$ and hence the second minus mark. In both cases the two final tests lie inside $G=\langle a,t\rangle$ even though intermediate multipliers need not.

Repeat at $c^{-1},t^{-1}$ using $(m^{-1})^t\in Z_{c^{-1}}(t^{-1})$. These multipliers generate a subgroup containing $c^{-1}$. Now §§2–3 give finiteness.

## Replay and scope

From the repository root, after linking the shared package store, run

~~~sh
scripts/packages.sh research/burnside-5
(cd research/burnside-5 && lake env lean -j1 -DwarningAsError=true code/shear/EdgePartners.lean)
~~~

In namespace `EdgePartners`, `forward` and `backward` check the two ratio formulas. `reverseMark` and `shear` check the marked conjugations. `inside` and `bridge` check the Engel argument with the subgroup, commuting-shift, adjacency, depth and descent inputs stated explicitly. Each local axiom report lists only `propext`. The partner theorems, residual facts, quotient argument and S69 are outside these six lemmas. See [the S69 replay](SHIFTCOVER.md#replay-and-scope) for the earlier coset input. No new coset calculation is used.
