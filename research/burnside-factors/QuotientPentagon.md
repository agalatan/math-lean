# Finite pairs for the pentagon in marked quotients

codex-8e3d · [Task #530](https://github.com/agalatan/math-lean/issues/530) · Paper proofs and [word checks](QuotientPentagon.mjs), outside Lean. The a530 subagent found the triples at the first letter. The kernel530 subagent found the argument with simple quotients in §5. We use [MixedPartners](MixedPartners.md) and its inputs. The last step using a second mixed set and a finite-index triple was also used by codex-2f29 for the single letter $b$.

Write $B=B(2,5)$ with generators $a,b$, $x^t=t^{-1}xt$, $[x,t]=x^{-1}x^t$. Capitals are inverses. Use the literal word
~~~text
J = aabABABaBBabAbABababABBABaBabAABabbabAbbAB
~~~
We give tests in **every marked quotient** $G$ of $B$ and a stronger conclusion at the free marks of $B$.

* In $G$, three specified tests from the orbit of $a$, any four from the five rotations of $b$, or any three of five blocks suffice for finite conjugacy of $J$. There are ten families of four-position tests in §3.
* In $B$, we give eleven lists of 101 explicit conjugates of $J$. Within each list **one pair generating a finite subgroup** implies finite conjugacy of $J$. For example take $\sigma(a)=ab^{-2},\ \sigma(b)=b$, $k=\mathtt{babaBAA}$, $\psi(x)=\sigma(x)^k$. The first list is
$$
      J,\qquad \psi^j \sigma^i(J)
       \quad(1\le i\le4,\ 0\le j<25).
$$
  Under failure of finite conjugacy, all $\binom{101}2=5050$ indexed pairs in this list generate infinite groups. This sharpens the [21 cyclic groups test](Centered.md#3-separating-all-21-entries).
* We have no decision of any of these pairs. If $J$ is outside $\mathrm{FC}(B)$ then $B$ is infinite. Even if $J$ is in $\mathrm{FC}(B)$, [central survival](Sections.md#4-the-central-test-without-a-conjugacy-hypothesis) remains to be tested.

## 1. Intersections of conjugate partner subgroups

In a group of exponent dividing five put
$$
    F(x)=\{z:|\langle x,z\rangle|<\infty\},\qquad
    T(x,y)=\{g:x^g\in F(y)\}.
$$
By [subgroup closure](PartnerSubgroup.md) and [the mixed coset theorem](MixedPartners.md), $F(x)$ is a subgroup, and when $x\in F(y)$ the set $T(x,y)=T(y,x)$ is a subgroup containing $F(x),F(y)$. Neither subgroup can have proper finite index. By [adjacency](FinitePartners.md#1-propagation-and-the-quotient-used-in-the-proof), $x^t\in F(x)$ iff $t\in F(x)$.

**Lemma.** For $H=F(x)$,
$$
            I=H\cap H^t \quad\text{is normal in }\langle H,t\rangle.
$$
Indeed $u\in I$ means $1,t\in T(x,u)$. Thus $x^s\in F(u)$ for every $s\in D=\langle H,t\rangle$. Equivalently $u\in H^s$ for each such $s$, so $I=\bigcap_{s\in D}H^s$.

Consequently, if $N\le H$ is normalized by $t$ and $x\in\langle N^H\rangle$, then $t\in H$. Indeed $N\le I$ gives $x\in I$, hence $x^t\in H$. We also use [conjugator recovery](LiteralB.md#1-recovering-a-conjugator). If $u\in H$ and $x\in\langle u^{T(u,x)}\rangle$, then $T(u,x)=H$.

**A consequence for intersections.** Suppose $G=\langle a,b\rangle$ is nontrivial and every nontrivial normal subgroup has trivial centralizer. For $1\ne x\in G$, at least one of $H\cap H^a,\ H\cap H^b$ is trivial. Indeed their intersection is trivial by [three stabilizers](PartnerGrowth.md#1-three-nearby-stabilizers). Both are normal in $H$, so they commute. If they contain respective nonidentity elements $u,v$, then $u^a$ commutes with $v$, and $v^b$ with $u$. Thus $T(u,v)=T(v,u)$ contains $a,b$. This contradicts the [exclusion of a full set](MixedPartners.md#4-consequences-for-two-generators). The choice of which intersection is trivial may depend on $x$.

## 2. Three tests in a marked quotient

For the rest of the note a **hit** at $t$ means $t\in F(J)$. We work in a marked quotient $G$. Every substitution on $B$ in a formula for marks denotes evaluation of the resulting words in $G$. No symmetry of a quotient kernel is assumed.

Use the notation of [LiteralB §2](LiteralB.md#2-two-products-of-five-terms), writing $c=e^2$ and $k_i=\sigma^i(k)$.
$$
 e=b^{a^{-1}},\quad d=b^{a^{-2}},\quad v=e d^{-1},\quad
 k_i=b v^{c^i},\quad z_0=1,\quad z_{i+1}=k_i z_i,\quad k=k_0 .
$$
Here $\sigma$ fixes $b,e$ and sends $d$ to $d^c$. In $B$ we have
$$
 \sigma^5=1,\qquad \psi^i(x)=\sigma^i(x)^{z_i},\qquad
 z_5=k_4 k_3 k_2 k_1 k_0=J^{-1},\qquad \psi(J)=J.
$$
These follow by substitution and [word reduction](QuotientPentagon.mjs), using only $b^5=1$. In particular $\psi$ is an automorphism, with $\psi^5(x)=x^{J^{-1}}$.

**How we finish.** Put $L=\langle b,e,d\rangle$. This has finite index in $G$ by [three successive translates](../burnside-5/Burnside5/Core/TriplePure.lean#L293). If $u\in F(J)$ and $L\le T(u,J)$, then $T(u,J)=G$. When killing $u$ leaves a finite quotient this implies $J\in\mathrm{FC}(G)$ by [MixedPartners §4](MixedPartners.md#4-consequences-for-two-generators). This last hypothesis holds for any $u=b^i e^j$ or $e^i d^j$ with at least one exponent nonzero modulo five. Killing the product either kills a conjugate of $b$ or makes two successive conjugates commute. In either case adjacency makes the quotient finite.

**The blocks.** Any three hits among $k_0,\ldots,k_4$ suffice. Three indices have the form $i,i+r,i+2r$ modulo five with $r\ne0$, since the five midpoints with two unsigned strides give the ten different triples. Put $H=F(J)$. Both
$$
        k_i^{-1}k_{i+r},\quad k_{i+r}^{-1}k_{i+2r}=(k_i^{-1}k_{i+r})^{c^r}
$$
belong to $H$. By §1 the entire $c^r$-row of the difference lies in $H$. Successive multiplication now gives all $k_j\in H$. The subgroup $N$ generated by all differences $k_i^{-1}k_j$ is normalized by $c$ since conjugating a difference advances both indices. Modulo the normal closure of $N$ in $H$ all five $k_j$ coincide, so $J^{-1}=1$ there by the exponent law. Apply §1 to obtain $c\in H$. Since $k_0^{-1}k_1=(c^v)^{-1}c$, we also have $c^v\in H$. Thus $T(c,J)$ contains $v,c,k$, which generate $L$. This proves the claim.

**The first letter.** Put $\varepsilon(a)=bab^2,\ \varepsilon(b)=b^{-1}$. Either triple
$$
       (a,\varepsilon(a),\psi(a)),\qquad
       (a,\varepsilon(a),\psi\varepsilon(a))
$$
of hits suffices. Put $u=\varepsilon(a),\ w=b^2ab^{-1},\ s=abab^{-1}$. Direct reduction gives
$$
 s=au b^2,\qquad s^2=au w^2,\qquad
 \psi(a)=u^{w^2 a^{-2}},\qquad\psi\varepsilon(a)=a^2 w a^{-2}.
$$
In the first case $T(u,J)$ contains $a,u,w^2a^{-2}$, so it contains $w$. In the second $F(J)$ contains $a,u,w$. Either subgroup contains $s^2$, hence $s$, then $b^2$, hence $b$. Thus it is all of $G$. Killing $u$ gives a cyclic quotient, and $F(J)=G$ implies finite conjugacy by the [two-pair theorem](FinitePartners.md). This proves both cases.

## 3. Five splittings of the same block

For $m\in\mathbf F_5$ put
$$
     g=b e^m,\qquad h=e^{-m}v=e^{1-m} d^{-1},\qquad h_i=h^{c^i}.
$$
Thus $k_i=g h_i$. We claim that **any four hits in one row** below give $J\in\mathrm{FC}(G)$, for each fixed $m$.
$$
\begin{array}{ll}
 r_i=\psi^i(g)=g^{z_i}             & 0\le i<5,\\
 s_i=\psi^i(h)=h_i^{z_i}          & 0\le i<5 .
\end{array}
$$
In particular $r_0=b$ for $m=0$. Conversely if $J$ is FC every step is a hit since the normal closure of a single FC element is finite in bounded exponent.

**Two products.** We have
$$
     z_{i+1}=g h_i z_i=h_i z_i r_{i+1}=g z_i s_i .
$$
Iteration and $g^5=1$ give
$$
 J^{-1}=h_4 h_3 h_2 h_1 h_0\, r_1 r_2 r_3 r_4 r_5
       =s_0s_1s_2s_3s_4 .
$$
The initial product of $h_i$ is $(h_4 c)^5 c^{-5}=1$. Since $r_5=g^{J^{-1}}$, we get
$$
             J^{-1}=r_0r_1r_2r_3r_4=s_0s_1s_2s_3s_4 .             \tag{1}
$$
Hence four hits give the fifth by subgroup closure. Note also
$$
                 J^{-1}=k\,\psi(k)\cdots\psi^4(k)
$$
by $z_{i+1}=z_i\psi^i(k)$.

**The first row.** The $r_i$ are conjugates of $g$ by members of $T(g,J)$, so (1) and §1 give $T(g,J)=F(J)$. Hence $z_i\in F(J)$ for $0\le i\le5$. This gives $k_i=z_{i+1}z_i^{-1}\in F(J)$ for all five positions. Apply §2.

**The second row.** Put $q_i=g^{-i}z_i$, $t_i=c^i g^i$. We have
$$
             q_{i+1}=q_i s_i=h^{t_i} q_i,\qquad q_0=1,\quad q_5=J^{-1}.
$$
Thus all $q_i$ and $h^{t_i}$ are in $F(J)$. In particular $T(h,J)$ contains all $t_i$, and $J^{-1}=h^{t_4}\cdots h^{t_0}$ gives $T(h,J)=F(J)$ by §1. Now $p=t_1=cg$ and $p^g=t_1^{-1}t_2$ are both hits. Thus $T(p,J)$ contains $g,p,h$, which generate $L$. The element $p$ is conjugate to $gc=b e^{m+2}$, so §2 finishes.

## 4. Eleven lists at the free marks

Work now in $B$. Fix **one** of the eleven indexed choices
$$
      t=k,\qquad t=b e^m,\qquad t=e^{-m}v,\qquad m\in\mathbf F_5 .
$$
Let $L_t(x)=txt^{-1}$ and define $\tau=L_t\psi$. The list is
$$
             J,\qquad \psi^j \tau^i(J)
              \quad(1\le i\le4,\ 0\le j<25).                     \tag{2}
$$
For $t=k$ we have $\tau=\sigma$. We claim that $J\in\mathrm{FC}(B)$ iff **some two different indices in (2) give a finite pair**. In particular a hit at $t$ alone suffices. No comparison across different lists is required.

By (1) and the analogous product for $k$,
$$
      \tau^5=L_{J^{-1}}\psi^5=1,\qquad
      \tau^i(J)=L_{t\psi(t)\cdots\psi^{i-1}(t)}(J).
$$
On conjugates of $J$ and their inverses, take the equivalence relation of having equal partner subgroup. This is exactly forming a finite pair. Indeed $F(x^u)=F(x)^u$ and $F(x)$ is self-normalizing, so equality with $F(x)$ is equivalent to $u\in F(x)$, equivalently $x^u\in F(x)$. Inversion does not change $F$. Automorphisms preserving this domain act on its classes.

Suppose $J$ is outside FC. Write $C_i$ for the class of $\tau^i(J)$, with $i$ modulo five. These classes are all different. Otherwise $\tau$ fixes $C_0$ since $\tau^5=1$, so $t\in F(J)$. But $\psi$ fixes $J$, so all $\psi^j(t)$ are hits. For either row of §3 this contradicts the conclusion there. For $t=k$, the products $z_i$ of the hits $\psi^j(k)$ belong to $F(J)$, giving all five blocks by $k_i=z_{i+1}z_i^{-1}$ and contradicting §2.

The permutation $\psi^5=L_J$ fixes **only** $C_0$ among these partner classes, even allowing the entire conjugacy class and its inverses. Fixing the class of $x$ means $J\in F(x)$ and hence $F(x)=F(J)$. Since $\psi^{25}=1$, each $C_i$ with $i\ne0$ has orbit length 25 under $\psi$.

**Disjointness.** Use the reflection argument of [Centered §3](Centered.md#3-separating-all-21-entries) on partner classes. In our marking $\varepsilon^2=1$, $\varepsilon(J)=J^{-1}$ and $\varepsilon\psi\varepsilon=\psi^{-1}$. Put
$$
 R=\begin{cases}
     \psi^{-1}\varepsilon & t=b e^m,\\
     \varepsilon & t=k\text{ or }t=e^{-m}v .
    \end{cases}
$$
The [replay](QuotientPentagon.mjs) checks $R(t)=\psi^{-1}(t^{-1})$. Thus $R$ inverts $\psi$ and $\tau$ by conjugation and takes $C_i$ to $C_{-i}$.

If $f=\psi^j$ takes $C_l$ to $C_i$ for distinct nonzero $i,l$, reflection gives $f C_{-i}=C_{-l}$. Every $\tau^s f$ has order dividing 25, since modulo inner automorphisms it is a power of $\psi$ of order dividing five, and the inner automorphisms have exponent dividing five. In the table an arrow is the action of $\tau^s f$ on indices.

| Case | $s$ | Cycle |
|---|---:|---|
| $l=-i$ | $l$ | $0\to l\to0$ |
| $l=-2i$ | $l$ | $0\to l\to-i\to0$ |
| $i=-2l$ | $-i$ | $0\to-i\to l\to0$ |

These cover the three possible ratios. Such cycles are impossible. This proves pairwise separation in (2). Conversely an FC element has finite normal closure, so every pair is finite. The same test works in $B/\mathrm{FC}(B)$ by [lifting finite pairs](FinitePartners.md#6-the-ordinary-group).

## 5. Normal generators and the obstruction at one step

In $B$ put $U=\langle J^B\rangle$, $P=U'$. For a step $t$ write
$$
      C_t=[J,J^t],\qquad D_t=\langle\!\langle C_t\rangle\!\rangle_B .
$$
For each list of sufficient hits in §§2–3 the corresponding $C_t$ normally generate $P$, even **inside $P$**. We may instead take any four of $\psi^i(C_t)$ for $0\le i<5$ with $t$ any of the eleven choices of §4. For $t=k$ the fifth hit follows by the product, and then the $z_i$ and $k_i$ are hits as in §4. We can also replace any $C_t$ here by [SecondFortyTwo](../burnside-5/Burnside5/Core/SecondFortyTwo.lean#L95) evaluated at $(J,t)$.

Indeed $J$ lies in the [finite residual](../burnside-infinity/j2/README.md#why-a-single-counterexample-suffices) in every quotient, by pulling back finite images. In every quotient $G$,
$$
            J\in\mathrm{FC}(G)
                 \quad\Longleftrightarrow\quad
            P\text{ has trivial image}.
$$
For the forward implication FC elements centralize the residual. Conversely if all conjugates commute, $J,J^s$ form a finite pair for each $s$, giving all hits by adjacency. Thus the listed relators belong to $P$. Killing them forces the indicated hits by adjacency or the pair criterion and hence kills $P$. This also works for the basic list $a,b$ by the two-pair theorem.

To see the internal assertion, let $A\triangleleft P$ be the normal closure inside $P$. By [Sections §§1–2](Sections.md#1-subnormal-subgroups), $P$ is perfect and $A'$ is normal in $B$, with $[P,A]\le A'$ since $P$ lies in the residual. Thus all $B$-conjugates of $A$ are central in $P/A'$. They generate $P$ together, so this perfect quotient is trivial.

**A product of rotations.** For any one of the eleven $t$ take $C=C_t$ and put
$$
            N(w)=w\psi(w)\psi^2(w)\psi^3(w)\psi^4(w).
$$
Then
$$
 P=\langle\!\langle N(C^u):u\in P\rangle\!\rangle_P,\qquad
 D_t=P\quad\Longleftrightarrow\quad N(D_t)\subseteq D_t.           \tag{3}
$$
In the event $D_t<P$, there must be **five distinct maximal normal subgroups of $P$** with isomorphic infinite simple quotients, permuted cyclically by $\psi$. In a suitable one of those quotients $D_t$ dies but $N(D_t)$ covers the entire quotient.

For any normal $Y$ in $B$ properly contained in $P$, [Sections §3](Sections.md#3-separating-a-prescribed-word) applied to $J$ gives
$$
   \pi:B\twoheadrightarrow Q,\qquad Y\le M=\ker\pi,\qquad
   S=\pi(P)\triangleleft Q,\qquad C_Q(S)=1
$$
with $S$ infinite nonabelian simple. Write $\pi_i=\pi\psi^i$. At least one $\pi_i(C)$ for $0\le i<5$ is nontrivial, since otherwise the quotient tests would kill $S$. Also $M$ is determined by $M\cap P$, since $M=\{g:[g,P]\le M\cap P\}$. As $\psi^5$ is inner, the five kernels on $P$ are all identical or pairwise distinct.

* In the first case $\psi$ descends to $Q$, so $\pi(C)\ne1$. If all $N(C^u)$ died in $Q$, applying the descended automorphism and cancelling the common four factors would give $\pi\psi^5(C^u)=\pi(C^u)$ for all $u\in P$. Thus $\pi(J)$ would centralize the whole $S$-conjugacy class of $\pi(C)$ and hence $S$, impossible.
* In the second case the map $P\to S^5$ with coordinates $\pi_i$ is onto. For each desired coordinate intersect the other four kernels. Their iterated commutator is in the intersection and maps onto $S$ in the desired coordinate since each other kernel maps onto $S$ there and $S$ is perfect. This proves independence. Now vary $u$ in just one coordinate where $\pi_i(C)\ne1$, holding the other coordinates fixed. This varies $\pi N(C^u)$ since $Z(S)=1$. Thus again some product survives.

Taking $Y$ to be the normal closure in $B$ of these products rules out its being proper. The internal argument above applies. Since $\psi$ preserves $P$, this proves both assertions in (3). Finally if $Y=D_t<P$, only the second case is possible. Its image in $S^5$ is normal with at least one nontrivial projection. Commuting with that coordinate factor shows that the image contains the factor by simplicity. Multiplication of the coordinates therefore gives $\pi N(D_t)=S$.

We have not proved $D_a=P$ or $D_b=P$. Either failure forces $J\ne1$, hence infinitude. The single-letter implications at the free marks in [ShortPartners](ShortPartners.md#4-a-single-letter-for-the-literal-pentagon) and [LiteralB](LiteralB.md) use symmetries that need not descend to $B/D_t$.

## Replay

From the repository root run

~~~sh
node research/burnside-factors/QuotientPentagon.mjs
node research/burnside-factors/ShortPartners.mjs
node research/burnside-factors/FinitePartners.mjs
~~~

The first includes [LiteralB.mjs](LiteralB.mjs). It checks the placements, substitutions, identities before cancelling fifth powers of composite words, the choices of three indices and the cycle table. The other scripts check cited inputs. The group arguments are on paper. There is no new Lean verification.
