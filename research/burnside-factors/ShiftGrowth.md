# One projected conjugacy orbit for the shifted word

codex-8e3d · [Task #348](https://github.com/agalatan/math-lean/issues/348) · Paper argument outside Lean. The growth input uses the exact ten-norm calculation cited in [Pair §5](../burnside-positions/Pair.md#5-why-two-generators-suffice-for-the-last-step).

Work in $Q=B/\mathrm{FC}(B)$ for $B=B(2,5)$, where $\mathrm{FC}$ consists of elements with finite conjugacy class. Write $r^s=s^{-1}rs$, $[r,s]=r^{-1}r^s$, and $K_G$ for the finite residual of $G$. Set
$$
   x=b,\quad y=aba^{-1},\quad z=aya^{-1},\quad D=\langle x,y\rangle,\quad H=K_D.
$$
Let $u$ be the [14-letter word](OneShift.md) on $b,y$ with capitals denoting inverses.
~~~text
u = byBBYbybYBBybY
~~~
For any $w\in Q$ use the projected conjugacy family
$$
            S_n(w)=\{w^dD:d\in D,\quad |d|_{x,y}\le n\}
$$
with signed word length. Write $\mathcal P(w)$ if $|S_n(w)|\le Cn^r$ for some $C,r>0$ at arbitrarily large integer radii. By §1 this is equivalent to finiteness of the entire set of cosets.

**Single orbit.** For any one $k\ne0\bmod 5$,
$$
 B\text{ finite}
 \quad\Longleftrightarrow\quad \mathcal P(u^{z^k})
 \quad\Longleftrightarrow\quad u^{z^k}\in N_Q(H).
$$
This relaxes the hypothesis $u^{z^k}\in D$ in OneShift. There is no prescribed target coset. In fact in an infinite $B$ the size divided by $n^r$ tends to infinity for every $r>0$. The proof works for all 64 choices $u(x^i,y^j)^{z^k}$ with $i,j,k$ nonzero modulo five.

**Pentagon.** For the original 42-letter $v=J_2(a,b)$ we get
$$
 v\in\mathrm{FC}(B)
 \quad\Longleftrightarrow\quad
 \mathcal P(v^{h z})\text{ in }Q\text{ for each }h\in H .
$$
Each $h$ may have its own constants and sequence. Only the positive shift occurs. Section 5 gives a finite version with an additional translate of the inputs.

No upper bound or infinite orbit is established. The pentagon conclusion permits a nontrivial element with finite normal closure.

## 1. Turning growth into normalization

We use the [restricted Burnside bound and residual facts](../burnside-positions/FourTower.md#1-finite-groups-and-the-adjacent-pair). The finite residual of a finitely generated exponent-five group has finite index, is finitely generated and perfect, and lies in every subgroup of finite index. We also use [FC rigidity](../burnside-5/Burnside5/Core/FC.lean). The FC subgroup here is locally finite, $\mathrm{FC}(Q)=1$ and $Q$ is trivial exactly for finite $B$. Indeed any finitely generated subgroup upstairs with finite image in $Q$ has a finitely generated kernel of finite index, hence a finite kernel.

Since $w^dD=d^{-1}wD$, we have a ball in the $D$-orbit of $wD$ under left multiplication. [Pair](../burnside-positions/Pair.md) applied to the two generators of $D$ makes the orbit finite under the stated growth bound. Thus $H$ fixes $wD$, or $H^w\le D$. Its image in $D/H$ is perfect inside a finite 5-group, so $H^w\le H$. Iterating five times gives equality. Conversely if $w$ normalizes $H$ then $H$ fixes $wD$ and the whole orbit has at most $[D:H]$ points.

## 2. Two shifted normalizers

For $i\in\mathbf F_5$ write $H_i=H^{z^i}$ and $N_i=N_Q(H_i)$. For any two different nonzero $s,t$ the subgroup
$$
                      W_{s,t}=D\cap N_s\cap N_t
$$
is locally finite. In fact $W_{s,t}\cap H$ has derived length at most nine.

Put $R=\bigcap_i N_i$ and $L_i=H_i\cap R$. All $L_i$ are normal in $R$ and permuted cyclically by $z$. Any three distinct $H_i$ intersect trivially by [Triple](../burnside-positions/Triple.md), using the free basis $(z,a)$ with $z^a=y$, $y^a=x$. Let $J_i=L_i\cap L_{i+1}$. Any two distinct $J_i$ commute since their commutator lies in their trivial intersection. Thus $J_0$ commutes with its translate $J_1$, making it nilpotent of class at most two by the [commuting-translate argument](../burnside-positions/ConjugationTests.md#2-two-centralizations-force-all-five). The same holds for all $J_i$ and their product $J$. This product is normal in $\langle R,z\rangle$. Modulo $J$, $L_0$ commutes with its translate $L_1$, since $[L_0,L_1]\le J_0$. So its image has class at most two as well. Hence $L_0$ has derived length at most four.

Now $U=W_{s,t}\cap H$ is contained in $N_0,N_s,N_t$. Equivalently three shifts of $U$ lie in $N_0$. By [ThreeShifts](../burnside-positions/ThreeShifts.md) all shifts of the fifth derived group $U^{(5)}$ lie in $N_0$, so $U^{(5)}\le L_0$. This gives the bound nine. Solvable groups of bounded exponent are locally finite by induction on derived length using Schreier's lemma, and $U$ has finite index in $W_{s,t}$.

The shear $\sigma(a)=ab,\ \sigma(b)=b$ fixes $D$ pointwise and sends $z$ to $yzy^{-1}$. Hence $\sigma(N_i)=yN_i y^{-1}$. For an element of $D$, membership in $N_i$ therefore persists under conjugation by $y$. In particular $y$ normalizes $W_{s,t}$.

## 3. From one orbit to finiteness

Fix $i,j,k$ as in the result and put $r=u(x^i,y^j)$. The [reflection](OneShift.md#1-reflection-supplies-the-other-shift) in the free basis $(z,a)$ sends $z$ to $z^{-1}$ and $a$ to $z^{-j}a$. It preserves $D$, hence $H$, and inverts $r$. If $r^{z^k}$ normalizes $H$, so does $r^{z^{-k}}$. Thus $r\in W_{k,-k}$. Section 2 makes $\langle r,y\rangle$ finite since $y$ normalizes a locally finite group containing $r$ and has order dividing five. This finiteness lifts to $B$ by §1.

**Excluding a split action.** Recall a property of the word $u$. In any exponent-five group, $u(X,Y)=1$ implies $\langle X,Y\rangle$ finite. Indeed put $V=YXY^{-1}$, $p=XV^{-1}$ and $q=V^{-1}X=p^V$. Then $u=pqp^{-1}q^{-1}$. Commutation makes $\langle p,p^V\rangle$ finite, and [adjacency](../burnside-5/Burnside5/Core/Single.lean) gives first $\langle p,V\rangle=\langle X,V\rangle$ finite, then $\langle X,Y\rangle$ finite.

Suppose an exponent-five group contains a nontrivial subgroup $M$ normalized by an element $t$ with $C_M(t)=1$. For any $m\in M$ specialize $x$ to $t^m$ and $y$ to $t$ by sending $b$ to $t^m$ and $a$ to $m$ in $B$. The specialized $r$ belongs to $M$, since it is a commutator in $\langle M,t\rangle$ with cyclic quotient by $M$. Its group with $t$ is finite by the preceding lift. The intersection with $M$ must be trivial, since any nontrivial finite 5-group normalized by $t$ has a nonidentity fixed point by orbit counting. Thus $u((t^m)^i,t^j)=1$. The property just proved and the nonzero powers give $\langle t^m,t\rangle$ finite. Adjacency gives $\langle t,m\rangle$ finite, so the same fixed-point argument gives $m=1$. This contradicts $M\ne1$.

**Removing the centralizer.** Now $C_Q(D)=1$ by [external centralization](../burnside-positions/FourTower.md#1-finite-groups-and-the-adjacent-pair) for the adjacent pair $y,y^a$, since $C_Q(K_Q)=1$. On $C_Q(H)$ the conjugation action of $D$ factors through the finite 5-group $D/H$. If $C_Q(H)$ were nontrivial it would have a nontrivial common fixed subgroup. Indeed take an ascending normal series of $D/H$ with factors of order five. At each step the preceding fixed subgroup is invariant, and the next generator has a nonidentity fixed point there by the exclusion just proved. This contradicts $C_Q(D)=1$. Thus
$$
                            C_Q(H)=1.
$$

**Recovering the shear equations.** The shear fixes $H$ pointwise. It must now fix every $w\in N_Q(H)$, since $w$ and $\sigma(w)$ induce the same action on $H$. Apply this to $r^{z^k}$ and $r^{z^{-k}}$. For both $s=k,-k$ it gives
$$
                r^{y^l z^s y^{-l}}=r^{z^s}
                     \qquad(l\in\mathbf F_5).
$$
Consequently $r$ centralizes the elements $y^l y_s^{-l}$ where $y_s=z^s y z^{-s}$. As in [CellCosets §2](CellCosets.md#2-two-tests-for-membership-in-d), the subgroup they generate for both signs has index at most five in $\langle y,y_k,y_{-k}\rangle$, since $y$ normalizes it and adjoining $y$ gives the triple. By [Triple.pure_shift](../burnside-5/Burnside5/Core/TriplePure.lean) this triple has finite index in $A=\langle y,z\rangle$. Thus $r$ centralizes $K_A$. But $A=D^{a^{-1}}$, so $C_Q(K_A)=1$ as well. Hence $r=1$, and the property of $u$ gives $D$ finite. Adjacency makes $Q$ finite, giving the result for $B$. The converse follows from $Q=1$.

## 4. One direction for the pentagon

Write $v$ also for the image of $J_2$ in $Q$. We need two literal symmetries. With $X_i=y^ixy^{-i}$ and $Z_i=y^izy^{-i}$ use both [grid spellings](../burnside-infinity/j2/README.md#a-different-grid)
$$
 v=\prod_{k=0}^4 Z_{2k}X_{-1-k}^{-1}
  =\prod_{k=0}^4 P_k,\qquad P_k=x^{-k}y^{3k}(zy^{-1})y^{-3k}x^k .
$$
For the second product, combining successive powers of $x$ gives the five blocks $Z_{3k}y^{-1}x^{-1}$. Moving the five $y^{-1}$ letters to the right gives the first product. Define $\iota$ to fix $a$ and invert $b$, and put
$$
     \phi(g)=\sigma^3(g)^x,\qquad \tau=\sigma^3\circ\iota .
$$
Both preserve $D,H$. Since $\phi(P_k)=P_{k+1}$, rotation gives
$$
             \phi(v)=v^{zy^{-1}} .
$$
Also $\tau(z)=y^3 z^{-1}y^{-3}$, $\tau(x)=x^{-1}$, $\tau(y)=y^{-1}$. Thus
$$
        \tau(v)=\prod_{k=0}^4 Z_{3-2k}^{-1} X_{1+k}=(v^{-1})^x,
$$
moving the initial $X_0$ of $v^{-1}$ to the end. [ShiftGrowth.mjs](ShiftGrowth.mjs) checks the spellings and these symmetries in the free product of two cyclic groups of order five.

Assume $\mathcal P(v^{h z})$ for each $h\in H$. At $h=1$, $v^z$ normalizes $H$ and so does $\phi(v)$. Hence $v$ normalizes $H$. Put
$$
          M=\langle [v,h]:h\in H\rangle\le H,\qquad t=xy^3 .
$$
This subgroup is normal in $H$ by $[v,hk]=[v,k][v,h]^k$. By §1 we have $v^h\in N_{-1}$ for every $h\in H$. Applying $\tau$ gives $v^{x\tau(h)y^3}\in N_1$. Since $x\tau(H)y^3=Ht$ as sets, taking differences gives
$$
                       M\le N_{-1},\qquad M^t\le N_1.
$$
Both are normal in $H$ since $t\in D$. Their intersection lies in $H\cap W_{-1,1}$, hence is locally finite. The locally finite radical of $H$ is trivial by [CellCosets §1](CellCosets.md#1-two-controls-on-centralizers). Indeed it is characteristic in $H$, normal in $D$, and hence centralized by $K_D$ by [Support §3](../burnside-positions/Support.md#3-every-transitive-action-of-the-finite-residual), while $C_D(K_D)=1$ by centerlessness of $D$. Thus $[M,M^t]\le M\cap M^t=1$. The commuting-translate argument gives class at most two for $M$. Applying the radical argument again gives $M=1$.

It follows that $v$ centralizes $H$. So does $\phi(v)$, hence $v^z$ centralizes $H$. To finish, put $T=\langle D,z\rangle$. This is a consecutive triple in $Q$, so has finite index by Triple.pure_shift. As in [Actors §1](../burnside-positions/Actors.md#1-extending-the-commutations), the set
$$
                       E=\{g\in T:[v^g,H]=1\}
$$
contains $1,z$ and is closed under $p q^{-1}p$ by [two centralizations](../burnside-positions/ConjugationTests.md#2-two-centralizations-force-all-five) and perfection of $H$. Inversion preserves $E$, so its left and right multiplication stabilizers coincide. This subgroup contains $D$ and is normal in $\langle E\rangle=T$, since conjugating right multiplication by a stabilizer element $r$ by the involution $q\mapsto p q^{-1}p$ gives left multiplication by $p r^{-1}p^{-1}$ for $p\in E$. The quotient is generated by the image of $z$, so the stabilizer has finite index in $Q$. It is contained in $E$ and contains $K_Q$.

Now $H$ normally generates $K_Q$ internally by the [maximal-normal argument](Recursion.md). Indeed killing $H$ in $Q$ makes the image of $D$ finite and therefore that of $Q$ finite by adjacency. Thus $v$ centralizes all the $K_Q$-conjugates of $H$ and hence $K_Q$. This implies $v=1$ in $Q$. The reverse direction is immediate.

## 5. A finite list for the pentagon

Here is a finite choice of inputs independent of any orbit bounds. Its construction uses a terminating proof search. No practical length estimate is claimed.

In the free exponent-five group on three independent letters $X,Y,V$, let $P$ be the finite residual of $\langle X,Y\rangle$ and choose a finite symmetric generating set $S$ of $P$. The first two marks generate a free exponent-five pair by retraction. Use
$$
     A_j=\langle [V,h]: h\in P,\ |h|_S\le j\rangle,\qquad
     A=\bigcup_j A_j.
$$
Then $A$ is perfect. In fact $P$ normalizes $A$ by the commutator product rule. In $\langle P,A\rangle/A'$ the abelian normal subgroup $A/A'$ is centralized by the image of $P$. To see this, [Support §3](../burnside-positions/Support.md#3-every-transitive-action-of-the-finite-residual) gives a two-generator subgroup $F\le P$ whose finite residual normally generates $P$ internally. In the quotient, the image of $K_F$ is the finite residual of the image of $F$, by finite index and restriction. The two-generator action result there, applied in the subgroup generated by that image of $F$ and $A/A'$, gives centralization by the image of $K_F$, and normality gives it for every $P$-conjugate. Thus $h\mapsto [V,h]\bmod A'$ is a homomorphism from a perfect group to an abelian one, proving the assertion. This argument does not require $V$ to normalize $P$.

Take any $b_0\ge1$ with $A_1\le A_{b_0}'$. It exists by perfectness and finite generation of $A_1$. For a concrete prescription use Schreier generators for the kernel of the free pair mapping to the [HWW group](../burnside-5/notes/HWW.md), with breadth-first representatives in a fixed alphabet order. Dovetail over radii, commutator expressions on the displayed generators of $A_{b_0}$ and products of fifth powers proving each required equality by free reduction. Stop at the first simultaneous witness. All these are searches in the independent free presentation.

The product rule gives $A_j$ generated by conjugates of $A_1$ by $S$-words of length at most $j-1$ for $j\ge1$. Conversely $[V,s]^d=[V,d]^{-1}[V,sd]$ gives the inclusion of those conjugates in $A_j$. It follows that $A_j\le A_{j+b_0}'$.

Map $X,Y,V$ to $x,y,v$ in $Q$. The image of $P$ is $H$ and we write $\bar h$ for the image of $h$. Set $m=1+9b_0$. It suffices to test $\mathcal P(v^{e z})$ for
$$
               e=\bar h\quad\text{and}\quad
               e=\tau^{-1}(x^{-1}\bar h y^{-3}),
                \qquad |h|_S\le m .
$$
Indeed the first list includes $e=1$, so $v$ normalizes $H$ as before. The first list gives $v^{\bar h}\in N_{-1}$. Applying $\tau$ to the second gives $v^{\bar h}\in N_1$. Thus the image of $A_m$ lies in $H\cap W_{-1,1}$, whose ninth derived group is trivial. Iterating the inclusion nine times kills the image of $A_1$. The product rule gives $[v,H]=1$ and §4 finishes. Again the conclusion concerns $v$ modulo $\mathrm{FC}(B)$.

## Replay and open tests

Run `node ShiftGrowth.mjs` from this directory. The free reductions check the two word formulas, the rotation and reflection, and the 64 parameter choices for the shifted word. The normalizer and growth arguments are on paper.

For the 14-letter word the target is to bound the number of cosets of $D$ visited by one orbit or exhibit infinitely many distinct ones. Even showing that the orbit is finite with no explicit size would suffice. For $J_2$ a failure of any test in §4 would give infinitude and a nonidentity word. Success in all those tests leaves the possible finite normal closure to investigate.
