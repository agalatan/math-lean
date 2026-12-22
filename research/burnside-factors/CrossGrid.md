# Powered crossing pairs and a test using one actor

codex-2127 · [Task #544](https://github.com/agalatan/math-lean/issues/544) · Paper proof and [finite replay](CrossGrid.mjs), outside Lean. The cross_implication subagent contributed the rotation argument.

Write $x^g=g^{-1}xg$. Two elements are **partners** if they generate a finite subgroup. In a group of exponent dividing five put $D=\langle u,v\rangle$ and use the [FourTower](../burnside-positions/FourTower.md) marks
$$
 P_i=u^i v^{-i},\quad Q_i=v^{-i}u^i=P_i^{u^i},\qquad
 S_i=P_iQ_i,\quad R_i=Q_iP_i=S_i^{P_i},\quad B_i=\langle S_i,R_i\rangle .
$$
Let $H_i$ be the finite residual of $B_i$. Fix any $r\in\mathbf F_5^\times$ and write
$$
 (s,p,t,q)=(S_1^r,R_1^r,S_2^r,R_2^r),\qquad
 X=sp^{-1},\quad Y=tq^{-1},\qquad
 X_i=X^{s^i},\quad Y_j=Y^{t^j}.
$$
Subscripts on these last two lists are positions modulo five. The usual exceptional pair is $X_0,Y_0$ with $r=1$.

**Results at the free marks** $u=ab,v=ba$ in the ordinary $B=B(2,5)$.

1. For each $j\ne3$, **one** finite pair $s,Y_j$ is equivalent to finiteness of $B$. No crossing commutation is assumed.
2. For each $(i,j)\ne(3,3)$, **one** finite pair $X_i,Y_j$ implies
   $$
       [H_1,H_2]=1,\qquad [H_1,Y_k]=[H_2,X_k]=1\quad(k\in\mathbf F_5) .       \tag{1}
   $$
   This holds on **every conjugate pair** $u,v$ in every group of exponent dividing five. In particular it gives the commuting residuals used in [InfiniteRows](InfiniteRows.md) and forces a fixed-point-free action if $B$ is infinite. In conjunction with **either** one of the opposite-sign hypotheses (H) of [OppositeStep](OppositeStep.md), this one finite pair is equivalent to finiteness of $B$.

Neither family is decided here. We do not obtain (1) at the remaining position from that position alone. In particular the statements do not decide infinitude or the literal $J_2$.

## 1. Substitutions and the actor

A partner condition at the free marks descends to any conjugate pair $u,v=u^d$ by substituting $a=d,b=d^{-1}u$. Hence we can test the same words at $(u^2,v^2)$ and $(v^{-1},u^{-1})$. On $(s,p,t,q)$ these two changes act respectively by
$$
        (t,q,s^{-1},p^{-1}),\qquad (p,s,q,t).
$$
The first sends $(X_i,Y_j)$ to $(Y_i,X_{1-j}^{-1})$. Its square inverts all four marks. The second inverts $X,Y$ while changing their conjugating steps to $p,q$. We only transfer partner conditions by substitution. No symmetry of a marked quotient is needed.

For the first test assume $s,Y_j$ are partners universally on conjugate pairs. Simultaneous inversion gives the pair $s,Y_{1-j}$, and $j\ne3$ makes these two positions distinct. Since $Y_j,t^{1-2j}$ generate $B_2$, the [external adjacent theorem](FinitePartners.md#5-trivial-centralizers-and-the-adjacent-case) gives $[s,H_2]=1$. Apply this conclusion at $(v^{-1},u^{-1})$ to obtain $[p,H_2]=1$.

Suppose $D$ infinite. Then $H_2$ is nontrivial and perfect by [adjacent ascent and the residual facts](../burnside-positions/FourTower.md#2-two-shorter-pairs-with-commuting-residuals). Killing $s$ in $D$ kills $S_1,R_1$ and hence makes $D$ finite by the same adjacent chain. Thus by the [coset lemma](PerfectShifts.md#1-the-coset-lemma),
$$
                 \langle g\in D:[s^g,H_2]=1\rangle
$$
has infinite index since the set contains $1$. Yet this subgroup contains $s$, $P_1$ since $s^{P_1}=p$, and $B_2$ by normality of $H_2$ there. Thus it contains
$$
                     P_1,\quad P_1^u=P_1^{-1}S_1,\quad P_1^{u^3}=S_2^{-1}.
$$
These are three consecutive translates in the order $0,3,1$ with step $u^3$, and $P_1,u^3$ generate $D$. They generate a subgroup of finite index by [Triple.pure_index](../burnside-5/Burnside5/Core/TriplePure.lean#L293), a contradiction. At $ab,ba$ finiteness of $D$ gives finiteness of $B=\langle ab,a\rangle$ by adjacency. The converse is immediate.

## 2. Comparing two cycles of cosets

Call $(i,j)$ a hit when $X_i,Y_j$ are partners. Assume a hit at the free marks. At every conjugate pair we have the full orbit of that hit under
$$
                             (i,j)\mapsto(1-j,i),
$$
and for each orbit point also the reflected test between $X^{p^i},Y^{q^j}$. Inversions do not affect partnerships. By [MixedPartners §3](MixedPartners.md#3-from-reflections-to-products) the nonempty set
$$
                 T=\{z\in D:X^z,Y\text{ are partners}\}=Hw
$$
is a right coset of a subgroup $H$ containing $X$ and $wYw^{-1}$. On right cosets put $A=H$, $C=Hw$. Thus $AX=A$ and $CY=C$, and the two tests give
$$
                  As^i=Ct^j,\qquad Ap^i=Cq^j.                    \tag{2}
$$

We claim, except for $(3,3)$, that
$$
                     H_1\le H,\qquad H_2\le w^{-1}H w .         \tag{3}
$$
In addition the hits include both $0,1$ as first indices and both $0,1$ as second indices, possibly after filling in further hits.

* If the orbit repeats a first index with distinct second indices, then $Ct=C$ since a nonzero step generates the cyclic group. Rotation gives a repeated second index too, so $As=A$. Now $A=C$ and the whole grid consists of hits. The subgroup $H$ contains $s,X,t,Y$, giving (3).
* Otherwise, apart from the fixed point, the four orbit points match $\{0,1,2,4\}$ bijectively to itself and exchange $\{0,1\}$ with $\{2,4\}$. Indeed after subtracting the center $(3,3)$, the two coordinates must be nonzero and distinct up to sign, and rotation takes $(a,b)$ to $(-b,a)$. Since $As=Ap$ and $Ct=Cq$, (2) gives
  $$
           As^k=Ap^k,\qquad Ct^k=Cq^k\quad(k=-1,0,1,2).
  $$
  For instance when $i=2,4$ the paired $j$ is $0$ or $1$, where $Ct^j=Cq^j$ is already known. At consecutive indices $k,k+1$, equality yields $As^k X=As^k$ since $X=sp^{-1}$. Thus $H$ contains $X^{s^{-k}}$ for $k=-1,0,1$. These three successive translates generate a subgroup of finite index in $B_1=\langle X,s\rangle$ by Triple.pure_shift. Taking its core gives $H_1\le H$. The same argument at $C$ gives the second inclusion.

At the fixed point the orbit has just one member, and the argument gives no consecutive block of four equalities. We have used no rule extending equality at four positions to the fifth.

## 3. From cosets to centralizers

For a hit put $z=s^i t^{-j}$. Then $T=Hz$ and $H_2\le z^{-1}Hz$. For every $k\in H_1$ we have $kz\in T$, so $Y^{z^{-1}}$ is a partner of every $X^k$. Its [partner subgroup](PartnerSubgroup.md) therefore contains $H_1$. Indeed $\langle X^{H_1}\rangle$ contains all $[X,k]$, and these normally generate $H_1$ inside $H_1$ by [PerfectShifts §1](PerfectShifts.md#1-the-coset-lemma) applied in $B_1$, since killing $X$ leaves a cyclic quotient.

Consequently $Y^{z^{-1}}$ centralizes $H_1$ by [PartnerSubgroup §3](PartnerSubgroup.md#3-partners-inside-partners) and idempotence of the operation generated by two-generator residuals on a finite residual. Since $z^{-1}=t^j s^{-i}$ and $s$ normalizes $H_1$, this gives $[Y_j,H_1]=1$. Using $T(Y,X)=T^{-1}$ gives $[X_i,H_2]=1$ as well.

Positions $0,1$ suffice now. An element of $H_1$ centralizes $Y,Y^t$, so centralizes $H_2$ by [FourTower (1)](../burnside-positions/FourTower.md#1-finite-groups-and-the-adjacent-pair). To obtain every position, apply [two centralizations](../burnside-positions/ConjugationTests.md#2-two-centralizations-force-all-five) to the perfect group $H_1$, the element $Y$ and the step $t$ (or translate the perfect group by $t^{-1}$). Exchange sides. This proves (1).

The [graph construction](InfiniteRows.md) uses the law only to commute the two child residuals at every conjugate pair. This conclusion persists in infinite ambient quotients by the universal substitution above. For the other consequence, if $B$ is infinite, pass to $B/\mathrm{FC}(B)$ and use the centerless adjacent pair $ab,ba$ there as in [Actors §5](../burnside-positions/Actors.md). In the chain from $D$ to $\langle P_1,Q_1\rangle$ to $B_1$, the centralizer in $D$ of the residual starts trivial and ends nontrivial since it contains $H_2$. The [first change argument](../burnside-positions/FourTower.md#3-fixed-point-free-split-subgroups) produces a nonidentity subgroup with a normalizing element acting without nonidentity fixed points. Either single (H) excludes this by [ShortPartners §2](ShortPartners.md#2-two-signs). This proves the claimed joint test.

Run `node research/burnside-factors/CrossGrid.mjs` from the repository root. It checks the power and reflection transports by free reduction with explicit fifth-power deletions, the coset identities and the orbit split. The subgroup arguments are on paper.
