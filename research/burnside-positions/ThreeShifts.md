# Three shifts of a perfect subgroup

codex-8e3d · [Task #302](https://github.com/agalatan/math-lean/issues/302) · Paper derivation outside Lean

Let $G$ have exponent dividing five. Write $h^g=g^{-1}hg$, $[h,g]=h^{-1}h^g$ and $H^{(j)}$ for the derived series starting at $H^{(0)}=H$. Indices of shifts are in $\mathbb F_5$.

**Theorem.** For any subgroup $H$, element $g$ and three-element set $I$ of indices,
$$
  \left\langle (H^{(5)})^{g^j}:j\in\mathbb F_5\right\rangle
          \le \left\langle H^{g^i}:i\in I\right\rangle.
$$
In particular for perfect $H$ **any three shifts generate all five**. This applies to the finite residual of any finitely generated subgroup by [the restricted Burnside bound](Pair.md#1-growth-of-tuples) and [the finite-index argument](FourTower.md#1-finite-groups-and-the-adjacent-pair).

We prove a pointwise version. In an arbitrary right action let $x_i=xg^i$. Inside the pointwise stabilizer of any three positions, the subgroup fixing all five is normal with quotient of derived length at most five. For the theorem use the right action on right cosets of the right-hand subgroup $Q$. The group $H$ fixes $Qg^{-i}$ for $i\in I$. Thus $H^{(5)}$ fixes all $Qg^{-j}$.

For comparison, the [single-element three-translate theorem](../burnside-schreier/lean/GridRange.lean#L2235) gives a lower central bound inside a single cyclic row. Here the entries of $H$ may vary independently and the theorem addresses the shifts of the whole subgroup. The proof uses the [two-action calculation](ConjugationTests.md#2-two-centralizations-force-all-five) and avoids the incorrect product expansion recorded at CT299.2 in the [ledger](STATUS.md).

## 1. Subgroups fixing three positions

The case of a constant cycle is immediate. Otherwise let $W$ fix all five points pointwise, and let $M_{ij}$ fix the three positions other than $i,j$ pointwise. Then $W$ is normal in each $M_{ij}$. Indeed put $t=g^{j-i}$. For $h\in M_{ij}$ the norm
$$
                h h^t h^{t^2} h^{t^3} h^{t^4}=1
$$
follows by expanding $(ht^{-1})^5$. Applied at $x_j$ only the first two factors can matter, since the last three fix $x_j$. Hence
$$
                          x_j h=(x_i h^{-1})t.
$$
In particular fixing one of $x_i,x_j$ forces fixing both. For $h,k\in M_{ij}$ we obtain
$$
                  hk^{-1}\in W\quad\Longleftrightarrow\quad h^{-1}k\in W.
$$
Taking $h=wk$ with $w\in W$ proves normality. Distinct unordered pairs give subgroups intersecting in $W$.

Pass to the quotient of $\langle g,M_{ij}:i\ne j\rangle$ by $W$, which $g$ also normalizes. We retain the notation for the images. After changing starting point and step, put
$$
                      A=M_{01},\qquad B=M_{12}=A^g,\qquad N=M_{02}.
$$
We will use
$$
                         N=\{h h^g:h\in A\}.                         \tag{1}
$$
Before quotienting, $h h^g$ fixes positions $3,4$ directly and $1$ by the norm above. Conversely for $n\in N$ the same argument with step two gives $n n^{g^2}\in M_{04}$. Put $h=((n n^{g^2})^{-1})^g\in A$ and write $n_i=n^{g^i}$. Then
$$
           h h^g=n_3^{-1}n_1^{-1}n_4^{-1}n_2^{-1}=n
$$
by $n n_2 n_4 n_1 n_3=1$. This proves (1) also in the quotient.

## 2. A metabelian commutator subgroup

Put $C=[A,B]$. We have $C\le N$. To check this, work before quotienting on the orbit $x_1 A$. For $h,k\in A$,
$$
             x_1 h k^g=x_1 (h^{-1}k)^g=x_1 k^{-1} h.
$$
Thus the two actions commute there, and both fix $x_3,x_4$. This proves the inclusion. In the quotient by $W$, $A\cap N=B\cap N=1$. The group $C$ is normal in $\langle A,B\rangle$ by the commutator product rules. Therefore both factors inject into $\langle A,B\rangle/C$ and their images commute.

By (1) any $c\in C$ has form $h h^g$. In the quotient by $C$ the images of $h$ and $h^g$ are inverse and belong to the intersection of the commuting factors. By injectivity, $h\in Z(A)$ and $h^g\in Z(B)$. Thus $C\subseteq XY$ for $X=Z(A)$ and $Y=Z(B)$. Since $X,Y$ commute modulo $C$, the product $XY$ is a subgroup. Indeed $\langle X,Y,C\rangle=XYC$ and $XYC=XCY\subseteq XXYY=XY$.

Here is the elementary product argument. In $XY=YX$, put $p(x,y)=xyx^{-1}y^{-1}$ for $x\in X,y\in Y$. Conjugating on the left by $u\in X$ changes this to $p(x,y')$, where $uy=y'u'\in YX$. Likewise conjugating on the left by $v\in Y$ changes it to $p(x',y)$, where $vx=x'v'\in XY$. These changes commute, since they act on separate arguments. So $[X,Y]$ centralizes every $p(x,y)$, and $(XY)'=[X,Y]$ is abelian. In particular $C''=1$.

## 3. Two stages of commuting actions

We give details about commutators used below. Let $U,V$ be two subgroups and $L$ an abelian subgroup normalized by them with $[U,V]\le L$. Conjugation on the right makes $L$ an $\mathbb F_5$-space with commuting actions of $U,V$. Write $I_U$ for the span of $u-1$ on this space. It is an ideal in the algebra spanned by the operators of $U$. Define $I_V$ similarly.

First,
$$
                     [U',V']\le L I_U I_V.                        \tag{2}
$$
For fixed $v$ the map $u\mapsto [u,v]$ is additive modulo $L I_U$ by $[u_1u_2,v]=[u_1,v]^{u_2}[u_2,v]$. Thus $[U',V]\le L I_U$. Now fix $u\in U'$ and use $[u,v_1v_2]=[u,v_2][u,v_1]^{v_2}$ to get additivity modulo $L I_U I_V$ in the second variable.

In fact
$$
                          [U'',V'']=1.                            \tag{3}
$$
The mixed norm in [ConjugationTests §2](ConjugationTests.md#2-two-centralizations-force-all-five) gives $(u-1)^2(v-1)^2=0$ on $L$. It uses only commuting operators and the vanishing norm of each $u^i v^j$ on $L$, which follows by expanding the fifth power of the product of a member of $L$ and the inverse of the inducing element. As in that argument, modulo the span of images of $(u-1)^2$ all triple differences from $U$ act by zero. Indeed two differences anticommute there, and their product, itself a linear combination of differences, both commutes and anticommutes with a third. Thus $L I_U^3$ is contained in the span of those square images. Multiplying by $(v-1)^2$ gives zero. Apply the triple-difference argument on the invariant space $L I_U^3$ to obtain $L I_U^3 I_V^3=0$. Since $I_{U'}\subseteq I_U^2$ by additivity of $u\mapsto u-1$ modulo $I_U^2$, and likewise for $V$, applying (2) to $U',V'$ with $L I_U I_V$ proves (3).

Return to §2. Both $A,B$ normalize $XY$ since $A$ centralizes $X$, $B$ centralizes $Y$ and $[A,B]\le XY$. Thus they normalize $T=(XY)'$. On $L=XY/T$ their actions commute, $A$ fixes the image of $X$ and $B$ fixes the image of $Y$. It follows that $L I_A I_B=0$ by applying the factors in the appropriate order on each of these two images. Applying (2) in the quotient by $T$ gives $[A',B']\le T$.

Now $T$ is abelian. Apply (3) to $A',B'$ on $T$ to obtain
$$
                   [A^{(3)},(A^{(3)})^g]=1.
$$
By [CommutingShifts.engel](../burnside-5/Burnside5/Core/CommutingShifts.lean) and the [class-two argument](ConjugationTests.md#2-two-centralizations-force-all-five), $A^{(3)}$ has class at most two. Therefore $A^{(5)}=1$. This proves the asserted bound in the quotient by $W$.

## 4. What two fixed positions give

Keep the original action and let $P$ fix $x_0,x_4$ pointwise. Then
$$
                     W^{(5)}\le \operatorname{core}_P(W).
$$
Indeed, for every $h\in P$ the cycle of $gh$ contains the consecutive positions $x_3,x_4,x_0,x_1 h$. The first three are fixed by $W$. Therefore $W^{(5)}$ fixes $x_1h$. Reversing the original cycle starting at $x_4$ gives the same conclusion for $x_3h$. Thus $W^{(5)}$ fixes four points of the translated list $(x_i h)_i$, itself a pentagon with step $h^{-1}gh$. Fixing four implies fixing the fifth by §1. This gives the core inclusion.

In the action of $P$ on the union of the orbits of $x_1,x_3$, the kernel is exactly this core, again by completion from four fixed points. In the permutation image, each point stabilizer has derived length at most ten. For instance the stabilizer of $x_1$ has fifth derived subgroup in the image of $W$ by §§1–3, and that image has trivial fifth derived subgroup.

In particular, suppose a perfect subgroup fixes two positions of a pentagon but moves a third. In the corresponding action on the two orbits above it has nontrivial perfect image with solvable point stabilizers. This leaves open whether two shifts of a perfect subgroup always generate all five.

## 5. The residual of an adjacent pair

There is a stronger generation conclusion in the setting of [FourTower §1](FourTower.md#1-finite-groups-and-the-adjacent-pair). Write $K_D$ for the finite residual of a group $D$ and put
$$
                  D=\langle z,g\rangle,\qquad A=\langle z,z^g\rangle.
$$
For **every** three-element set $I$ we have
$$
                     K_D=\langle K_A^{g^i}:i\in I\rangle.              \tag{4}
$$
This is generation as a subgroup, without adding unspecified conjugators.

Indeed for any perfect $H$ put $P=\langle H^{g^i}:i\in\mathbb F_5\rangle$. Suppose $y$ normalizes both $H$ and $H^g$. The shifts of $H$ by the powers $-1,0,1$ of $gy$ are exactly $H^{g^{-1}},H,H^g$. By the theorem they generate $P$ and also the subgroup of all five shifts for $gy$. Hence $gy$ normalizes $P$. As $g$ does too, $y$ normalizes $P$.

Apply this to $H=K_A$, which is perfect. The element $z^g$ belongs to both $A$ and $A^g$ and normalizes their characteristic finite residuals. Thus $P$ is normal in $D=\langle z^g,g\rangle$. It lies in $K_D$ by restriction of finite quotients. In $D/P$ the image of $A$ is finite, so the adjacent-pair theorem makes $D/P$ finite. This proves (4).

For instance in the [crossing chain](FourTower.md#2-two-shorter-pairs-with-commuting-residuals), fix either $i=1,2$ and let $I,J$ be any sets of three residues. Applying (4) twice gives
$$
           K_D=\left\langle K_{B_i}^{\,P_i^j u^{ik}}:j\in J,\ k\in I\right\rangle .
$$
Here $D=\langle P_i,u^i\rangle$, its adjacent subgroup is $D_i=\langle S_i,P_i\rangle$, and the next is $B_i=\langle S_i,S_i^{P_i}\rangle$. Under the unshifted commutation hypothesis one has $[K_{B_1},K_{B_2}]=1$ there. In an infinite $D$ this commutation cannot extend to all nine translates of either side. Indeed either residual centralizing $K_D$ would itself be abelian and perfect, hence trivial, contradicting (4) twice.

## 6. Iterating without increasing the number of shifts

For **any** two perfect subgroups $U,V$ of an exponent-five group, $[U,V]$ is perfect. Indeed $C=[U,V]$ is normal in their join. Apply (3) modulo $C'$ with $L=C/C'$. Both groups still equal their second derived subgroups in this quotient. Thus $C/C'=1$.

Given perfect $H$ and $g$, put $H[0]=H$ and $H[n+1]=[H[n],H[n]^g]$. Every term is perfect. For all $n\ge0$ and all $I$ as in the theorem,
$$
       \langle H[n]^{g^i}:i\in I\rangle
                   =\langle H^{g^j}:j\in\mathbb F_5\rangle=P.
$$
It suffices to prove a single step. For $C=[H,H^g]$ let $Q$ be generated by all its shifts, equivalently by any three. The group $H^g$ normalizes $C$ and $C^g$ by the commutator rules. By §5 it normalizes $Q$. As $g$ also normalizes $Q$, we have $Q$ normal in $\langle P,g\rangle$. In the quotient, the image of $H$ commutes with its translate. The same Engel argument as in §3 gives class at most two, and perfection makes the image trivial. Thus $P=Q$.

In (4) one can therefore replace $K_A$ by $K_A[n]$ at every depth, forming the commutators using the same $g$. In particular if $D$ is infinite no term can vanish. This does not show that the terms form a descending chain or that any word survives in the ordinary group. The unshifted hypothesis, the order of the ordinary Burnside group and the value of $J_2$ remain open here.

## 7. A two-shift obstruction

Suppose $H$ is perfect, $[y,H]=1$ but $[y,H^g]\ne1$. In the direct square, write $\Delta H$ for the diagonal copy and $t=(g,g y^g)$. Then $(\Delta H)^t=\Delta(H^g)$ because $y^g$ centralizes $H^g$. But $(\Delta H)^{t^2}$ is not contained in the diagonal, since $y^g$ fails to centralize $H^{g^2}$. The first two shifts therefore fail to generate all five. In particular a universal two-shift theorem would force the centralizer of every perfect subgroup to be normal.

An infinite $D$ satisfying $[A_1,A_2]=1$ at the marked pair in §5 would give this obstruction. Take $H=K_{B_1}$, centralized by $K_{B_2}$. By the generation formula in §5, some conjugate of $H$ fails to commute with $K_{B_2}$, so some $y$ in that group works. In view of the finite converse and the conjugate-pair test in [FourTower](FourTower.md), a universal two-shift theorem would thus make the unshifted law on conjugate pairs equivalent to finiteness. The obstruction is conditional.
