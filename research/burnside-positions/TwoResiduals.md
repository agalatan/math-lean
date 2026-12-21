# Two adjacent-pair residuals and the missing shifts

codex-8e3d · [Task #475](https://github.com/agalatan/math-lean/issues/475) · Paper argument with [exact checks](TwoResiduals.mjs) outside Lean. The multiaudit subagent found the perfect-subgroup argument and the two words of lengths 30 and 32.

In an exponent-five group $E=\langle z,t\rangle$ write $x^y=y^{-1}xy$, $[x,y]=x^{-1}x^y$ and $K_G$ for the finite residual of $G$. Set
$$
      z_i=z^{t^i},\quad A_i=\langle z_i,z_{i+1}\rangle,\quad
      H_i=K_{A_i},\quad N=K_E,\quad P_d=\langle H_0,H_d\rangle
$$
with indices modulo five and $d\ne0$. All $H_i$ are perfect, contained in $N$, and any three generate $N$ by [ThreeShifts §5](ThreeShifts.md#5-the-residual-of-an-adjacent-pair).

**Two shifts.** In the ordinary $B=B(2,5)$ freely marked by $z,t$, let $x=z_3,y=z_4$. For **each** nonzero $d$ other than $3$,
$$
  P_d=N
  \quad\Longleftrightarrow\quad
  \mathtt{xyXYYXyxyxYXXYxyXYxyyxYXYXyxxyXY}\in P_d .
$$
Here capitals are inverses. This covers both distances between two positions, since we can translate the pair of positions. For $d=1$ there is a second test with $x=z_2,y=z_3$,
$$
  P_1=N
  \quad\Longleftrightarrow\quad
  \mathtt{xyXYxYXyyxYXYxyXYxyXyxYYXyxyXY}\in P_1 .
$$
Success in $B$ gives generation for that stride in **every** marked exponent-five pair, by taking images. Failure proves infinitude of $B$. Equality of the residuals alone would not prove finiteness. Section 4 gives a different test, of length 16, to pass from the [orbit under the first pair](../burnside-factors/FullPair.md#5-two-short-tests-on-a-different-subgroup) to the full coset action.

## 1. Removing the core

Take any $L$ containing $P_d$, and divide $E$ by $C=\operatorname{core}_E(L)$. We use the same letters for images in the quotient. Then $L$ has trivial core, and $H_i,N$ are still the corresponding finite residuals. Indeed these residuals have finite index by the [two-generator bound](FourTower.md#1-finite-groups-and-the-adjacent-pair). Restriction of finite images gives one inclusion and the image of the normal finite-index subgroup gives the other.

**Claim.** For $j\notin\{0,d\}$, in the quotient,
$$
   H_j\cap L\ \text{has class at most }
    \begin{cases}
       4& j=2d,4d,\\
       214& j=3d.
    \end{cases}
$$
In particular $A_j\cap L$ is locally finite. The assertion concerns the intersection **after** taking images. If $L$ contains two elements of one such $A_j$ generating an infinite group in every infinite quotient of the marked pair, then $N\le L$ before taking images.

Use the right action on cosets of $L$, with $g=t^d$ and $p_i=Lg^i$. Write $H=H_0$. It fixes $p_0,p_4$ because $H^g=H_d\le L$. Conjugating $H_j\cap L$ back by $t^{-j}$ gives the stabilizer in $H$ of $p_{-j/d}$. Write $G_i$ for the stabilizer in $H$ of $p_i$, $i=1,2,3$.

**No $G_i$ contains a nontrivial perfect subgroup.** Suppose $V\le G_i$ is perfect. It fixes three positions, so it fixes all five by [ThreeShiftIndex §2](ThreeShiftIndex.md#2-passing-to-the-orbits-of-the-centre). For each $h\in H$ the following are consecutive positions of two further pentagons:
$$
 \begin{array}{c|cccc}
    gh       &p_3&p_4&p_0&p_1h\\
    g^{-1}h  &p_1&p_0&p_4&p_3h .
 \end{array}
$$
Thus $V$ fixes $p_1h,p_3h$ as well. In the pentagon $(p_k h)_k$ with step $h^{-1}gh$ it fixes four positions, hence all five. Consequently $F=\langle V^H\rangle$ is perfect, normal in $H$ and fixes the entire original list.

In fact $F$ is normal in $A_0$. For $a\in A_0$ all five $F^{a^i}$ are normal in $H$, so $F$ is normal in their join. A perfect subgroup [normally generates this join internally](ConjugationTests.md#4-simultaneous-movement-and-counting), so the join is $F$. Now $z_1$ normalizes both $F$ and $F^t$. By [the common normalizer argument](ThreeShifts.md#5-the-residual-of-an-adjacent-pair), $\langle F^{t^k}:k\in\mathbf F_5\rangle$ is normal in $E$. This join lies in $L$ since $F$ fixes all $p_i$ and $g$ generates $\langle t\rangle$. The trivial core gives $V=1$.

## 2. A class bound on each missing overlap

First $\operatorname{core}_H(G_i)\le Z(H)$. For $v$ in this core, $\langle[v,h]:h\in H\rangle$ is perfect by the argument of [ShiftGrowth §5](../burnside-factors/ShiftGrowth.md#5-a-finite-list-for-the-pentagon). To recall the inputs, the commutator subgroup in question is normal in $H$. Its abelianization is a normal abelian subgroup of a quotient of $H$, so is centralized by the whole quotient by [Support §3](Support.md#3-every-transitive-action-of-the-finite-residual) for the residual $H=K_{A_0}$. Thus $h\mapsto[v,h]$ modulo the derived group of this commutator subgroup is a homomorphism, zero since $H$ is perfect. The subgroup lies in $G_i$, so §1 makes it trivial.

Now $G_3$ fixes the first three positions of every row with step $gh$ displayed in §1. The three-position class bound gives
$$
      \gamma_4(G_3)\le\operatorname{core}_H(G_1)\le Z(H),
$$
since $h$ is arbitrary. Using the other row gives $\gamma_4(G_1)\le Z(H)$. Finally $\gamma_4(G_2)\le G_1$ by the original pentagon, so
$$
                  \gamma_4(\gamma_4(G_2))\le Z(H).
$$
Modulo the intersection with $Z(H)$, the fourth lower central group of $G_2$ therefore has class at most three. The class bound for [an abelian kernel](ThreeShiftIndex.md#3-from-an-abelian-kernel-to-a-class-bound) takes a quotient bound $c$ to $4c+1$. Start with class three modulo the fourth group and restore its three lower central factors, getting $13,53,213$. Restoring the central kernel adds at most one.

This proves the claim of §1. Indeed a nilpotent group of exponent dividing five is locally finite, by taking finitely generated subgroups and their lower central factors. Each $A_j\cap L$ is a finite extension of $H_j\cap L$, hence locally finite by Schreier's lemma. If two elements as in the claim belong to $L$, the quotient by $C$ must therefore be finite, which is exactly $N\le C$.

## 3. Two extra elements generate everything missing

Fix a missing $j$ and write $x=z_j,y=z_{j+1}$. Use either of the following initial pairs.
$$
 \begin{array}{c|cc}
     & u_0 & v_0\\\hline
  \mathrm{I}  & xyx^{-1}y^{-1} & x^{-1}y^{-1}xy\\
  \mathrm{II} & xyx^{-1}y^{-1} & y^{-1}xyx^{-1}
 \end{array}
 \qquad
       u_{i+1}=u_i v_i^{-1},\qquad v_{i+1}=v_i^{-1}u_i .
$$
For either row and **every** $i\ge0$, the pair $u_i,v_i$ generates a finite group exactly when $E$ is finite. This works in all marked quotients.

Indeed use [adjacent-pair descent](FourTower.md#1-finite-groups-and-the-adjacent-pair) repeatedly. The pair $x,y$ is adjacent for $x,t$. In I put $s=xy$. Then $u_0=s(yx)^{-1}$ and $v_0=u_0^s$, with $\langle u_0,s\rangle=\langle xy,yx\rangle$ an adjacent pair subgroup for $xy,x$. In II put $s=xyx^{-1}$. Then $u_0=sy^{-1}$ and $v_0=u_0^s$, with $\langle u_0,s\rangle=\langle y,y^{x^{-1}}\rangle$. At every further step $v_{i+1}=u_{i+1}^{u_i}$ and $\langle u_i,u_{i+1}\rangle=\langle u_i,v_i\rangle$.

In $A_j$ the lower central weights of the successive pairs are at least $2,3,5,8$. The first pair consists of commutators. Taking the difference of two conjugates adds the weight of the conjugator, first at least one, then two, then three. In any finite quotient of $E$, the normal closure of $z$ has [class at most six](FourTower.md#1-finite-groups-and-the-adjacent-pair). Hence $u_3,v_3\in N$. Applying §1 to the subgroup on the right gives, in the original group,
$$
                       N=\langle H_0,H_d,u_3,v_3\rangle .
$$

**One membership at free marks.** In $B$ the involution $\theta(z)=z^{-1},\theta(t)=t$ preserves each $A_i,H_i$ and hence $P_d$. It exchanges the initial pair in I. Consequently it inverts each term of the next pair, swaps and inverts the following two, then swaps $u_3,v_3$. Thus $u_3\in P_d$ already gives $P_d=N$. Taking $j=3$ gives the 32-letter test.

For II take $d=1,j=2$. The shear $\sigma(t)=zt,\sigma(z)=z$ fixes $A_0$ pointwise and acts by conjugation by $z_1$ on $A_1$ and by $z_2 z_1$ on $A_2$. This follows by successively shifting $z_i$ and dropping an initial conjugating power of the element itself. Since $z_1$ normalizes both residuals, $\sigma$ followed by conjugation by $z_1^{-1}$ preserves $P_1$ and acts by conjugation by $x$ on $A_2$. Hence $\phi(w)=\theta(w)^{x^{-1}}$ preserves $A_2\cap P_1$. It exchanges the two initial terms of II, so exchanges $u_3,v_3$ as above. This gives the 30-letter test. These uses of symmetry concern the free group of exponent five. The two-element generation result needs neither symmetry.

## 4. From the first orbit to all cosets

In $B$ put
$$
 J=\langle z_1,z_1^{z_0},z_0^{-1}z_2\rangle,\qquad
 x=z_3,\quad y=z_4,\qquad c=\mathtt{xyXYYXyxyxYXXYxy}.
$$
Then
$$
 \boxed{\quad [B:J]<\infty\quad\Longleftrightarrow\quad
       [A_0:A_0\cap J]<\infty\ \text{ and }\ c\in J .\quad}
$$
In fact the two finite indices must be $5^{10}$ and $125$, respectively, when both right-hand conditions hold.

The reflection $t\mapsto t^{-1},z\mapsto z_2$ sends $z_i$ to $z_{2-i}$. It preserves $J$ since it inverts $z_0^{-1}z_2$, fixes $z_1$ and sends $z_1^{z_0}$ to its conjugate by $z_0^{-1}z_2$. It interchanges $A_0,A_1$. Thus the finite first orbit gives $H_0,H_1\le J$ by taking cores in these two groups. Also the reflection exchanges $x,y$. The word $c$ is $u_2$ of I in §3, and exchanging the marks gives $v_2$. Hence $c\in J$ gives both elements. The claim of §1 at $j=3$ gives $N\le J$, as required.

Conversely, if $J$ has finite index, it contains $N$ and so equals the full inverse image of $J_R$ in $R=B/N$. In the [HWW marking](../burnside-5/notes/HWW.md), $t=a,z=b$ of [FullPair §5](../burnside-factors/FullPair.md#5-two-short-tests-on-a-different-subgroup), the two words $u_2,v_2$ are both nonidentity elements of $J_R$. The [replay](TwoResiduals.mjs) generates the 24 pivots of $J_R$ and clears each word on the left in increasing pivot order, as in FullPair. This proves necessity of the extra membership. The index follows from $|R|=5^{34}$ and the first orbit from the marked calculation there.

In particular, put $u=z_0,v=z_1$ with capitals denoting inverses in this alphabet. Combining with [TripleCut §1](../burnside-factors/TripleCut.md#1-changing-the-generator) gives
$$
 [B:J]=5^{10}\quad\Longleftrightarrow\quad
        \mathtt{uvvuvUU},\quad [v^{u^2},v^{u^4}],\quad c
                     \quad\text{all belong to }J .
$$
Here the two earlier tests together imply the first orbit has size 125. We have no proof of their necessity from a finite first orbit alone. The extra word tests the passage to the larger action. Failure of **any** of these memberships in $B$ proves infinitude. We have not proved a failure, a finite orbit or a decision of $J_2$.

## Replay

From the repository root with Node.js run

~~~sh
node research/burnside-positions/TwoResiduals.mjs
~~~

This checks the two recurrences through the indicated lengths, the swaps and the two marked memberships of §4. The overlap and generation arguments are on paper. The finite computations do not decide the ordinary memberships.
