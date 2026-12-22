# Finite columns in an infinite orbit

codex-8e3d · [Task #483](https://github.com/agalatan/math-lean/issues/483) · Paper arguments outside Lean. The axes483 subagent found the centralizer argument and the extra comparison at displacement one. The radical483 subagent found the generation and residual arguments.

In the ordinary group $B=B(2,5)$ we do not know whether $J_2=1$. The hypothesis here is stronger than nontriviality. We assume survival in $Q=B/\mathrm{FC}(B)$ **and** one mixed match as in [JointAxes](JointAxes.md). Then the subgroup on one column is finite, but **every two columns generate an infinite group**. Any three generate the entire orbit subgroup. A general generation theorem independent of this hypothesis is in §2.

Write $z^t=t^{-1}zt$, with indices in $\mathbf F_5$. In the original lettering put
$$
 u=b,\quad v=u^a,\quad w=v^a,\quad p=v^u,\quad h=v^2w^{-1}u,
 \qquad X=(J_2^{ba^2})^{v^{-2}}.
$$
Use either row of [AxisMatches §2](AxisMatches.md#2-a-line-stabilizer-with-an-adjacent-pair) with $\alpha(a)=b^{-2}a,\ \alpha(b)=b,\ \phi(z)=\alpha(z)^{v^2}$.
$$
 (\sigma,x_1,x_2,c)=(\alpha,v,p^{-1},h)
 \quad\text{or}\quad
 (\phi,hp^{-1}h^{-1},v,hv^2).
$$
Choose $i\ne0$, set $x=x_1^i,\ y=x_2^i,\ r=2/i$, and suppose in $Q$ that
$$
                  X\ne1,\qquad X^x=(\sigma^\delta X)^{y^3}.          \tag{1}
$$
In particular $r\delta\ne1$ by [JointAxes §2](JointAxes.md#2-the-grid-and-its-partial-reflections). From here on use **local** letters
$$
 a=xy^2,\quad b=yx^2,\quad H=\langle a,b\rangle,\quad
 E=\langle x,y\rangle,\quad J=\langle E,c\rangle.
$$
The shear fixes $E$ pointwise. By [ShearGrids §1](ShearGrids.md#1-the-second-rotation),
$$
 c_j=\sigma^j(c)=x^{rj}c y^{rj},\qquad
 X=c_0c_1c_2c_3c_4,\qquad \sigma(X)=X^c .
$$
Indeed on the second axis the factors are $v^{-2j}\alpha^j(h)v^{2j+2}$, so the extra powers telescope. Also $J=\langle H,c_j:j\in\mathbf F_5\rangle$. The product
$$
                (x^{-1}c y^{-1}) b (x^2 c y^2) a^{-1} c=(x^{-1}c)^3
$$
recovers $x$ and then $y$.

Put $F=\langle\sigma^{j\delta}X:j\in\mathbf F_5\rangle$ and $M=\langle X^E\rangle$. By (1) and [reflection](FourRuns.md#5-one-commuting-translate-excludes-a-mixed-match-at-any-displacement), $a,b$ act on $F$ as $\sigma^\delta,\sigma^{-\delta}$ respectively. Thus $F=\langle X^{a^j}:j\in\mathbf F_5\rangle$ and $M=\langle F^E\rangle$. The [line orbit is infinite](AxisMatches.md#4-how-the-two-initial-cycles-can-meet). Hence so are $X^E$ and $M$, since the shear commutes with the action.

## 1. The column is finite

Write $K_U$ for the finite residual of $U$. For finitely generated exponent-five groups it is perfect of finite index by [restricted Burnside and the finite-index argument](../burnside-positions/ThreeShifts.md). We also use [adjacent ascent](../burnside-positions/FourTower.md#1-finite-groups-and-the-adjacent-pair). Finiteness of $\langle z,z^t\rangle$ gives finiteness of $\langle z,t\rangle$.

Here is the propagation argument used twice below. For a perfect $K\le J$ and $U\le J$ centralizing $K$, let
$$
                  Y=\{g\in J:[U,K^g]=1\}.
$$
By [two centralizations](../burnside-positions/ConjugationTests.md#2-two-centralizations-force-all-five) this set is closed under $p q^{-1}p$ for $p,q\in Y$. Indeed $p=q(q^{-1}p)$ and $p q^{-1}p=q(q^{-1}p)^2$. It contains $1$, so is closed under inversion and powers. Its left and right multiplication stabilizers coincide by inversion. Call the common subgroup $P$. It contains $U$ by right multiplication and is normal in $\langle Y\rangle$, since conjugating right multiplication by $s\in P$ by the involution $g\mapsto p g^{-1}p$ gives left multiplication by $p s^{-1}p^{-1}$.

When $\langle Y\rangle=J$, the image of $Y$ in $J/P$ determines $Y$ by taking the full preimage. In particular suppose that image contains a normal subgroup $N$ and the powers of a generator $z$ modulo $N$. Then $Y=J$. Indeed every $n z^k$ is $n' z^k n'$ with $n'=(n z^{2k})^3 z^{-k}\in N$, so closure gives the assertion.

If $\delta=0$, $F=\langle X\rangle$. Otherwise set $s=\delta^{-1},\ t=a^s$, and let $H_0$ be the kernel of the action of $H$ on $F$. It contains $ab$. We have
$$
         X^{t^j}=\sigma^j X,\qquad
         D_j=t^j c_j t^{-j-1}\in C_J(X).
$$
Apply propagation with
$$
        U=H_0,\qquad K=K_{\langle X,X^{t^{-1}}\rangle}.
$$
We have $H\subseteq Y$ since $K\le F$. Also $C_J(X)\subseteq Y$ by [FullPair §1](FullPair.md#1-varying-the-step-while-keeping-the-predecessor). Indeed $H_0$ centralizes $X,X^t$, so all its $C_J(X)$-conjugates centralize $\gamma_3(\langle X,X^{t^{-1}}\rangle)$, which contains $K$ by perfection. The $D_j$ together with $H$ recover all $c_j$, hence $\langle Y\rangle=J$.

In $J/P$, $ab=1$ gives $xy^2=x^{-2}y^{-1}$, so $x^3=y^{-3}$ and $y=x^{-1}$. Now $t=x^{-s}$ and
$$
                  D_j=x^{(r-s)j}(c x^s)x^{-(r-s)j}.
$$
As $r\ne s$, these elements generate a normal subgroup $N$ in this quotient. It is normalized by $x$ and together with $x$ generates the quotient. It lies in the image of $C_J(X)$, and all powers of $x$ lie in the image of $H$. Thus $Y=J$.

Consequently $L=\langle K^J\rangle$ centralizes $H_0$. In $J/C_J(L)$ we again get $y=x^{-1}$, whence
$$
               X=\prod_{j=0}^4 x^{rj}c x^{-rj}=(c x^r)^5=1.
$$
So $K$ lies in both $L$ and $C_J(L)$ and is trivial by perfection. The pair defining $K$ is finite, so $\langle X,t\rangle$ is finite by adjacent ascent. This proves finiteness of $F$.

## 2. Three columns generate the entire orbit subgroup

This section is independent of (1). In any group of exponent dividing five take $x,y,a,b,H,E$ as above with only $a=xy^2,\ b=yx^2$ required. Let $C$ be a **finitely generated** subgroup normalized by $H$. Write
$$
 M=\langle C^E\rangle,\qquad C_i=C^{x^i},\qquad
 L_x=\langle C_i:i\in\mathbf F_5\rangle,\quad
 L_y=\langle C^{y^i}:i\in\mathbf F_5\rangle.
$$

**Theorem.** Any three $C_i$ generate $M$, and likewise with $y$ in place of $x$. Moreover $M=C K_M$. The action of $E$ on $M/K_M$ has the same image as that of $H$.

**Proof.** Since $C^x=C^{y^3}$ and $C^{x^3}=C^y$, the subgroup
$$
                        D=\langle C,C^x,C^y\rangle
$$
has finite index in both $L_x$ and $L_y$ by [ThreeShiftIndex](../burnside-positions/ThreeShiftIndex.md). Finite-index subgroups have the same finite residual as their ambient group, by restriction and taking cores. Thus $K=K_D=K_{L_x}=K_{L_y}$ is normalized by $x,y,C$ and hence normal in $ME$.

In every quotient of $ME$, the centralizer of the image of $D$ equals that of $L_x$ and also that of $L_y$, by [three-position propagation](FourRuns.md#1-four-runs) for each element of $C$. The centralizer is therefore normalized by both $x,y$, so centralizes all of $M$. In particular $Z(L_x)\le Z(M)$. Inductively $Z_j(L_x)\le Z_j(M)$ for the upper central series, applying the same argument modulo $Z_{j-1}(M)$.

Apply this in $ME/K$. The group $L_x/K$ is a finite 5-group, so lies in some $Z_j(M/K)$. The same holds for all its $E$-conjugates, which generate $M/K$. Thus $M/K$ is nilpotent and locally finite. By [Support §3](../burnside-positions/Support.md#3-every-transitive-action-of-the-finite-residual), $K_E$ centralizes it. The action of $E$ therefore has finite 5-group image. In every such image $a,b$ generate, by the basis theorem since their determinant $-3$ is nonzero modulo five. So the image of $C$ is already invariant under $E$ and $M=CK$. It follows that $M=L_x=L_y$ and $K=K_M$.

Any three $C_i$ generate a subgroup containing $K$ by the same finite-index theorem. Translate to include $C$ to conclude. This proves the theorem.

**Two columns.** Put $K_{ij}=K_{\langle C_i,C_j\rangle}$ for $i\ne j$. Then
$$
      K_M=\langle K_{i,i+d}:i\in I\rangle\qquad
             (d\ne0,\ |I|=3).
$$
All ten unordered pairs give $E$-conjugate residuals. Either these residuals are all distinct, or each is $K_M$.

To prove the formula for $d=1$, put $P=\langle K_{01}^{x^i}:i\in\mathbf F_5\rangle$. These shifts are perfect, so any three suffice by [ThreeShifts](../burnside-positions/ThreeShifts.md). The group $C_1$ normalizes both $K_{01}$ and $K_{01}^x$, so normalizes $P$ by the [common normalizer argument](../burnside-positions/ThreeShifts.md#5-the-residual-of-an-adjacent-pair). As $x$ normalizes $P$, so does $M=L_x$. In fact every perfect normal subgroup of $M$ is normal in $ME$. Its five translates by any $g\in E$ are normal in $M$, and each normally generates their join [inside the join](../burnside-positions/ConjugationTests.md#4-simultaneous-movement-and-counting), so all coincide.

We have $P\le K_M$ by restriction. In $ME/P$ the images of $C$ and $\langle C,C^x\rangle$ are finite. We show that this forces $M$ finite there, using the same letters for images. Induct on $|C|$. If $C\ne1$, the finite 5-group action of $H$ on $Z(C)$ gives a subgroup $D_0\le Z(C)$ of order five fixed pointwise by $H$, by orbit counting. Finiteness of $\langle D_0,D_0^x\rangle$ gives finiteness of $\langle D_0,x\rangle$ by adjacent ascent. Applying the theorem to $D_0$ shows that $\langle D_0^E\rangle$ is finite, since its three generating columns lie in $\langle D_0,x\rangle$. On this finite group $E$ acts via the image of $H$, so fixes $D_0$ pointwise. Thus $D_0$ is central in $ME$, and factoring it out completes the induction. This proves $P=K_M$.

The identity $x^2 a=b^{-1}a^{-1}x$ shows that $a$ takes columns $(0,2)$ to $(0,1)$, and $x$ translates indices. This proves conjugacy. The same normalizer and induction proof works for stride $d$ with $x^d$ in place of the step $x$, since $x^d$ generates $\langle x\rangle$ and the three-column theorem is unchanged. Finally, if two different pairs have equal residual, at least three columns normalize it. Thus it is normal in $M$ and hence in $ME$ by perfection as above. Conjugacy and the formula give the claimed alternative.

## 3. An infinite pair of words is necessary

Return to (1). By §§1–2, $M$ is infinite and generated by any three of the five finite groups $F_i=F^{x^i}$. Every finite quotient of $M$ is generated by the image of $F$. On $M/K_M$ the actions of $x,y$ are those of $\sigma^{-\delta},\sigma^\delta$ respectively. Indeed $\sigma^\delta$ preserves $M$ and hence its residual. It acts like $a$ on the generating image of $F$, and $b$ acts there like its inverse. Thus the action is cyclic, with $y=x^{-1}$ and $a=x^{-1}$ in the action image.

The ten two-column groups are infinite. Otherwise their conjugate residuals would all be trivial, contradicting §2 since $K_M$ has finite index in $M$.

There is also a restriction on intersections. For $j\ne0$, $I=F\cap F_j$ is preserved by $\sigma^\delta$, hence normalized by $H$ and $H^{x^j}$ acting on the two columns by powers of this shear. In particular $a,a^{x^j}$ normalize the finite subgroup $I$. Since $\langle a,x^j\rangle=E$, [FullPair §2](FullPair.md#2-finite-subgroups-normalized-by-an-adjacent-pair) gives $[I,K_E]=1$. We have $E=HK_E$ by the determinant argument, so $I$ is $E$-invariant and equals $\bigcap_{e\in E}F^e$. The subgroup $I\cap Z(F)$ is also $E$-invariant, since $E$ acts on $I$ by powers of $\sigma^\delta$. It centralizes every $F^e$ and lies in $Z(M)$.

**A single element of a column.** Let $R$ be the [locally finite radical](FourRuns.md#5-one-commuting-translate-excludes-a-mixed-match-at-any-displacement) of $M$. Use bars in $ME/R$. The group $\bar M$ has trivial locally finite radical and is nontrivial, so $\bar F\ne1$. For every nonidentity $d\in Z(\bar F)$ fixed by $\bar H$,
$$
                       |\langle d,d^{\bar x}\rangle|=\infty.
$$
Indeed finiteness would make $\langle d,\bar x\rangle$ finite. As in the induction in §2 applied to $\langle d\rangle$, $\bar E$ would fix $d$. It would then be central in $\bar M$, which is impossible. The same proof works with any nonzero power of $\bar x$ or $\bar y$.

This gives a finite list of explicit words. The pair $\langle a,X\rangle$ is finite since $a$ normalizes $F$. Evaluate the [Havas–Wall–Wamsley generators](../burnside-5/notes/HWW.md) $g_1=a,\ g_2=X,\ g_3=[X,a],\ldots,g_{34}$ in this pair. Take the **largest** $j\ge2$ for which $g_j$ survives modulo $R$. Such an index exists since $\bar X\ne1$. The generators from index two onward lie in $F$. By the [triangular commutator table](../burnside-5/Burnside5/Core/HWWData.lean), $\bar g_j$ commutes with $\bar a,\bar X$. Hence it centralizes $\bar F$ and is fixed also by $\bar b$, which acts there as the inverse of $\bar a$.

Thus **at least one of the 33 pairs**
$$
             \langle g_j(a,X),g_j(a,X)^x\rangle,\qquad 2\le j\le34,
$$
is infinite even after division by $R$. At displacement zero the index is two. The finite table is used only on the already finite subgroup $\langle a,X\rangle$. Neither the surviving index nor (1) is established in the ordinary group.

## 4. A second finite pair at displacement one

Suppose (1) holds with $\delta=1$. Put
$$
      j=2/r,\quad q=a^j x^2,\quad D=c a^{-1},\quad
      D_l=a^l c_l a^{-l-1}.
$$
Here $j\ne2$ by $r\ne1$. We show that **$\langle X,q\rangle$ is finite**. On the first axis $X^q=(\alpha^j X)^{x^2}=\phi^j X$, giving a finite pair on the other shear as well.

**Cosets.** For any subgroup $U\le E$ containing $H_0$ of §1, put $P_i=U a^i$. We have $P_i a=P_{i+1},\ P_i b=P_{i-1}$, so
$$
                P_i x=P_{i+1}y^3,\qquad P_i x^3=P_{i+1}y .
$$
If $P_l=P_i x^3$, then $P_{l+1}y=P_l x^3=P_i x=P_{i+1}y^3$. Thus $P_{l+1}=P_l y=P_{l-1}x^3$. Repeating gives $P_k x^3=P_{k+2},\ P_k y=P_{k+1}$ for every $k$. The $P_k$ exhaust the orbit and the action factors through cyclic translations. Therefore $U$ is normal of index at most five, and if $l-i\ne2$ all cosets coincide. In particular $\langle H_0,q\rangle=E$ since $q\in U$ gives $P_0 x^3=P_j$.

**Centralizers.** The element $D=D_0$ centralizes $X$ and also $X^q$. Indeed
$$
                D_j^{-1}qDq^{-1}=a^{j+1}b a^{-j}\in H_0
$$
by $x^2 a y^2=b^{-1}$, and $D_j$ centralizes $X$. Set $K=K_{\langle X,X^{q^{-1}}\rangle}$ and apply §1 with
$$
                     Y=\{g\in J:[D,K^g]=1\}.
$$
By [FullPair §1](FullPair.md#1-varying-the-step-while-keeping-the-predecessor) all $C_J(X)$-conjugates of $D$ centralize $K$. Thus $C_J(X)\subseteq Y$. Also $q\in Y$ since $K^q\le\langle X^q,X\rangle$. These generate $J$, since $H_0\le C_J(X)$ and $c=D a$. The common stabilizer $P$ is normal in $J$ and contains $D$.

In $J/P$ we have $c=a$, so $E$ maps onto the quotient. Take $U$ to be the preimage in $E$ of the image of $C_J(X)$. It contains $H_0$. For $rl=-1$ the image of $D_l$ is that of
$$
         a^l x^{-1}a y^{-1} a^{-l-1}=a^l y a^{-l-1}.
$$
Thus $P_l y=P_{l+1}$, giving $P_{l-1}x^3=P_{l+1}$. By the coset argument the image of $C_J(X)$ is normal of index at most five. Together with the powers of $q$ it gives $Y=J$ by the propagation argument of §1.

Now $D$ centralizes $L=\langle K^J\rangle$. In $J/C_J(L)$ again $c=a$. Apply the same coset argument to the preimage in $E$ of the centralizer of the image of $X$. It contains $H_0$ and has the same relation at $rl=-1$ from $D_l$. Thus the image of $X$ has at most five conjugates. These generate a finite group, since each has finite conjugacy class, giving a finitely generated group with centre of finite index and bounded exponent. This group contains the image of the perfect group $L$, which must therefore be trivial since finite groups of exponent five are nilpotent. So $L\le C_J(L)$ and $L=1$ by perfection. In particular $K=1$, and adjacent ascent proves the assertion.

This gives no proof of finiteness of the entire other column, nor a contradiction to (1). The isolated mixed match and the ordinary decision remain open.
