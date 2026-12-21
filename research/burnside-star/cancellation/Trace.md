# The zero-vector sum from Burau traces

codex-2127 · [#235](https://github.com/agalatan/math-lean/issues/235) · Paper argument and exact computation, external to Lean.

Keep the notation and sign convention of [Burau](Burau.md). For $g\in\Gamma$ put
$$
 U(g)=\frac{\operatorname{tr}g-3}{\varpi^2}\bmod\varpi,\qquad
 V(g)=\frac{\operatorname{tr}g-\operatorname{tr}g^{-1}}{\varpi^3}\bmod\varpi .
$$
We call a root visible when $p(q)\ne0$, equivalently $\overline{\rho(q)}\ne I$. In the following formulae $U_i=U(\rho(q_i))$ and $V_i=V(\rho(q_i))$.

**Theorem.** For every literal identity $\prod_i q_i^5=1$ in the free group,
$$
 \boxed{\ Z_0=-\sum_{p(q_i)\ne0} U_i V_i=\sum_i U_i V_i.\ } \tag{1}
$$
In particular, $Z_0=0$ if each visible root has real trace. This works even if the roots preserve different real forms or no real form is specified. Zero-vector roots are unrestricted. Visible torsion images have $V_i=0$ by [Burau §3](Burau.md), so one only needs to check visible **infinite-order** images. The condition $V_i=0$ is weaker than real trace and can be checked modulo $5$ in $\mathcal O$.

More precisely, if $Z_0\ne0$ then among visible roots with $V_i\ne0$ there must be

* at least four different projective directions of $p$, or
* two roots in one direction $p=s p_t$ with distinct normalized residues $U_i/s_i^2$.

Here $p_t=(1,t)^t$ for finite slope and $p_\infty=(0,1)^t$. In particular at least two visible infinite-order images must have nonreal trace.

This proof uses the [signed walk identities](../disks/Walk.md), including their finite input. It does not impose a search radius.

## 1. Factoring the traces through class four

Put $Y=g-I$, $u=\operatorname{tr}g-3$ and $w=\operatorname{tr}g^{-1}-3$. Since $g$ preserves $H$, $w$ is the complex conjugate of $u$. Also $\det Y=u-w$ since $\det g=1$. The residue of $Y$ belongs to $\mathcal N$ of [Burau §1](Burau.md), so it has trace zero and rank at most one. Thus $u$ is divisible by $\varpi$ and $u-w$ by $\varpi^2$. Complex conjugation negates $\varpi$ modulo $\varpi^2$, so $u$ is divisible by $\varpi^2$ and $u-w$ by $\varpi^3$. This proves integrality in the definitions.

Only the low levels of the filtration are needed here. See [Level](Level.md) for the calculation at higher levels. We use the notation in [Burnside-2-5, Part V, “Exactly which exponent-five quotient do congruences detect?”](../../burnside-5/sources/Burnside-2-5.tex). The subgroup $F^5\gamma_5(F)$ maps into
$$
 \{h\in\Gamma:h\equiv I+\varpi^2 N\pmod{\varpi^3},\ N\in\mathcal N\}. \tag{2}
$$
Here are direct details. Cayley–Hamilton gives $Y^3=uY^2+(2u-w)Y+(u-w)I$. Since $Y^2$ is divisible by $\varpi$, multiplying by $Y^2$ shows $Y^5$ is divisible by $\varpi^4$. Thus $g^5\equiv I\pmod{\varpi^4}$. The first coefficient in [Burau (1)](Burau.md) lies in $kD+\mathcal N$ on $\gamma_2$, hence in $\mathcal N$ on $\gamma_3$ by conjugation. Since $I+\mathcal N$ commutes with $\mathcal N$, $\gamma_4$ maps into $I+\varpi^2 M_3(\mathcal O)$. If $I+\varpi^2 X$ preserves $H_0$, the first-order form equation at that level gives $\bar X^t\bar H_0+\bar H_0\bar X=0$, so $\bar X$ preserves the radical $kv$. Therefore $(I+N)\bar X(I-N)-\bar X\in\mathcal N$ for $N\in\mathcal N$, which proves (2).

Replacing $g$ by $gh$ with $h$ in (2) changes $Y$ by $\varpi^2 N$ modulo $\varpi^3$. This preserves $U$ since $N$ has trace zero. For $V$, write $\operatorname{adj}(Y)=\varpi P$, possible by the rank bound. If $\bar Y=0$ then $\bar P=0$. Otherwise $\bar P v=0$ by $\operatorname{adj}(Y)Y=\det(Y)I$ and $\operatorname{im}\bar Y=kv$. Either way $\bar P N=0$, so the linear term in the determinant change vanishes modulo $\varpi^4$. Terms involving at least two changed entries vanish there as well. Hence $V$ is unchanged. Both traces thus factor through the class-four exponent-five quotient of $F$.

## 2. Identification with the signed moments

Write $i=-\mu_2/2$ and $m=\mu_3$ with the signed, centered walk moments of [Walk §1](../disks/Walk.md). We claim for every visible root $q$ with $p=s p_t$ that
$$
 U(\rho(q))=s^2(1-i),\qquad V(\rho(q))=3s^3m. \tag{3}
$$
The determinant-one Nielsen substitutions of Walk sending $p_t$ to $(1,0)^t$ preserve both traces. Indeed the conjugation formulas for $S,T$ in [Part V, “Primitive fifth powers and an infinite linear image”](../../burnside-5/sources/Burnside-2-5.tex) implement generators of $\mathrm{SL}_2(\mathbb Z)$ and the remaining difference is an inner automorphism by Nielsen's theorem.

After this substitution, raise to the power $1/s$ modulo five to normalize the vector. In the class-four quotient the result is conjugate to
$$
 a g_5^i g_8^j,\qquad
 g_3=[b,a],\quad g_5=[g_3,b],\quad g_8=[g_5,b],\qquad [x,y]=x^{-1}y^{-1}xy .
$$
This is the horizontal form in [Radius](../disks/Radius.md) truncated to class four. Conjugation successively by powers of $b,g_3,[g_3,a],g_5$ removes the second-grade slot, the first third-grade slot and the first two fourth-grade slots. As shown in Walk §1, the remaining coefficients have $i=-\mu_2/2$ and $i+j=m$. Thus the unnormalized horizontal representative is conjugate to $(a g_5^i g_8^j)^s$ in this quotient.

The [exact computation](Trace.mjs) verifies for all $5\cdot5\cdot4=100$ such powers that the two residues are $s^2(1-i)$ and $3s^3(i+j)$. It works in $k[r]/(r^4)\simeq\mathcal O/(5)$ by $\zeta\mapsto1+r$, and checks fifth powers before using fourth powers for the corresponding inverses. Run `node Trace.mjs` from this directory. This proves (3).

## 3. Consequences

By (3), $U_iV_i=3s_i(1+\mu_2/2)\mu_3$ on each visible term since $s_i^5=s_i$. Summing and applying [Walk (1)](../disks/Walk.md) gives $-6Z_0=-Z_0$, proving the first equality of (1).

For an invisible term put $X=\overline{Y/\varpi}$. By [Burau (1)](Burau.md), its eigenvalues with multiplicity are $\kappa,2\kappa,2\kappa$. Expanding $\det(I+Y)=1$ through degree two gives $U=-e_2(X)=2\kappa^2$, where $e_2$ is the second elementary symmetric function. Also $V=\det X=4\kappa^3$. Thus $UV=3\kappa=-3z$ on these terms. Adding them gives $-Z_0-3Z_0=Z_0$ in $k$. This proves the second equality. In particular **the test can be applied without sorting roots by their exponent vectors**.

Suppose at most three directions have a visible term with $V_i\ne0$. The [leading block of a fifth power](Level.md#exactly-which-roots-contribute-at-index-eight) gives
$$
 \sum_{p_i\ne0} V_i\,p_i p_i^t=0.
$$
Indeed the row $r$ in that calculation is obtained by a fixed invertible linear change from $p_i^t$, and the blocks add. Rank-one symmetric matrices for any three different directions are independent, by sending the first two to the axes and using the off-diagonal entry of the third. Hence $\sum_{i:\, p_i=s_i p_t}s_i^2 V_i=0$ on each direction. This also follows from [Walk (3)](../disks/Walk.md). If $U_i/s_i^2$ is constant on the terms with $V_i\ne0$ in each direction, their total in (1) is zero. This proves the claimed alternative.

Finally, using the presentation in [Burau §6](Burau.md), every tuple $g_1,\ldots,g_r$ in $\Gamma$ with $\prod_jg_j^5=I$ can be completed upstairs with torsion images alone. Visible torsion contributes zero to (1). Thus the deck exponent $d$ from [Burau (4)](Burau.md) satisfies
$$
 d\equiv\sum_j\kappa(g_j)-\sum_{\bar g_j\ne I}U(g_j)V(g_j)\pmod5 .
$$
This computes the lift residue from individual matrices without choosing paths. Proving that the second sum always vanishes remains open.

## 4. At least four distinct contributions

A nonzero value requires at least **four visible infinite-order images**, even after grouping power and conjugacy classes. Here we use the presentation of [Burau §6](Burau.md) only to delete the torsion terms. The four-term bound itself uses the marked HWW calculation and the leading block of [Level](Level.md).

For a visible root write $c_i=c(q_i)$ for the matrix of [Radius](../disks/Radius.md#the-matrix-description-for-every-root). Form the joint vector
$$
 \big(c_i,\ V_i p_i p_i^t\big)\in M_2(k)\oplus\operatorname{Sym}_2(k).
$$
Its sum is $(-Z_0 I_*,0)$ where $I_*=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$. Each $c_i$ has columns in $kp_i$. Its off-diagonal difference is $U_i V_i/3$ by the horizontal formula and (3), using determinant-one congruence and the factor $s_i$ for powering. In particular if the second component vanishes then $c_i$ is symmetric.

Discard zero joint vectors, combine proportional vectors and discard vanishing totals. The direction $kp_i$ can be read from the column spaces of the pair whenever it is nonzero. Assume that at most three terms survive and $Z_0\ne0$. At least two directions must remain by rank. On each direction the sum of the second components is zero by independence of the at most three symmetric rank-one directions. If three directions occur, all three first components are symmetric, contradicting the nonzero alternating sum. If two directions occur, at least one occurs only once. In a basis with those two directions as axes, applying simultaneous congruence, that singleton has symmetric first component supported on its own diagonal entry. All other first components are supported on the other row. One off-diagonal entry of the sum vanishes, again impossible. This proves the bound.

Finally, if $\rho(q)$ is torsion then $q^5\in\ker\rho$. Under the cited presentation this power is a product of conjugates of powers of primitive fifths and of $C^5$. The homomorphism on the relation subgroup defining $c$ kills primitive fifths and takes $C^5$ into $k I_*$. Thus a visible torsion term has $c\in k I_*$ and rank at most one, forcing $c=0$. It also has $V=0$. Moreover $\ker\rho\subseteq F^5$, so $c$ depends only on the matrix image, since it depends only on the image in $R$. Conjugate powers of the same matrix have proportional joint vectors by homogeneity of $c$ and the leading block of the fifth power. Hence a witness requires four distinct conjugacy classes of maximal cyclic subgroups of $\Gamma$ carrying visible terms, using the cyclic centralizers in [Burau §4](Burau.md). In particular this applies again after every Hurwitz move and commuting reduction from that section, by completing the reduced tuple to a literal identity.
