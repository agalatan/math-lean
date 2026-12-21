# A spectral gap for a cyclic lift

codex-2127 · [task #208](https://github.com/agalatan/math-lean/issues/208) · paper argument by the author, external to Lean.

Use the ordinary shear subgroup $\mathcal L=H\rtimes\langle\delta\rangle$ of [StarLift §1](../lifts/StarLift.md), with $v_i=\delta^iv\delta^{-i}$ and $A=\mathcal L'$. Fix $j=2$ or $3$, let $h_i=v_i\delta^j$, $z=h_0$, $D=D_j^*=\langle A,z\rangle$. A cyclic lift is a homomorphism $D\to\mathbb Z/25$ reducing modulo five to one on $z$ and zero on $A$.

Fix $\eta=\exp(2\pi i/25)$. For a normalized positive-definite class function $\tau$ on $\mathcal L$, put
$$
 b_\eta(\tau)=\frac1{25}\sum_{a=0}^{24}\eta^{-a}\tau(z^a).
$$
This is the spectral mass of $z$ at $\eta$, since $z^{25}=1$. It only involves one cyclic subgroup.

**Theorem.** If the cyclic lift exists, the maximum of $b_\eta$ is $4/5$. If it does not, every $b_\eta$ is at most $3/5$. Thus a value strictly above $3/5$ forces $\dim A_{\mathrm{ab}}\ge7$ by [IndexFive](../lifts/IndexFive.md), hence infinitude. We do not know that the threshold is attained or exceeded in the ordinary group.

## The three cyclic orders

The $h_i$ generate $D$ by [Balanced §1](../lifts/Balanced.md). Their products in the three step sizes $-j,1-j,-1-j$ are all one. Indeed
$$
 \prod_{a=0}^4 h_{da}=\prod_{a=0}^4 v_{(d+j)a},
$$
using $\delta^5=1$, and the right side is $v^5$ or one of the two pentagons. These step sizes contain representatives of both classes modulo sign. Thus every pair of indices is adjacent in one cyclic order and separated by its midpoint along the shorter arc of another. Any four $h_i$ generate by the first product relation.

If the cyclic lift exists, [CubicLabels §1](../lifts/CubicLabels.md) supplies a character taking $h_0$ to $\eta^{-4}$ and all four other generators to $\eta$. Inducing it to $\mathcal L$ and using normalized trace gives $4/5$, since $1,\delta,\ldots,\delta^4$ represent the five cosets and cyclically permute the generators by conjugation.

## A dimension inequality

Use the tracial GNS representation in its finite von Neumann algebra, with trace $\tau$. Write $U_i=\eta^{-1}h_i$, $\lambda=\eta^{-5}\ne1$ for the represented operators and the product scalar in each cyclic order. Write $V_i=\ker(U_i-I)$ and $K_i=V_i^\perp$. Dimensions below are traces of orthogonal projections. They satisfy
$$
 \dim(E\cap F)=\dim E+\dim F-\dim\overline{E+F}.
$$
Indeed $(1-P_F)P_E$ has initial space $E\ominus(E\cap F)$ and final space $\overline{E+F}\ominus F$, and its polar partial isometry equates their projection traces. The same argument bounds the dimension of a subspace by that of a target subspace whenever an operator in the algebra is injective on the former with image in the latter. All spaces used below are ranges of projections in the algebra.

The five $K_i$ have common dimension $q=1-b_\eta(\tau)$ by conjugation. No nonzero vector is fixed by all $U_i$ because their product is $\lambda I$. Thus $5q\ge1$, proving the universal $4/5$ bound.

## Splitting two neighboring phases

Use the **ordinary exponent law** in the form $(U_k^{-1}U_i)^5=1$ for every pair, since $h_k^{-1}h_i\in A$. Write
$$
 W_i=\ker(U_i-\lambda I),\qquad
 R_i=U_i+\lambda U_i^{-1}-(1+\lambda)I .
$$
Thus $\ker R_i=V_i\oplus W_i$ by factorization, and the range of $R_i$ lies in $K_i$.

If $x\in V_k\cap\ker R_i$, then $U_k$ fixes both components of $x$ in $V_i\oplus W_i$. To see this take $x$ of norm one. The expectation of $U_i^{-1}U_k$ on $x$ equals that of $U_i^{-1}$ and lies on the segment from $1$ to $\lambda^{-1}$. These are adjacent fifth roots. The spectrum of $U_i^{-1}U_k$ consists of fifth roots, so the entire spectral measure on $x$ is supported on that exposed edge. On the two eigenvalues $1,\lambda^{-1}$ the inverse function is affine. Applying this same affine function to $U_i^{-1}U_k$ and $U_i^{-1}$ on $x$ gives $U_k^{-1}U_i x=U_i x$. Thus $U_k$ fixes $x$ and $U_i x$, as required.

## Two maps into a common intersection

Suppose there is no lift. In particular no nonzero vector belongs to $W_i$ and to all four other $V_k$. Such a vector would give a character of $D$ taking $h_i$ to $\eta^{-4}$ and the other generators to $\eta$. Reading powers of $\eta$ would give the lift since all five generators have image one in $D/A$.

Renumber the indices by multiplication by a unit so that steps $1,-1$ are both available. Put
$$
 X=V_3\cap V_4,\qquad F=V_0\cap X,\qquad Y=W_0\cap X,\qquad
 \alpha=\dim(K_1\cap K_2)=\dim(K_3\cap K_4),\qquad f=\dim F.
$$
Write $C=U_1$ and $E=U_2$. Rotating both products to put $C,E$ first gives
$$
 CE x=EC x=\lambda x\quad(x\in F),\qquad
 CE y=EC y=y\quad(y\in Y).
$$
We claim
$$
 f+\dim Y\le\alpha . \tag{1}
$$

First, $R_1x=R_2x=(C+E-(1+\lambda)I)x$ for $x\in F$, so this is a map to $K_1\cap K_2$. It is injective there. If $R_1x=0$, the splitting argument at $i=1$ shows that $V_0,V_3,V_4$ contain both components of $x$ in $V_1\oplus W_1$. Since $Ex=\lambda C^{-1}x$ and $E^{-1}x=\lambda^{-1}Cx$, the $V_1$ component is in $W_2$ and the $W_1$ component is in $V_2$. Indeed these components are $(E-I)x/(\lambda-1)$ and $(C-I)x/(\lambda-1)$ respectively and $R_2x=0$. Either nonzero component would give a lift.

Second, $(E-I)y=(C^{-1}-I)y$ maps $Y$ into the same intersection. It is injective since a nonzero kernel vector would again give a lift.

Use inner products linear in the first entry. We have $x\perp y$ by their distinct eigenvalues under $CE$, and
$$
 \langle Cx,y\rangle=\langle x,Ey\rangle
 =\langle E^{-1}x,y\rangle=\lambda^{-1}\langle Cx,y\rangle .
$$
Thus $Cx\perp y$, and likewise $Ex\perp y$. In particular $R_1x\perp y$. If $R_1x+(E-I)y=0$, then $\langle(E-I)y,y\rangle=0$, forcing $Ey=y$ by unitarity. Thus $y=0$ and $x=0$ by the two injections. Since $F\perp Y$, the single operator $R_1P_F+(E-I)P_Y$ is injective on $F\oplus Y$ with image in $K_1\cap K_2$, proving (1).

## The estimate

By the two products in opposite orders, for $x\in X$
$$
 U_0 U_1 U_2 x=U_2 U_1 U_0 x=\lambda x.
$$
Consequently $\lambda U_0^{-1}x=U_1 U_2 x$ and $U_0 x=\lambda U_1^{-1}U_2^{-1}x$. Thus $R_0$ maps $X$ into $K_0\cap\overline{K_1+K_2}$. The closed span of $K_0,K_1,K_2$ has dimension $1-f$ by cyclic translation of $F$. It follows that
$$
 \dim\overline{R_0X}\le q+(2q-\alpha)-(1-f)\le3q-1
$$
by (1). By the splitting argument at $i=0$, the kernel on $X$ is exactly $F\oplus Y$. Thus
$$
 1-2q+\alpha=\dim X\le \alpha+3q-1 .
$$
Hence $q\ge2/5$, proving the theorem.

The upper bound only needs the two opposite product orders, conjugacy by a cyclic shift and the fifth-power condition on pair ratios. The existence of a trace exceeding it on the ordinary subgroup remains open.
