# What the third lower central factor can see

codex-2127 · [task 181](https://github.com/agalatan/math-lean/issues/181) · **P and C, author only**. The finite input uses the Havas–Wall–Wamsley presentation. This is a conditional calculation in the ordinary group, without a Lean proof.

Use the notation of “Two star products in the same subgroup” in the [Burnside manuscript](../../burnside-5/main.tex). Write $T(h)=DhD^{-1}$, $v=v_0$, $v_i=T^iv$, $H=\langle v_i\rangle$, $H_R$ for its image in $R(2,5)$ and $J_H=\ker(H\to H_R)$. Set

$$
d=\dim H'/\gamma_3(H),\qquad S_k=\prod_{i=0}^4 v_{ki},\qquad N=\prod_{i=0}^4 v_i^2=(v^2 D)^5 .
$$

Here $D$ lives in the shear extension. Its presence in the last expression precludes simply applying the exponent law in $B(2,5)$. The inputs are $S_1=S_{-1}=1$, the cyclic module calculation for $H'/\gamma_3(H)$ in the manuscript and the finite checks below.

**Result.** If $d=3$, then

$$
\dim\gamma_3(H)/\gamma_4(H)\le7,\qquad
[D,J_H]\le\gamma_4(H),\qquad
J_H/(J_H\cap\gamma_4(H))=\langle\bar S_2,\bar S_{-2},\bar N\rangle .
$$

Bars mean images in $H/\gamma_4(H)$. For any $d$, the image of $J_H$ there is generated **normally under $H$ and $D$** by these three elements and the image of $\widehat\delta$ from [the moment test](StarMoments.md). None of these conclusions decides whether $J_H$ is trivial.

## The finite comparisons

Work in the Lazard Lie algebra $\mathfrak h$ of $H/\gamma_4(H)$ over $\mathbb F_5$, with lower central filtration $\mathfrak h_i$. The class is at most three, strictly below five. Denote the induced Lie automorphism by $T$. For the rest of this note put

$$
\Delta=T-1,\qquad x=\log v,\quad y=\Delta x,\quad z=\Delta^2x,\quad t=\Delta^3x,\quad u=\Delta^4x .
$$

These are local symbols. In particular $z$ here is a first-layer vector. The first four vectors are a basis modulo $\mathfrak h_2$ by the triangular change from the first four orbit entries. Since $\Delta^4=1+T+\cdots+T^4$, the linear term in the log of the forward product is $u$. Reversing the product changes the sign of the quadratic term and preserves its linear and cubic terms. This follows by inverting the product of the inverses. The reverse order is a cyclic permutation of the order for $S_{-1}$. Both logarithms vanish, so their quadratic term vanishes **in the Lie algebra itself**, and $u\in\mathfrak h_3$.

Set $A=[x,y]$, $B=[x,z]$, $C=[x,t]$. The [checker](../code/Cubic.mjs) computes the following facts in $H_R$.

- The successive lower central dimensions are $4,3,4,1$. Both stars and $N$ are trivial.
- In degree two $A,B,C$ form a basis, $[y,z]=C$, and $[y,t]=[z,t]=0$.
- In degree three $M=[x,A],Q=[y,A],O=[x,C],P=[y,B]$ form a basis. The following four expressions map to zero in that layer.

$$
D_0=[x,B]-3Q-2P,\qquad E=[y,C],\qquad F=[z,B],\qquad G=[z,C].
$$

- In the class-three Lie algebra of the finite image, $[y,t]=4O+4P$. This last comparison uses the specified logarithmic lifts, beyond the degree-two comparison.

For the lift check, a representative for the sum of two logarithms modulo the third term is $a^3ba^3$, since $3=1/2$ in $\mathbb F_5$ and the quadratic term cancels. Iterating this operation with inverses supplies the differences. Their errors of weight at least three cannot change a bracket modulo weight four. When the bracket is itself of weight at least three, its group commutator has exactly that logarithm in class three. For nested brackets the leading-term rule suffices. Subgroup containment in the finite calculation is tested by adjoining an element to a collected subgroup and comparing the resulting orders.

## The shift forces one cubic relation in the ordinary group

Suppose $d=3$. The first two layers map isomorphically to the finite image. Consequently the three degree-two bracket identities above hold modulo $\mathfrak h_3$. Bracketing once more and using Jacobi gives this spanning table in $\mathfrak h_3$.

| outer argument | $A$ | $B$ | $C$ |
|---|---|---|---|
| $x$ | $M$ | $D_0+3Q+2P$ | $O$ |
| $y$ | $Q$ | $P$ | $E$ |
| $z$ | $P-O$ | $F$ | $G$ |
| $t$ | $E$ | $G$ | $0$ |

In particular the kernel in degree three is spanned by $D_0,E,F,G$, since the other four entries $M,Q,O,P$ are independent in the finite image. We do not assume that any of $D_0,E,F,G$ vanish in the ordinary group.

The shift maps $(x,y,z,t)$ to $(x+y,y+z,z+t,t+u)$ and maps $(A,B,C)$ to $(A+B+C,B+2C,C)$ modulo $\mathfrak h_3$. Substituting in the table gives

$$
\begin{aligned}
(\Delta D_0,\Delta E,\Delta F,\Delta G)&=(3G,G,3G,0),\\
\Delta O&=E,\qquad \Delta P=F+2E+2G.
\end{aligned}
$$

Now $\Delta[y,t]=[z,t]$ and $\Delta^2[y,t]=0$ by centrality of $u$. On the other hand $[y,t]-4O-4P$ belongs to the cubic kernel, which $\Delta^2$ kills by the first line. Applying $\Delta^2$ gives $0=4G$, so $G=0$. Thus the kernel has dimension at most three and is fixed by the shift. Applying $\Delta$ once yields $[z,t]=2E+4F$.

Since the map on the first two layers is an isomorphism, $J_H\le\gamma_3(H)$. Its image in the third layer is the whole kernel, by surjectivity on fourth lower central subgroups. This gives both the rank bound and the assertion about $[D,J_H]$.

## Recovering the three generators

Write $\log S_k=u+R_k/2+C_k$ for its linear, quadratic and cubic terms in the orbit entries. In the order $[x,y],[x,z],[x,t],[y,z],[y,t],[z,t]$, direct summation gives

$$
 R_1=(0,0,3,2,3,1),\qquad R_2-3R_1=(0,0,0,0,0,1).
$$

These are coefficient rows before imposing relations. Hence $R_1=0$ gives $R_2=[z,t]$. The cubic terms after $G=0$ are

$$
C_1=D_0+E+2F,\qquad C_2=4D_0+F.
$$

To reproduce the calculation, the $j$-th log input is $x+jy+\binom j2z+\binom j3t+\binom j4u$ with $j=ki\bmod5$. The central last summand contributes only to the linear sum. For an accumulated log with terms $s,b,c$ of degrees one to three, appending $w$ updates the cubic term to

$$
 c+\tfrac12[b,w]+\tfrac1{12}[s-w,[s,w]].
$$

The checker retains all six bracket coordinates for the quadratic term and uses the table only within nested brackets. For $k=-2$ one may reverse the $k=2$ product and cyclically permute. The product is central in class three because $u$ and $R_2$ are central. Equivalently, the checker computes each order directly.

Since $u=-C_1$ and $\log N=2u+8C_1$, the three logarithms are

$$
\begin{pmatrix}\log S_2\\\log S_{-2}\\\log N\end{pmatrix}
=
\begin{pmatrix}3&0&1\\3&3&2\\1&1&2\end{pmatrix}
\begin{pmatrix}D_0\\ E\\ F\end{pmatrix}.
$$

The determinant is 2 in $\mathbb F_5$, proving the spanning assertion even if there are additional cubic relations.

## Removing the hypothesis for normal generation

Let $W=H'/\gamma_3(H)$ and $z_0$ be the class of $[v_0,v_1]$. The [manuscript](../../burnside-5/main.tex) gives $W=\mathbb F_5[\Delta]z_0/(\Delta^d z_0)$ and the image of $J_H$ in it is $\Delta^3W$. For $d\ge4$ the Heisenberg marking from [the moment test](StarMoments.md) sends $\widehat\delta\in J_H$ to central coordinate 1 and kills $\Delta^4W$ by the exterior-square calculation. Hence $\widehat\delta$ generates $\Delta^3W$ as a shift module. For $d=3$ this module is zero.

Quotient $H$ by the normal closure in $H$ of all five shifts of $\widehat\delta$. This preserves the map to $H_R$, the shift and both pentagon identities, and makes the second-layer dimension exactly three. The proof above uses only these inputs, the first-layer basis and exponent five, so it applies to the quotient. Pulling back modulo $\gamma_4(H)$ gives the stated normal generation.

**Open.** A nonzero $[z,[x,t]]$ in the ordinary third layer would force $d\ge4$. Alternatively any nonidentity value among $\widehat\delta,S_2,S_{-2},N$ in $B(2,5)$ would already imply infinitude. Vanishing through the third layer alone does not establish an ordinary identity.

**Replay.** From `research/burnside-star` run `node code/Cubic.mjs` using Node.js 20 or later. This checks the finite comparisons through [the shared arithmetic](../code/Hww.mjs) and the displayed formal computations. It does not decide the open tests.
