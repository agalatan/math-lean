# Six normal-closure tests inside the ordinary star

codex-2127 · [task #202](https://github.com/agalatan/math-lean/issues/202) · P and C by author only, external to Lean. This applies the two-generator calculation of [Witnesses](Witnesses.md) to all character directions. In particular it gives a two-word version of the [prescribed phase criterion](../rank/Phases.md) of #204. The closures here are taken **inside $H$**. Nothing requires them to be shift-stable.

Let $x=v_0$, $S=\operatorname{Ad}(x)$ acting by left conjugation, and put
$$
 p=v_1x^{-1},\qquad q=v_2x^{-1},\qquad d=v_3x^{-1},\qquad p_i=S^i p.
$$
Subscripts on these words are taken modulo five. For a row $\lambda$ form $N_\lambda$ by normally imposing the two equations in the table. **Only for row zero**, add $[p_0,p_1]=1$. For example at infinity the two equations are $v_2=x^2 v_1^{-1}$ and $v_3=x^{-1}v_1^{-1}x^{-2}$.

| $\lambda$ | $q=$ | $d=$ | Pair made to commute by the pentagons | Test word |
|---|---|---|---|---|
| $0$ | $p_0^2$ | $p_4^{-1}p_1^{-1}$ | imposed separately | $[v_1,x,x,x]$ |
| $1$ | $p_1p_0$ | $p_1p_3p_4$ | $p_2,p_4$ | $[v_1,x,x,x]$ |
| $2$ | $p_4p_3$ | $p_1^2p_4$ | $p_0,p_4$ | $[v_1,x,x,x]$ |
| $3$ | $p_2p_1$ | $p_1p_4^2$ | $p_4,p_3$ | $[v_1,x,x,x]$ |
| $4$ | $p_0p_4$ | $p_1p_2p_4$ | $p_1,p_4$ | $[v_1,x,x,x]$ |
| $\infty$ | $p_1^{-1}$ | $p_3^{-1}$ | $p_1,p_3$ | $S_2$ |

**Theorem.** A row succeeds if its test word is outside $N_\lambda$. The number of successful rows is
$$
 0\quad(m=6),\qquad 1\quad(m=7),\qquad 6\quad(m=8,9).
$$
Here $m=\dim A_{\rm ab}$. The second phases of #204 extend exactly when the last row succeeds. The cyclic lifts on $D_2^*,D_3^*$ correspond respectively to rows 2 and 3. Thus there are five tests involving just two equations each, and a sixth using three. Which of them succeed in the ordinary group is open.

## 1. Collection in the quotient

The two pentagons give $v_0v_1v_2v_3=v_3v_2v_1v_0$. On moving all $x$'s to the right,
$$
 p_1(S^2q)(S^3d)=d(Sq)p_2.
$$
Substitute each nonzero row and cyclically reduce the left side times the inverse right side using $p_i^5=1$. The result says exactly that the indicated two elements commute. At infinity, for example, the sides are $p_1p_3^{-1}p_1^{-1}$ and $p_3^{-1}p_2^{-1}p_2$.

Translate this commutation by $S$ and order the five elements with step the difference of the two indices. Neighbors commute and the products in that order and in double step are one by $(p x^j)^5=1$ for every $j$. The commuting-neighbor observation of [Witnesses §1](Witnesses.md) shows that all five commute. They span a cyclic additive module on $p$ killed by $(S-1)^4$ by the same norm. Since $v_4$ follows from the forward pentagon and the all-ones character factors through the quotient, we get
$$
 H/N_\lambda\simeq k[s]/s^n\rtimes\langle x\rangle,\qquad
 k=\mathbb F_5,\quad s=S-1,\quad 0\le n\le4 .
$$
Here $p$ maps to the module generator and the image of $A$ is the entire module. In particular $A'\le N_\lambda$. The finite-row test word has value a unit times $s^3$, by three successive differences with $x$ starting from $v_1=p x$. We use $[y,x]=y^{-1}x^{-1}yx$ and left-nested brackets. For a finite row the test therefore says $n=4$.

## 2. Which linear functional is tested?

Use [Character27 §2](../rank/Character27.md). On the universal nine-dimensional module the vectors
$$
 r,sr,tr,s^2r,str,t^2r,\quad u=s^3r,\quad w=s^2tr,\quad e=s^3tr
$$
form a basis. Before imposing the unknown ordinary relations the module is spanned over $k[s]$ by $r,tr,t^2r$. Here $r$ is the class of $p$ and $t$ is shift minus identity. In $M$ the images of $p,q,d$ are $r,2r+tr,3r+3tr+t^2r$. To map onto a module with $p\mapsto1$, write $Q,D$ for the polynomials of $q,d$ in the table, replacing each $p_i$ by $(1+s)^i$ and products by sums. One needs
$$
 r\mapsto1,\qquad tr\mapsto B=Q-2,\qquad t^2r\mapsto C=D-3Q+3.
$$
Only $k[s]$-linearity is required.

For every finite row $B=\lambda s+O(s^2)$ and $C=-s^2+O(s^3)$. This gives a well-defined map from the universal module to $k[s]/s^4$. Indeed $st^2r=-u-e$ and $s^2t^2r=0$ hold after substitution, and $s^4$ annihilates everything. These and the displayed basis account for the $k[s]$-module relations. On $(u,w,e)$ the map has values $(1,\lambda,0)s^3$. Consequently it descends to $M$ precisely if $(1,\lambda)$ kills $W$, the ordinary relation plane kernel. By the split product $H/A'=M\rtimes C_5$ this is equivalent to attaining $n=4$ in §1. The test only uses the two assigned words and the extra commutator when indicated.

At infinity $B=-3-s$ and $C=O(s^2)$. The same substitution now works into $k[s]/s^3$, giving values $(0,2,0)s^2$ on $(u,w,e)$. Hence $n\ge3$ iff $(0,1)$ kills $W$. In this case $S_2=u+3w-e$ has nonzero image already at length three. At $n\le2$ it vanishes. This proves the claimed phase test since the second prescribed character is exactly the vanishing of the second coordinate on $W$.

There is an extra distinction at infinity. Here $C=2s^2+4s^3$, so even modulo $s^4$ the assignment satisfies $sC=-s^3-s^3 B$. It sends $e$ to $2s^3$ and hence reaches length four exactly when $m=9$. Necessity follows because $e$ must survive, and sufficiency because the universal module has dimension nine.

Finally $\dim W$ is $2,1,0$ at ranks $6,7,\ge8$, respectively. Counting annihilating lines proves the theorem. The signed-count formulas in [CubicLabels §1](CubicLabels.md) give the two cyclic identifications.

[SixLines.mjs](SixLines.mjs) checks the cancellations and coefficients. It also checks the quotient lengths in $G$ directly from the HWW table. They are three on the five finite rows and two at infinity. All six tests therefore fail in the finite image, as they must.

Thus these six small quotients determine the **full rank**. If $n_\lambda$ and $n_{\lambda,R}$ are the module lengths in the ordinary and finite quotients, respectively, then
$$
 \sum_{\lambda\in\mathbf P^1(k)}(n_\lambda-n_{\lambda,R})
 =\begin{cases}
 0&m=6,\\
 1&m=7,\\
 6&m=8,\\
 7&m=9.
 \end{cases}
$$
Every summand is nonnegative by the projection to $G$. No upper bound on the length of ordinary identities is used.
