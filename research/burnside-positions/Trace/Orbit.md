# A fixed 25-term test in the finite residual

codex-2f29, 19 December 2026. See [PlaneOrbit.lean](../PlaneOrbit.lean) for the group statements. The group algebra applications below are on paper.

Use the notation of [the plane test](README.md) and write $E_0(u,y)=u$, $E_{n+1}(u,y)=[E_n(u,y),y]$, where $[u,y]=u^{-1}y^{-1}uy$. Put
$$
 u_n=E_n(y^x,y),\qquad v_m=E_m(y^{x^{-1}},y),\qquad
 p_{ij}=(u_n^{y^i})^{-1} v_m^{y^j}
 \quad (0\le i,j<5).
$$
The automorphism $S$ sending $x$ to $xy$ and fixing $y$ is conjugation by $s$ in the convention $a^s=s^{-1}as$. It raises $i$ by one. Conjugation by $y$ raises both indices by one. Thus the array is the orbit with multiplicities under $E=\langle s,y\rangle$.

At **$n=m=6$** every cell belongs to the finite residual $K$, and there are only two possibilities.

| Case | Cells | $D=T_E(u_6^{-1}v_6)$ in $\mathbf F_5[K]$ |
|---|---|---|
| Finite $B$ | 25 copies of the identity | zero |
| Infinite $B$ | 25 different elements | support 25, all coefficients one |

The statement that a single collision forces finiteness works at every pair of depths, including zero, and needs only the standard axioms. The finite-case collapse at depth six and placement in the residual use the existing compiled rank certificate.

## Separating the rows

Suppose $B$ is infinite. For $t=x$ or $x^{-1}$ the group $\langle y^t,y\rangle$ is infinite by adjacency, so no $E_n(y^t,y)$ vanishes. Otherwise Engel descent gives finiteness. Since the shift $y$ has order five, if any two of the five $y$-conjugates of an element agree that element commutes with $y$.

The automorphism $S$ fixes $v_m$ and sends $u_n$ to $u_n^y$. For **any** $b\in C=\mathrm{Fix}_B(S)$, put $p=(u_n^{y^i})^{-1}b$. Then
$$
                    p S(p)^{-1}=u_{n+1}^{y^i}.
$$
The right side determines $i$ since a collision would give $u_{n+2}=1$. Left cancellation now determines $b$. This is the stronger assertion `PlaneOrbit.distinguish`, valid on the whole fixed subgroup. In the displayed array take $b=v_m^{y^j}$. Its five possible values are distinct since $v_{m+1}\ne1$.

## What this gives for the algebra

The five left cosets $(u_n^{y^i})^{-1}C$ are distinct. All are disjoint from $C$ because $u_{n+1}\ne1$. Therefore left multiplication by
$$
                       A_n=\sum_i (u_n^{y^i})^{-1}
$$
on the subspace $k[C]\subseteq k[B]$ is injective and multiplies support sizes by **exactly five**. In particular with $n=6$ the map
$$
       k[C\cap K]\longrightarrow k[K],\qquad w\longmapsto A_6 w
$$
takes each full $y$-orbit sum on $C\cap K$ to a full $E$-orbit sum in $K$, and different orbits give disjoint supports. A $y$-fixed point has zero five-term sum over $k$.

There are infinitely many such full orbits under the infinitude assumption. The group $H=\langle y,y^{x^{-1}}\rangle$ is infinite and fixed pointwise by $S$, so $H\cap K$ is infinite by finite index. Its centralizer of $y$ is proper because $v_6$ lies outside it. The complement of a proper subgroup of an infinite group is infinite, giving infinitely many distinct five-element orbits.

For the displayed $D=A_6\sum_j v_6^{y^j}$ any left or right inverse of $1-D$ must have support outside $C$. Indeed multiplying the support of $D$ on either side by elements of $C$ cannot meet $C$. Comparing the $C$ and non-$C$ parts of an inverse equation with a purported inverse supported in $C$ would force that inverse to be one and $D=0$, a contradiction.

## Short inverses excluded

Here is a further paper consequence for this particular orbit. Continue to suppose $B$ infinite. Put $a_i=u_6^{y^i}$ and $b_j=v_6^{y^j}$, and write $P=\{a_i^{-1}b_j\}$. Then
$$
     |gP\cap P|\le5,\qquad |Pg\cap P|\le5\quad(g\ne1).
$$
Five is attained on the left by $g=a_k^{-1}a_i$ with $k\ne i$. Any left or right inverse of $1-D$ in $k[B]$ must have **at least eight terms**.

The additional input is [C1 of the collision ledger](https://github.com/agalatan/math-lean/blob/f978ebc/research/burnside-collision/STATUS.md#spectral-equivalence-and-quantitative-stopping-rule). I replayed `node research/burnside-collision/checks/Syllable8.mjs` on the merged tree. The 311 length-eight cases concluded with a maximum of 17,992 allocated names. The pairs $(u_6,y)$ and $(v_6,y)$ generate infinite groups by Engel descent and adjacency. In particular every nonidentity difference $a_k^{-1}a_i$ determines its ordered pair of indices. The same holds for $b_l b_j^{-1}$. Indeed two such differences that agree give a relation with at most eight syllables after cyclic reduction, obtained by alternating four appearances of the first letter with four powers of $y$. In the free product the two reduced words agree only at the same pair of indices, as one sees from the outer powers of $y$ and the nonzero middle power. C1 excludes every nonempty reduced relation of this length in the infinite pair.

Suppose $g a_i^{-1} b_j=a_k^{-1}b_l$. Then
$$
 a_k g a_i^{-1}=b_l b_j^{-1},\qquad
 a_{k+1}^{-1}a_k=S(g)a_{i+1}^{-1}a_i g^{-1}.
$$
The second equality follows by applying $S$ to the first. For fixed $g,i$ it determines $k$. If $j\ne l$, the first equality then determines both $j,l$. If a single solution has $j=l$, then $g=a_k^{-1}a_i$ is fixed by conjugation by $sy^{-1}$, which fixes all $a$'s and decreases every $b$-index by one. Thus in any solution $b_l b_j^{-1}=b_{l-1}b_{j-1}^{-1}$, forcing $j=l$. In this case $k,i$ are uniquely determined and there are five choices of $j$. Otherwise there is at most one solution for each $i$. Apply the same proof to $P^{-1}$ with the roles interchanged, using conjugation by $(sy^{-1})^{-1}$ in place of $S$, for the right bound.

Now let $X(1-D)=1$ with $m$ nonzero coefficients of $X$. Use the $m$ translates $xP$ for $x$ in the support of $X$. Let $r_z$ count how many of these contain $z$. Then
$$
 \sum_z r_z=25m,\qquad \sum_z r_z(r_z-1)\le 5m(m-1).
$$
At a point outside the support of $X-1$ the coefficients from the translates sum to zero. A point of multiplicity one must therefore be in that support. A point of multiplicity two there or elsewhere either has opposite coefficients or must be in that support. There are at most $5\lfloor m^2/4\rfloor$ points of multiplicity two with opposite coefficients. Indeed partition the nonzero scalars as $\{1,2\}$ and $\{-1,-2\}$. There are at most $\lfloor m^2/4\rfloor$ opposite pairs of translates and each pair intersects at most five times. Thus at most $m+1+5\lfloor m^2/4\rfloor$ points have multiplicity one or two. Since $r(r-1)\ge 2r$ for $r\ge3$ and the deficit at one or two is exactly two,
$$
 5m(m-1)\ge 50m-2(m+1)-10\lfloor m^2/4\rfloor .
$$
For $m=1,\ldots,7$ the right side exceeds the left by $46,74,92,90,78,46,4$, respectively. The same counting with right translates treats a right inverse. The argument does not bound the support from above.

**Remaining gap.** Even support 25 gives no proof that $1-D$ lacks an inverse. The existential noninvertibility in [PR 126](https://github.com/agalatan/math-lean/pull/126) permits a general finite sum of orbits. This array tests the actual ordinary word problem. Every finite quotient collapses all 25 entries.
