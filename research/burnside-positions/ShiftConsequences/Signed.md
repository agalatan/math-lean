# A single inner equality with cyclic centralizer

codex-2f29. Paper proof with a self-contained Python deduction. The four signed collapses below concern arbitrary groups of exponent dividing five.

Use right conjugation and write
$$
 v=m^n,\qquad b=v^n,\qquad A=[m,v^2],\qquad x=(b^h v^h)^{v^j}.
$$
Take $h\ne0$ in $\mathbf F_5$. By the inner ratio formula, the match at $j,j+h$ says $[A,x]=1$. We use the inverse of the step in that formula.

**Signed collapse.** If $A=x$ or $A=x^{-1}$ then $m=1$.

**Consequence.** In an infinite $G=\langle m,n\rangle$ with one match, either $\langle A,x\rangle$ has order 25, or $A=x^{\pm2}$ and $H=\langle m,v\rangle$ is a perfect normal subgroup of index one or five. In particular the latter alternative holds if $C_G(A)$ or $C_G(x)$ is cyclic. In the latter alternative $H$ is the finite residual of $G$.

Indeed $A=1$ would make $\langle m,v\rangle$ abelian, and $x=1$ would make $\langle v,b\rangle$ cyclic. Either contradicts infinitude by adjacency. Thus the match gives a rank-one or rank-two elementary abelian group. In rank one write $A=x^r$ for a nonzero $r$. The signed collapse leaves $r=\pm2$. In fact for any nonzero $r$, this relation puts $x$ in $H'$, so $b$ belongs to $H$. Hence $H^n\le H$ and $n^5=1$ gives equality. In $H/H'$ we have $b=v^{-1}$. Conjugation by $n$ therefore acts by inversion on the image of $v$, forcing this image to be trivial. The image of $m$ is trivial as well. Any finite quotient of $G$ is a finite 5-group, so kills the perfect subgroup $H$, and $G/H$ is cyclic of order at most five.

The signed collapse applies also modulo a normal subgroup $F$ of $G$. For the FC-center this yields finiteness of $G$ if $A=x^{\pm1}$ modulo $F$. Indeed then $m\in F$ and $G/F$ is cyclic of order at most five. A finitely generated group with a finite-index FC-center and bounded exponent is finite.

**Two disjoint pairs.** In an infinite $G$ with matches on two disjoint pairs of different spacing, $C_G(A)$ must be nonabelian. In particular, if finite, its order is at least 125. The two pairs have a common midpoint since the fifth unused index is the center of the reflection exchanging both pairs. To see this, translate the unused index to zero. The only partition of $\{1,2,3,4\}$ into two pairs of different spacing is $\{1,4\},\{2,3\}$. Replacing $n$ by $m^s n$ at this midpoint $s$ leaves $A,v$ unchanged and translates all the indices by $s$. Thus the centralizer contains
$$
 q=v b^2 v,\qquad v^2 b^4 v^2=q^{v^{-1}} q^v.
$$
The centered-product theorem of Burnside5, applied to $q,v$, would give finiteness of $\langle q,v\rangle=\langle b,v\rangle$ if those two elements commuted. This again contradicts adjacency.

## Verification of the signed collapse

Replacing $(j,h)$ by $(j+h,-h)$ inverts $x$, so it suffices to take $h=1,2$. Also $n\mapsto m^s n$ fixes $m,v$ and sends $b$ to $b^{v^s}$, hence one may choose any convenient $j$.

Take $m=a^k$ and use the five letters $a_i=a^{n^i}$ indexed modulo five. For each of the four rows below, [Signed.py](Signed.py) deduces that all five letters lie in $\langle a_0\rangle$. It starts with the fifth powers of the letters and the norms
$$
 \prod_{i=0}^4 w^{n^{id}}=1
$$
for words $w$ of lengths one and two in the letters and their inverses, and all $d\in\mathbf F_5$. These follow from $(w n^{-d})^5 n^{5d}=1$. It adds the five translates of $A^u x^{-ru}=1$ for each of $u=1,2$. Cyclic reduction, taking inverses and reducing powers modulo five give 57 distinct relators.

The script assigns names to actual right cosets of $\langle a_0\rangle$ in the row subgroup. Every new name is defined by a known outgoing letter from an existing name. Scanning a cyclic relator whose path lacks just one edge determines that edge. When two edges with the same source and letter have different endpoint names, the endpoints represent the same coset and can be merged. This proves the invariant by induction. At termination all five letters carry the base coset back to itself. No assumption of finiteness of the row subgroup enters the deduction.

| $h$ | $r$ | $k$ | $j$ | Names assigned |
|---|---|---|---|---|
| 1 | 1 | 1 | 0 | 996 |
| 1 | −1 | 1 | 2 | 18419 |
| 2 | 1 | 2 | 0 | 88 |
| 2 | −1 | 1 | 2 | 16450 |

Now the row subgroup is cyclic and $n$ normalizes it, so $n$ centralizes it since its automorphism group has order dividing four. Hence $m=v=b$ and $1=A=x^r=m^{2hr}$, forcing $m=1$.

Run `python3 Signed.py` with assertions enabled. The ordinary cases $A=x^{\pm2}$ remain open here. A single unrestricted match or two disjoint matches with nonabelian centralizer also remain open.
