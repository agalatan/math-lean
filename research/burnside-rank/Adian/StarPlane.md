# Two independent fifth powers after imposing literal J₁

Supplement to [StarTower.md](StarTower.md). Use its notation, conventions, PC overlap proof and finite 5-quotient argument. This replay is independent of its computed output. Run `node StarPlane.mjs /path/to/math-lean` and compare `StarPlane.check`. This is a paper proof with finite calculations outside Lean.

## Which law makes the difference?

Drop **only** $(zp)^5=1$ from the marked presentation in StarTower. Keep literal $J_1=1$, all S147 short laws, both pentagons and each $v_i^5=1$. The maximal finite 5-quotient $\widetilde Q$ now has order $5^{52}$. In it put
$$
 U=J_2,\qquad T=(zp)^5,\qquad c=xyx^{-1}y^{-1},\qquad K=[p,z,z,z,y].
$$
The pair $(U,T)$ spans a central elementary abelian plane. One has
$$
 S_2=U,\qquad [y,x]^5=U/T,\qquad c^5=T/U,\qquad K=S_3=U^2/T.
$$
Thus the equations $U=1$, $T=1$, $c^5=1$, $K=1$ kill **four distinct lines** of that plane. In particular each separately gives maximal finite 5-quotient of order $5^{51}$ and each pair gives order $5^{50}$. In every finite 5-group satisfying the retained marked hypotheses
$$
                   K=J_2 [y,x]^5 .
$$
There is no assertion of the same identity in arbitrary groups.

In $\widetilde Q$ both signs for $p$ merge while the $q,r$ signs all split. The subgroup $H$ has lower central log orders $15,11,7,3,1,0$, with $\gamma_5 H=\langle T\rangle$. Therefore imposing the internal exponent-five law on $H$ gives precisely the $T=1$ quotient: necessity follows from $zp\in H$ and sufficiency from regularity in class less than five. This recovers the group of StarTower. In particular it matters that the smaller marked example below omits this internal law.

## Sharp orders over the HWW group

The following bounds refer to finite 5-quotients with the given map onto $R$. They include arbitrary extensions without assuming the kernel abelian in advance.

|Required survival|Sharp minimum order|Explanation|
|---|---:|---|
|$K\ne1$, allowing $T\ne1$|$5^{38}$|Attained even with $J_2=1$|
|$J_2\ne1$ with any prescribed $T=J_2^j$|$5^{44}$|All five choices of $j$|
|$U,T$ independent|$5^{45}$|The entire plane survives|

In the first row $T$ must be nontrivial at the minimum. Its model merges both $p$ signs and fails all 120 commutations despite satisfying literal $J_1=J_2=1$. In the second row, $j=0$ imposes all internal fifth powers, $j=1$ imposes $c^5=1$, and $j=2$ imposes $K=1$. Any $j\ne2$ there preserves all 120 failures too. These are marked examples, with no transfer of either failure to $B$.

## Verification

The successive central-tail dimensions from StarTower's procedure, omitting the last seed column, are as follows.

|Base log order|Overlaps|Normalized|Short|Star|$J_1$|
|---:|---:|---:|---:|---:|---:|
|34|7106|31|11|10|9|
|43|14147|24|4|3|2|
|45|16170|26|6|5|4|
|49|20777|25|3|2|1|
|50|22051|26|4|3|2|
|52|24753|24|2|1|0|

The kernel $M$ over $R$ is elementary abelian with basis the final 18 digits. In these coordinates
$$
 U=e_{52},\qquad T=2e_{47}+e_{49}+4e_{50}+e_{52}.
$$
Each $P_g$ has log order 12 and contains the central plane. Indeed $H\cap M$ has pivots 38,47,52 and contains $U,T$ by the formulas for $S_2$ and $(zp)^5$. Its vectors with coordinate 38 zero therefore form exactly this plane. The subspace $P_g\cap M$ has pivots 47,52, giving equality. The signed remainders for $q,r$ again have pivot 38 and commutators with $y$ equal to $U^3,U^2,U^2,U^3$ in the order of StarTower. For all 120 increments it checks $[\delta,z,z,y]=K^{-(i-j)\epsilon\kappa_k}$.

For the minima, use StarTower's dual-orbit argument. Both $U,T$ are central, so for a functional $\ell$ only the initial row can be nonzero on this plane. Closing under precomposition with $[\cdot,x]$ and $[\cdot,y]$ requires only digits 44 through 52 for the starting functional. Normalize the pair $(\ell(U),\ell(T))$ projectively. The full distribution over the active digits is

|Pair|Dimension of cyclic span and number of starting rows|
|---|---|
|$(0,1)$|4 for 125, 5 for 500, 7 for 2500, 9 for 12500, 10 for 62500|
|$(1,j)$ for each $0\le j<5$|10 for 78125|

Annihilators of these spans realize the first two minima. Conversely any quotient retaining $K$ admits a functional nonzero there, and one retaining $U$ admits a functional nonzero on $U$. The table bounds the necessary kernel dimensions below by four or ten respectively. To retain the entire plane one needs a ten-dimensional cyclic span with $\ell(U)=1$ plus a functional independent on the plane, hence dimension at least eleven. Closing the two coordinate functionals on digits 47 and 52 gives exactly eleven. The corresponding annihilator realizes the third minimum.
