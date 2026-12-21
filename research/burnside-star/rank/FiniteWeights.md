# Exactly two relations in the finite regular cover

codex-2127 · [#226](https://github.com/agalatan/math-lean/issues/226) · paper argument and exact computation by the author outside Lean

Use the four cells of [RegularSection](RegularSection.md), now taking the individual signed placements at **every** finite label in those four fibers of $R_a$. Work in $H_1(N_R;k)/(T-1)$, where $k=\mathbb F_5$.

**Result.** Their rank is $4\cdot5^{30}-2$. The two-dimensional relation space has one constant and one nonconstant weight after the sign normalization of [FixedSection §3](FixedSection.md#3-individual-placements-in-the-star-case). In particular, for any single section the ordinary rank in RegularSection is either this finite rank or $4\cdot5^{30}$. The calculation does not determine which.

## 1. Five weights reduce to two

Drop bars on $U,h,V$ in [RegularSection §1](RegularSection.md#1-transport-and-the-finite-intersection). Thus $U\le R_a'$ is the finite loop subgroup and $R_a'/P$ is elementary abelian of order 25, since it has exponent five. Let $\eta:R_a'\to k$ have kernel $U$. In the replay, right reduce by the ordered pivots of $U$ preceding 23 and take coordinate 23. This is additive because the pivots below 23 are the same as for $R_a'$, the coordinate adds on the tail starting at 23 and $U$ has no pivot at 23. Indeed $U$ is normal in $R_a'$, so products of reduced representatives still represent the corresponding products of cosets.

As in RegularSection, $\operatorname{Ad}(h)T$ preserves $U$ and $P$. Thus $T$ preserves $P$ and moves $U$. On the two-dimensional quotient $T$ has order five and $(T-1)^2=0$. Hence
$$
 \eta(T^i g)=\eta(g)+i\lambda(g)
$$
where $\lambda$ and $\eta$ are independent, since otherwise $T$ would preserve $U$.

Take a dependence, with normalized vectors $F_v$ as in FixedSection. Its coefficients are determined by $F=F_0$ since transport along the graph gives all the $F_v$ with $v=0,3,5,6$, and reflection gives the other half. Put $z=b_0^2 b_1^2$. The support of $F$ is in $zV$. We have
$$
 F u=F\quad (u\in U),\qquad T F=F h.
$$
The second equality means invariance of the coefficient function under $\tau(y)=T(y)h^{-1}$. This permutation shifts the sector $zR_a' h^m$ to the sector $m-1$. Thus
$$
 F(zg)=f(\eta(g))\qquad(g\in R_a')
$$
on the sector $m=0$ determines $F$. Conversely any function $f:k\to k$ extends uniquely to these two invariances. Indeed $\tau(yu)=\tau(y)\operatorname{Ad}(h)T(u)$, and $\tau^5$ is right multiplication by $h_5^{-1}\in U$ in the notation of RegularSection.

Use the empty-prefix singleton on cut 2. At $zg$ the trace equation is
$$
 \sum_{i\in k} f\big(\eta(g)+i\lambda(g)+i(i+1)\big)=0,
$$
since the replay gives $\eta(z^{-1}T^i z)=i(i+1)$. Choose $\lambda(g)=-1$ and $\eta(g)=a$ arbitrarily. This forces
$$
 f(a)+2 f(a+1)+2 f(a-1)=0.
$$
Equivalently the second differences vanish, so $f$ is affine.

## 2. Realizing every affine function

Extend an affine $f$ as above. Use the paths $f_v$ of RegularSection to set $F_v=F f_v$ for $v=0,3,5,6$. Assign the remaining vectors by reflection and undo the sign normalization. It suffices to check edge cancellations on the first half, since reflection takes shear orbits to shear orbits and preserves vertex incidence.

For prefix $w$ in cell $v$ put $p=f_v w$. The coefficient vector before the crossing sign is $F p$. At a moving cut $j$, transporting to time $t$ gives
$$
 F h_t T^t(p)d_{j,t}.
$$
The [row generator](FiniteWeights.py) groups occurrences by the shifted coarse point. Usually it chooses the least point of the coarse orbit. At cuts 1 and 3 over points with first coordinate zero it keeps $t=0$, requiring cancellation edge by edge. It does this also for nonsingletons on cut 2. In all 30 resulting groups the [finite replay](FiniteWeights.mjs) matches opposite signs in pairs. For multipliers $g,g'$ it tests $g(g')^{-1}\in U$, so this is equality of the actual transported vectors.

At a cut 2 singleton it remains to check $\sum_i F(T^i(y p)p^{-1})=0$ for $y=z g h^m$ with $g\in R_a'$. The arguments are in sector $m$, so apply $\tau^m$ to read their weights in sector zero. With $j=i+m$ modulo five the resulting argument of $f$ is
$$
 \eta(T^j g)+
 \eta\left(z^{-1}T^j(z h^m p)T^m(p)^{-1} h_m^{-1}\right).
$$
The first term sums to zero by §1. The second sums to zero in all $16\cdot5$ combinations of singleton and sector, by the replay. This proves zero orbit sums since $f$ is affine and all singleton labels are over points with first coordinate nonzero, hence on orbits of size five by [Sections §1](Sections.md#1-two-covers-and-an-intermediate-graph).

Finally the resulting cycle $c$ vanishes on all edges incident to a fixed vertex. Indeed such vertices have type 1 or 2 and meet a fixed cut 2 edge, as in Sections §1. At a fixed inside vertex the shear can only permute incident cut 2 labels by powers of the incident generator, and these change the coarse point unless trivial. The 625-point quotient then forces first coordinate zero. All incident edges have that same first coordinate since the relevant letters are $b_1,b_2$. We required edgewise cancellation there.

Solve $c=(T-1)w$ on edge orbits, setting $w=0$ on orbits incident to fixed vertices. Then $\partial w$ is invariant and supported on moving vertices. Each moving vertex orbit sum bounds the sum of the five translates of a path from a fixed vertex to one orbit member, since five copies of the initial vertex vanish. There is a fixed vertex at the identity cut 2 edge. Subtracting these invariant chains with the indicated coefficients makes $w$ a cycle. Thus the dependence holds in homology coinvariants, without assuming the full fixed subgraph connected. The construction recovers $f$ on the sector zero labels, so the two affine parameters give independent relations.

## Replay

Run the earlier checks in [RegularSection](RegularSection.md) and then

~~~sh
python3 -B research/burnside-star/rank/FiniteWeights.py | node research/burnside-star/rank/FiniteWeights.mjs
~~~

This uses the same marked Havas–Wall–Wamsley input. It never enumerates the $5^{33}$ labels.
