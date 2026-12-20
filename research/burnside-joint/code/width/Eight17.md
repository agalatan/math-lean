<!-- Eight17.md -->
# Eight zero-weight slots at width seventeen

Use the logarithms, reference words, labels, projective conventions and spans of [TwoExtra.md](Sixteen52/TwoExtra.md). The standalone checker is `node Eight17.mjs`. Assume each occupied quadratic slot has total weight zero. There are seven pairs and one triple. We treat three doubled lines on five marks, two doubled lines on six marks, and one tripled line on six marks.

**Scope.** The checker excludes all these cases integrally through degree eleven. It excludes the five-mark case and all nonzero stems on six marks over $\mathbf F_5$ even with extra zero-vector roots. The proof here for zero stems on six marks uses the integral restrictions. The stem consists of the quadratic labels on the undoubled marks, after simultaneous conjugation zeros the first two in the order $0,1,\ldots,5$. Here a tripled mark is excluded from the stem as well.

## Triple labels at degree ten

Let $\delta_s=\sum k u$ and $V_s=\sum k v$ in a slot $s$. If $\delta_s=0$ in a pair its cubic labels agree. If $\delta_s=0$ in the triple its weights in some order are $k,k,-2k$, and the cubic labels are $t+d,t-d,t$. Indeed any three nonzero field elements summing to zero have a repetition. Put $D_s(d)=f_s(d)+f_s(-d)-2f_s(0)$ for the pure cubic-label function $f_s$. The contribution at ten modulo the fifth-degree and later columns $C_s$ is
\[
 L_s V_s+ M_s(t,V_s)+kD_s(d)+M_s(d,B)
\]
for a quartic vector $B$. For a pair take $d=0$. The linear and mixed maps $L_s,M_s$ are as in TwoExtra. At ten the $D_s$ are homogeneous quadratic, so first allow the three independent coefficient variables in the basis of inputs $e_1,e_1+e_2,e_2$. A nonzero solution supported only at $e_1$ forces $d$ parallel to $e_1$ by comparing symmetric tensors. The zero tensor forces $d=0$.

## Normalization and integral restrictions

Apply $x\mapsto x^r,\ y\mapsto x^m y$, $r\ne0$. At degree ten the target scales by $r^7$. Multiply the entire weighted equation by $r=(r^7)^{-1}$ in $\mathbf F_5$, which preserves the possible weight patterns and hence the scaled unknowns. At eleven use all four actual scaled targets $r T(x^r,y)$ since $x^m y$ has the same effect as $y$ on the defining conjugate. No assumption on their coincidence modulo the two conjugation columns is needed.

For the integral case of seventeen nonzero-vector roots there is no zero-vector span. The weighted sums $c=b=0$ are necessary by Section 8 of the sixteen-root paper. With at most two labels on a mark this forces $\delta_s=0$ separately. Also $\sum_s V_s=0$ by the degree-four integral logarithm constraint, since the earlier terms depend on slot masses, $c$ and $b$. With three labels on a mark, $c=b=0$ still forces the weighted slot sum of the cubic contributions on that mark to vanish through eight, and the same degree-four argument applies. The degree-eight quartic map on six marks has rank fifteen with kernel given by a common vector on all six. This together with $\sum V_s=0$ forces $V(L)=0$ on every mark. These statements also hold after the substitutions and scaling just described.

## Three or two doubled marks

Use the following representatives (doubled set, missing mark) on five marks
\[
 (\{5,1,3\},0),\quad(\{1,2,3\},5),\quad
 (\{0,1,2\},5),\quad(\{0,1,4\},5).
\]
On six marks use the doubled sets $\{0,5\}$ and $\{5,1\}$. In affine coordinates $\tau=1/t$ on the nonhorizontal marks, $\tau=0$ for mark 5, the group is $\tau\mapsto r\tau+m$. When the horizontal mark is absent one can position the two undoubled affine marks arbitrarily. When it is undoubled, position the missing mark and the remaining undoubled mark. When it is doubled, place the missing mark at $0$ and use the ratio of the two remaining doubled coordinates up to reciprocal, giving $2$ or $4$.

Each five-mark representative has 1000 lists. Each six-mark representative has 2400 nonzero-stem and 100 zero-stem lists. Through eight, the rank increment of the cubic columns modulo the quartic columns is sixteen on five marks and on six marks with nonzero stem. Therefore all eight $\delta_s$ vanish. On six marks with zero stem impose the integral restrictions above.

For each possible triple slot, first solve for 24 quartic coordinates and the three quadratic variables modulo all mixed columns and all $C_s$, allowing every quadratic label on the doubled marks in these discarded spans. In the integral zero-stem test append the three equations $\sum V_s=0$. When consistent the solution is unique and the quadratic vector supported on $e_1$ with nonzero coefficient. Restore the mixed columns, allowing $M_s(\cdot,V_s)$ for each pair and $M_s(\cdot,V_s)+M_s(e_1,\cdot)$ for the triple.

| Lists | Consistent before restoring mixed terms | After |
|---|---:|---:|
| Five marks, in the order given | 0, 0, 2000, 2000 | 0, 0, 0, 0 |
| Six marks, nonzero stem | 4800, 64 | 0, 64 |
| Six marks, zero stem, integral only | 40, 0 | 0, 0 |

## The last 64 nonzero-stem lists

The triple is horizontal. All $V_s$ are along the first quartic coordinate. Translate the cubic labels to set the triple midpoint and the first nonhorizontal pair center with $V_s\ne0$ to zero. This uses the degree-three substitutions in Section 2 of the fifteen-root paper. The triple pure contribution is now its known coefficient times $D_s(e_1)$ through eleven, as its odd terms cancel.

For the triple allow the three columns $M_s(e_1,\cdot)$, all quartic polarizations and the constant and $e_1$ parts of the fifth-degree columns. For a pair with $V_s=0$ allow its full $C_s$. For another pair allow only the quartic polarizations against $e_1$, its mixed contribution and the fifth-degree columns at the required center. Changes starting at degree six are free, as are the two conjugation columns and $Z$. The checker first relaxes the fifth-degree columns on the pairs with a free center, allowing constant and both slopes independently. This excludes 52 lists at eleven. On the other 12 the degree-ten system for the three triple mixed variables and the free active pair centers has nullity one. None of the five choices per list passes at eleven after the true centers are restored. Every test uses all four transformed targets.

## One tripled mark

Represent the tripled mark by 0 or 5. Allow all $H_s$ on it, using all five labels. Include $C_s$ on the stem. On each of the 124 nonzero stems per representative the cubic increment through eight modulo this space and the quartic columns is ten. The quartic increment at nine is fifteen. Thus the five stem $\delta_s$ vanish. If the triple slot lies on the tripled mark the five stem $V_s$ vanish and the span misses the target at ten. Otherwise apply the same three-variable quadratic test to the stem triple. When mark 5 is tripled the first system is inconsistent. When mark 0 is tripled the solution is unique and the quadratic vector vanishes, forcing $d=0$. Restoring the mixed columns excludes all $124\cdot5$ placements.

On a zero stem in the integral case the stem $\delta_s,V_s$ all vanish. The span without $Z$ misses the target even allowing a possible stem triple's arbitrary mixed terms and one scalar multiple of $D_s(d)$, tested for zero and the six projective choices of $d$.
