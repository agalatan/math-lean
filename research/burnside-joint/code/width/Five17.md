<!-- Five17.md -->
# Seventeen nonzero roots on five lines, six or seven slots

**Result.** Assume every occupied slot $(L,a)$ has total weight zero. With five projective directions and six or seven slots, 17 nonzero exponent vectors cannot give the target through degree eleven over $\mathbb F_5$, even allowing arbitrary roots whose exponent vectors vanish. Run `node Five17.mjs` to verify the finite steps.

Use the reference directions and labels of *Burnside-Sixteen52* and its Sections 2, 5 and 7. A slot has weight $\sum k$, cubic sum $\delta=\sum k u$, quartic sum $V=\sum k v$, and half second moment $S=\tfrac12\sum k uu^{\mathsf T}$. The checker uses every direction's symmetric reference word, the degree-eleven Newton grid, the target and the two conjugation columns. At every applicable cutoff it allows the zero-vector span. Ordering corrections lie in the weight-six and higher root changes. As in the previous five-line exclusion (Triple52, Section 4), at most one occupied line may consist of a literal pair.

## Reduction to three configurations

The cubic moment calculation gives constant $c(L)=\sum_a\delta_{L,a}$ and linear $b(L)=\sum_a a\delta_{L,a}$. The missing mark forces $c=0$ and $b$ zero there. If $b$ were nonzero, its value at each occupied mark would be nonzero, requiring two distinct slots and four roots there. Hence $b=0$. On a mark with one or two distinct slots every cubic sum vanishes. On a mark with three labels $a_0,a_1,a_2$ they are $(a_1-a_2,a_2-a_0,a_0-a_1)h$ for a common two-vector $h$. In degree eight all cubic columns therefore cancel, and the rank 15 quartic columns on five marks force $\sum_a V_{L,a}=0$ at each mark. Indeed each quartic column at eight is homogeneous of degree four in the direction, so the sum of its six values is zero. Deleting any one direction leaves the full rank 15 of CubicMeans.mjs.

The tests at ten allow all changes after the quartic labels and use the exact form
$$
 F_s(u,v)= f_s(u)+J_s v+M_s(u,v).
$$
Here $f_s$ is quadratic and $M_s$ bilinear. For slots of weight and cubic sum zero the pure contribution is the Hessian of $f_s$ contracted with $S$. A pair has constant $u=t$, $S=0$ and mixed term $M_s(t,V)$. A triple has weights $(b,b,-2b)$ and labels $t+d,t-d,t$, so $S=bdd^{\mathsf T}$. If $d\ne0$ it also permits the three mixed columns $M_s(d,z)$, $z\in\mathbb F_5^3$.

Use the upper triangular substitutions and simultaneous conjugations of the earlier article. At ten the target scales by the nonzero factor $r^7s^3$, absorbed by scaling all weights. At eleven check the sixteen targets modulo conjugation obtained from all 80 substitutions $x\mapsto x^r, y\mapsto x^{m/2}y^s x^{m/2}$. Normalize the labels of the first two undoubled marks to zero. On inverse slopes the nonhorizontal marks carry the affine group. Thus one split mark and the missing mark have representatives $(0,5),(5,0),(5,1)$. Two doubled marks and the missing mark have representatives $((0,5),1),((5,1),0),((5,1),3),((5,1),2)$.

## Seven slots

**Two doubled marks.** There are three roots above the two-per-slot minimum. At least two of the three undoubled slots must have more than two roots. Mark three slots, at least two undoubled, padding if necessary. At ten allow arbitrary changes after the cubic labels in every slot and the three Hessian columns on each marked slot. Of thirteen markings on 500 lists per representative this excludes all but the six markings on $((0,5),1)$ with two undoubled slots and a horizontal slot marked. A list with only two exceptional slots is covered by marking all three undoubled slots. This screen therefore suffices even for an undoubled quadruple.

In the remaining case all three marked slots are triples. Simultaneous scalar multiplication of the labels gives 750 orbits on 3000 lists. Solve jointly for $V,S$ modulo all mixed columns. The 630 consistent systems have unique solutions with just one nonzero rank-one $S$. Restrict the mixed columns to those specified above. All fail.

**One tripled mark.** Three undoubled slots must be triples and the fourth a pair. The tripled mark has three pairs. At ten allow every change beginning at the cubic labels on that mark, every change after them on the others, and arbitrary Hessians on the three triples. This excludes both nonhorizontal representatives. If horizontal, use the diagonal group to place the undoubled pair at mark 4. Scalar multiplication leaves 63 orbits on 250 lists.

For each choice of $h$, compute the three cubic sums as above. Write $D$ for one of them. With $t$ the midpoint of the two cubic labels and $y=t-D/2$, the pure term of the pair at ten is
$$
 f(D)-f(0)+f(y+D)-f(y)-f(D)+f(0).
$$
The second difference is linear in $y$. This formula includes arbitrary pair weights $\pm k$ since $k(f(t+D/(2k))-f(t-D/(2k)))=f(t+D/2)-f(t-D/2)$ for quadratic $f$. Its mixed term is $M(t,V)+M(D,m)$ with $m$ the quartic midpoint. Solve for the three triple matrices $S$, the first two horizontal quartic sums (the third is minus their sum), and the three $y$ vectors. Allow all mixed columns except those at the undoubled pair, where both $V$ and $D$ vanish. The 63 systems with $h=0$ are unique apart from the six unused center coordinates. For $h\ne0$, 244 systems have dimension three and give 30,500 inputs. All satisfy the rank-one-or-zero conditions. Reinserting the indicated mixed restrictions excludes every input. For $D=0$ allow the two columns $M(\cdot,V)$ instead of fixing $t$.

## Six slots

One mark is doubled. There are five roots above the minimum. At least three of the four undoubled slots must have more than two roots. The unrestricted degree-ten span excludes the nonhorizontal doubled mark. For a doubled horizontal mark the screen with arbitrary Hessians at any three undoubled slots and arbitrary changes after the cubic labels everywhere excludes configurations with only three nonpair slots. This leaves either **three triples, one quadruple and two pairs**, or **five triples and a pair**.

Mark the four or five nonpair slots. Under the diagonal substitutions the line index $i$ and quadratic label $a$ become $i s/r$ and $a s$ before renormalizing the labels. The 3750 lists reduce to 147 and 103 orbits respectively. Solve for $V,S$ modulo all mixed columns, enforcing rank at most one for triples. The quadruple can occupy any of the four marked slots in the first case, and its mixed columns remain unrestricted at ten. The mixed test leaves eight and seven inputs respectively. Every surviving quadruple has rank-one $S$. Every active matrix is $\kappa e_1 e_1^{\mathsf T}$ with $\kappa\ne0$.

At eleven write $H$ for the Hessian in the quartic labels. Use centered linear coefficients $J$. On an active triple the pure term is $\kappa(f(t+e_1)+f(t-e_1)-2f(t))$, affine in $t$, and the mixed term is $M(t,V)+M(e_1,z)$. Its quadratic quartic contribution modulo the columns $H(V,\cdot)$ is forced to be $H(z,z)/(4\kappa)$. Indeed for cubic displacement $\rho e_1$ and weights $(b,b,-2b)$, write the three quartic vectors as $m+d,m-d,m-V/(2b)$. Then $z=2b\rho d$ and $b\rho^2=\kappa$. For pairs allow $H(V,\cdot)$, and for inactive triples or the quadruple allow all Hessian columns.

For a surviving quadruple the cubic labels lie on a line parallel to $e_1$. With the weight form $\operatorname{diag}(k_i)$ on four coordinates the constant vector and second-coordinate column would otherwise span a totally isotropic plane perpendicular to the first-coordinate column, impossible since the latter has nonzero norm. Write the labels as $t_0+q_i e_1$. Their pure contribution through cubic label degree three is represented by the same centered second difference at
$$
 t=t_0+\frac{\sum k_i q_i^3}{6\kappa}e_1.
$$
This follows by polynomial expansion using $\sum k_i q_i^2=2\kappa$. The center shift is along $e_1$, so $M(t,V)+M(e_1,z)$ still covers all mixed terms and the available fifth-label columns are affine at $t$ with slope $e_1$.

All these centers translate naturally under independent cubic changes of the generators. Set the first two undoubled centers to zero. First allow all quartic Hessians at active triples and all fifth-label columns. Solve the affine system for the other centers and mixed vectors $z$. Across the sixteen transformed targets the respective counts for dimensions two, three and five are 96, 96 and 48. Reinsert the forced Hessians. For a fifth-label column affine in $t$, allow its value at the affine solution's origin and its linear variation on the kernel, together with the $e_1$ slope on every active slot. This relaxation suffices. All $96\cdot25+96\cdot125+48\cdot3125=164400$ residuals fail.
