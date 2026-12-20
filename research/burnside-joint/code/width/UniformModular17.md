# The six-mark modular extension

This supplements Uniform17.md. We now exclude a uniform line on six occupied marks modulo five through eleven even without the integral hypotheses. The zero-vector span is absent by the preceding sixteen-root theorem. Retain the two possible conjugation corrections through eleven. Run UniformModular17.mjs with Node and no arguments.

## Cubic and quartic means

The constant cubic sum is $c=D$, and the linear first moment $b$ vanishes after translating two of the single-label nonuniform marks to quadratic label zero. If $D\ne0$, all the other single-label marks must also have label zero since $b=ac$. On a split line with labels $a\ne b'$ the two cubic sums must be $b'D/(b'-a)$ and $-aD/(b'-a)$. On the uniform line of slot weight $k$ use cubic means
$$
 u_a=pa+qa^2-k^{-1}Da^4 ,
$$
after setting $u_0=0$.

At eleven allow arbitrary changes after the cubic labels and every second and higher difference in the cubic labels at each occupied slot. This makes the remaining polynomial $f_s$ affine. To span the nonlinear part use the changes in the first differences with steps equal to the two coordinate vectors, evaluated at the five nonzero Newton points of total degree at most two. The changes are quadratic because $f_s$ is at most cubic. Allow the four $p,q$ coefficients freely and test all $k,D$. There are six lists without a split and $6\cdot5\cdot10$ with a split. No nonzero $D$ survives. Thus $b=c=0$ and degree eight forces a common quartic sum $V$ by the rank-15 test in Uniform17.mjs. Its zero case was excluded there.

## The common quartic direction

In the degree-ten tests of Uniform17.md let $V=jz$ for one of the 31 projective vectors $z$. In addition to $S_i$, allow the column $\sum_t L_{t,0} z$, all $(L_{t,a}-L_{t,0})z$ and all $M_t(\cdot,z)$ on nonuniform marks. As before add arbitrary quadratic, mixed and quartic-difference columns on one exceptional nonuniform mark, or arbitrary quadratic and mixed columns on two triple marks translated to label zero. These new translations preserve $V$ since all lower moments vanish. Every surviving $z$ equals $(1,0,0)$ and the horizontal mark occurs among the uniform and exceptional marks.

Next use the actual occupied slots, translating the first two single-label nonuniform marks to zero. At each of the four $j$ subtract the forced linear quartic contribution from the target. For a split use the lower label as reference and allow arbitrary differences between the two linear quartic blocks and all mixed columns there. For each single label use the actual quadratic columns when extra roots are allowed. The only nonsplit survivor has horizontal uniform line and zero stem. In the split case the four single labels are zero and precisely 50 lists survive. Either the uniform line is horizontal and the two split labels include zero, or the split line is horizontal and both labels are nonzero.

## Split line

All six nonuniform slots are pairs with coincident cubic labels. At eleven modulo changes after cubic labels, exactly 36 of the $4\cdot625$ weighted uniform profiles survive per list. Solve for the eleven slot quartic sums through nine modulo changes after quartic labels. The kernel projected onto the first six slots has dimension three, and specifying the first slot sum $j(1,0,0)$ fixes it uniquely. At ten the six unknown pair centers enter linearly, as do the remaining kernel variables on the uniform line, where we use the mixed coefficients evaluated at $u_a$. All $50\cdot36\cdot4=7200$ tests fail.

## Horizontal line and zero stem

There are $\binom{11}2=55$ ways to place two extra roots on the ten slots with repetition allowed. For each placement project at eleven modulo all changes after cubic labels and all nonlinear cubic-label terms on those two slots. In every case only
$$
 u_a=(g a^2, 2a+3a^2),\qquad g\in\mathbb F_5,\quad k\ne0
$$
survive. These twenty residuals vanish even before allowing the nonlinear terms.

Now retain the quadratic terms on the extra slots, allowing just the third-order cubic-label coefficients freely via translations of $Q_s(h)$ for $h=e_1,e_1+e_2,e_2$. Write the quadratic correction in each slot using this basis of symmetric squares. Equivalently, on the uniform line its tensor is $\tfrac12\sum k_m(u_m-u_a)^{\otimes2}$, and on a stem slot it is $\tfrac12\sum k_m u_m^{\otimes2}$. The checker computes the kernel in every placement. Every stem tensor vanishes, and the uniform tensors are $c_a e_1^{\otimes 2}$ with $\sum a c_a=0$.

A nonuniform triple therefore has coincident cubic labels. For a nonuniform quadruple the degree-ten screen allows an unrestricted mixed block on that line with zero quadratic tensor. All such tests fail, as does zero displacement everywhere. For two roots on a uniform slot, every nonzero displacement is along $e_1$ by the second-moment formula. For three roots there the displacements from their mean span at most a line. Indeed if they span the plane then their two coordinate rows form a basis for the weighted zero-sum subspace of $\mathbb F_5^3$. The diagonal form of the three weights restricts nondegenerately to that subspace because their sum is $k\ne0$. This would make the tensor invertible. When the tensor is nonzero its direction must be $e_1$. With zero tensor and three roots at one slot there are no other extra roots. The mixed correction at ten then lies in $M_0(h,\mathbb F_5^3)$ for the common displacement direction $h$. Testing all six directions leaves only $e_1$. In these screens use the actual uniform quartic columns $L_{0,a}+M_0(u_a,\cdot)$ with sum constraint $V$.

For the remaining case let $C=\sum_a c_a$ and write
$$
 H(a)=f_{0,a}(u_a+e_1)+f_{0,a}(u_a-e_1)-2f_{0,a}(u_a).
$$
At eleven $H$ has degree at most two in $a$. Indeed a quadratic cubic-label coefficient has residual cost two, while the pure cubic coefficient is constant and yields a linear function of $u_a$ after the second difference. Thus the pure correction through ten is $C H(0)$ since the first moment vanishes. At eleven allow also the second difference $H(1)+H(-1)-2H(0)$ and the pure cubic term along $e_1$. The extra mixed quartic part is in $M_{0,0}(e_1,\cdot)$ at ten and at eleven also its slope with respect to the quadratic label. This follows from remaining cost one.

Normalize the first pair center to zero by the independent cubic translation. For fixed $k,g,C,j$ the degree-ten system uses eight unknown pair-center coordinates multiplied by $j$, fifteen uniform quartic sums and three extra mixed parameters. Its kernel has dimension seven. Six basis vectors fix the pair centers. Enumerate the seventh parameter to determine all centers. At eleven the other six variables are linear. Allow the fifth-degree root columns at the actual centers, the additional uniform slope along $e_1$ and all changes after root degree five. The quartic polarizations on the uniform line are unrestricted, and each stem pair permits only polarizations against $e_1$ since its quartic sum is $j(1,0,0)$. These columns cover all remaining terms by cost six. None of the $20\cdot5\cdot4\cdot5=2000$ final systems contains the residual.
