# The uniform label case at width sixteen

Assume the slot and moment reductions of the previous note. In the zero-moment branch, suppose a direction has all five quadratic labels of common nonzero total weight $k$. We exclude each of the shapes
$$
(2,2,2,2,3,5),\quad (2,2,2,2,2,6),\quad (2,3,3,3,5)
$$
through degree eleven. In the sextuple one label is occupied twice, with the two weights summing to $k$. Every other direction has just one quadratic label of total weight zero. Run UniformOrdinary.mjs and UniformSpecial.mjs with Node. Neither checker reads precomputed data.

## Coordinates and normalizations

Write $F_s(u,v,w,\ldots)$ for the logarithm of the fifth power of a normalized root in slot $s$ (direction, quadratic label). The cubic, quartic and quintic root labels $u,v,w$ have dimensions $2,3,8$ and costs $2,3,4$. Put $f_s(u)=F_s(u,0,0,\ldots)$. We use the previous Newton lower-set argument, with the weight cutoff $d-5$ for a test at degree $d$. In particular $f$ is quadratic through ten and cubic through eleven. Include the zero-vector span and both conjugation terms $[T_{10},X],[T_{10},Y]$ at eleven. The half-brackets are in the tail spaces, by conjugating each root by a fifth power. This changes neither its cubic nor its quartic or quintic label.

Order the nonuniform directions as in the checker. Simultaneous conjugation normalizes their first two quadratic labels to zero. Call the resulting list on the nonuniform directions the stem. For the cubic label of a horizontal or other uniform slot use the weighted average $u_a$ if label $a$ is repeated. We may impose $u_0=0$ by multiplying a generator by arbitrary cubic bracket words. Indeed the change of a cubic label is the root's degree-one vector applied to the two translation vectors, and the target starting at degree ten is unchanged through eleven. Thus cubic translations in two distinct directions can be imposed independently. The same substitutions preserve the possible degree-eleven conjugation terms.

A zero-weight pair with weighted cubic sum zero has equal cubic labels. In a triple with this property the weights are $(t,t,-2t)$ up to permutation, and the cubic labels are $(u+h,u-h,u)$. For a repeated uniform slot the two labels differ from their weighted mean by multiples of a common vector $h$. In either case the extra $f$ contribution through degree ten is zero for coincident labels, and otherwise
$$
 cQ_s(h),\qquad Q_s(h)=f_s(h)+f_s(-h)-2f_s(0),
$$
with $h$ normalized projectively and $c\ne0$. Indeed in the repeated slot the coefficient before projective scaling is $t_1t_2/(2k)$ for the difference of the two labels. At degree eleven the error lies in the span of translations
$$
 Q_s(h;z)-Q_s(h;0),\qquad Q_s(h;z)=f_s(z+h)+f_s(z-h)-2f_s(z)
$$
for $z$ equal to the two coordinate vectors. The translations are linear in $z$ and include the cubic part in direction $h$.

## Nonspecial six-direction stems

The ordinary checker runs through $6\cdot125-1$ stems. Reserve the horizontal uniform line with zero stem. Subtract the five bare logarithms times $k$, and allow all changes after the quadratic labels through degree ten. This leaves 124 horizontal stems and four per other direction. Through degree eight the sum of the bare logarithms vanishes. The fifteen-dimensional span of the quartic columns gains ten independent cubic columns from the stem. The two uniform cubic columns are affine in $a$, with four independent intercept and slope columns modulo the preceding span. Thus each nonuniform slot has weighted cubic sum zero, while
$\sum_a u_a=\sum_a a u_a=0$. With $u_0=0$ the two coordinates have the form
$$
 u_a=pa+qa^2,\qquad p,q\in\mathbb F_5^2 .
$$
Divide by $k$, replacing the target by $\lambda T$ for $\lambda\ne0$. For the 625 profiles, test the sum of the five $f_a(u_a)$ and the possible extra $cQ_s(h)$ modulo all changes after the cubic labels. Exactly 2,700 zero-displacement and 52,400 nonzero-displacement tests pass, counted before the four target scalings. Each such quotient kills $T$. Every nonzero displacement occurs on the uniform line with $h=e_1$.

Write $V_s$ for the weighted sum of the quartic labels in slot $s$, here using the divided weights. Modulo later changes the remaining contribution is
$$
 \sum_s (L_s V_s+M_s(u_s,V_s)) + M_{s_*}(h,z).
$$
Here $M$ is the cubic-quartic bilinear coefficient, $s_*$ the displaced slot and $z$ an arbitrary three-vector. Omit the last term if there is no displacement. The stem centers $u_s$ are free, and on the uniform line they are the prescribed $u_a$. Through nine the mixed terms vanish. Every surviving solution of this linear system for $V$ has kernel dimension nine, with all stem coordinates fixed. Hence the degree-ten test is linear in the free stem centers, the nine kernel parameters and $z$. All four scalings fail.

## Five occupied directions

The same first test at ten leaves 125 stems, all horizontal. The degree-eight ranks are 15 for quartic columns and 27 after adjoining the eight stem cubic columns and four uniform intercept and slope columns. We obtain the same 625 profiles. Work through nine modulo changes after cubic labels and the span of all 625 uniform $f$ sums. In each of $125\cdot4=500$ choices of stem and paired line, adjoining all $Q$ columns on the three triple lines increases the rank by nine. Each line contributes at most three dimensions by quadraticity, so its symmetric-square map is injective and the three images are independent. Thus each triple has common cubic label.

The degree-ten equations now reduce to the zero-displacement six-direction test. On a triple the common cubic label and weighted quartic sum are all that matter modulo later changes. Adjoin a fictitious pair with zero contribution on the missing line. Choose its quadratic label so the resulting normalized stem is nonzero. This is possible because two of the original labels already vanish on independent directions, and a nonzero added label rules out a simultaneous translation to zero. This contradicts the preceding test.

## Special horizontal stem

The special checker treats the horizontal uniform line and five zero quadratic labels in the stem. The ranks through eight become 15 and 27. The two dependencies are obtained by taking a common weighted cubic sum $D$ in every direction and zero first mixed moment on the uniform line. The checker verifies both dependencies and the ranks. Consequently
$$
 u_a=pa+qa^2-k^{-1}Da^4 .
$$
At eleven project modulo all changes after cubic labels. For each of the five stem slots use $f_s(D)-f_s(0)$ plus the span of translated increments
$$
 f_s(z+D)-f_s(z)-f_s(D)+f_s(0).
$$
This covers a pair with weighted cubic sum $D$ by telescoping the translated increments along multiples of $D$. In the slot containing the additional root, allow all second and higher differences, obtained by using both coordinate vectors in place of $D$. This makes $f_s$ affine modulo that span and covers both a triple and a repeated uniform slot. The increments as functions of $z$ are quadratic, so five nonzero Newton points suffice.

For each of the ten locations of the extra root, only the same twenty profiles pass
$$
 D=0,\qquad u_a=(g a^2,2a+3a^2),\qquad g\in\mathbb F_5,\ k\in\mathbb F_5^\times .
$$
Their residuals already vanish modulo changes after cubic labels alone. Testing $Q_s(h)$ modulo this space and its two translations leaves just $a=0$ on the horizontal line and $h=e_1$. Also retain coincident labels for the next screen.

Through nine the affine quartic system allows three kernel vectors moving the stem coordinates. Enumerate their 125 combinations. The remaining kernel vectors are supported on the uniform slots and give linear variables at ten. Allow all five unknown stem cubic centers and the possible displacement term $M_0(e_1,z)$. Coincident labels never pass. For each profile and each nonzero $c$ the five stem quartic sums must all equal $j e_1$ with $j\ne0$. These are the original weights, without division by $k$.

Finally normalize the first pair's cubic center to zero by the second independent cubic translation. For fixed $k,g,c,j$, solve degree ten again with 26 variables, consisting of the eight remaining stem cubic coordinates multiplied by $j$, the fifteen uniform quartic sums and the three displacement parameters. The kernel has dimension seven. Six basis vectors vanish on the eight stem coordinates. Enumerating five values of the last parameter fixes all cubic centers while keeping the six other variables linear.

At degree eleven allow the following additional terms.

* All changes of root labels of degrees six and seven.
* The cubic part of $f_0$ in direction $e_1$, using $f_0(2e_1)-f_0(-2e_1)-2(f_0(e_1)-f_0(-e_1))$.
* Every pure quartic polarization on the horizontal line. On each stem pair the weighted quartic sum is $j e_1$ and the weights are opposite, so allow only polarizations with one argument $e_1$. This covers the diagonal linear corrections for the coordinate convention $L(e_i)=F(0,e_i)-F(0,0)$ as well.
* Quintic columns evaluated at each fixed cubic center. These are affine in the cubic label by the budget six. On the repeated slot allow both the intercept and the slope along $e_1$.

The six remaining kernel variables and all these columns are linear. The residual fails the span test in all $20\cdot4\cdot4\cdot5=1600$ cases. This finishes the special stem.
