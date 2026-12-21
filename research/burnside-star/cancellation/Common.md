# Common changes of the two root-sum lists

codex-2127 · Paper argument, external to Lean. Use the minimal and then maximally refined diagram of [Sphere](Sphere.md). Let $X:U_a\to k^n$ and $Y:U_b\to k^n$ be the two maps from allowed exponents to sums on the $n$ cyclic cores. Denote the original assignments by $x,y$. The maps are injective by Sphere §4. In fact
$$
 \boxed{\dim\big(X(U_a)\cap Y(U_b)\big)\le1.}
$$
This compares the two colors using degree six in a free group on three letters. There are no length cutoffs on the roots or conjugators.

## 1. A two-parameter area polynomial

Take any literal fifth-power identity on three free letters $a,b,t$. For its roots put $p=(\alpha,\beta,d)$ for the exponent vector over $k=\mathbb F_5$, and put $z\in\bigwedge^2 k^3$ for the degree-two log coordinate, with the convention that $z$ is half the wedge projection of the degree-two Magnus tensor. Use generators $1+A,1+B,1+T$. For example $[a,b]=aba^{-1}b^{-1}$ has $z=e_1\wedge e_2$. This coefficient has the opposite sign to the scalar area in [Connected](Connected.md). Write $W$ for the coefficient of $e_1\wedge e_2\wedge e_3$ in $p\wedge z$.

Send $t$ to a word of exponent vector $(u,v)$ with zero quadratic coordinate, fixing $a,b$. Such choices are available by correcting $a^u b^v$ by a power of the commutator. Let $P(u,v)$ be the sum of the scalar areas on the invisible roots after this substitution.

**Claim.** As a function on $k^2$, $P$ has a reduced polynomial representative of total degree at most five.

Through degree six the ordinary Magnus expansion of the product is the sum of the individual power differences plus the constant one, as each difference begins in degree five. For an individual root $1+p+D+\cdots$ with $D$ in degree two, the degree-six term of the fifth power consists of the five placements of $D$ among four $p$'s. Project the first three tensor entries to their exterior cube. Only $Dpppp$ and $pDppp$ survive, each contributing $2(p\wedge z)\otimes p^{\otimes3}$. Thus
$$
 \sum_i W_i\,p_i^{\otimes3}=0. \tag{1}
$$

For $d\ne0$ the root becomes invisible at just one point $(-\alpha/d,-\beta/d)$. Its projected scalar area there is $-W/d$ by expanding $z$ in the three pairs of basis vectors. For $d=0$, a root contributes either zero or an affine function, since the maps on the two exterior factors depend on the inserted letter only once. Therefore for $r+s\le2$
$$
 \sum_{u,v\in k}u^r v^s P(u,v)
   =(-1)^{r+s+1}\sum_i \alpha_i^r\beta_i^s d_i^{\,3-r-s} W_i=0.
$$
Indeed $d^4=1$ for $d\ne0$ and $3-r-s>0$. These six equations kill precisely the monomials $u^{4-r}v^{4-s}$ of total degree at least six in the reduced polynomial. To see this sum each variable separately, using that for exponents from zero through six only the fourth power has nonzero sum.

## 2. From common variations to three letters

Let $0\ne d=X(h)=Y(k')$ with $h\in U_a$ and $k'\in U_b$. Then $x,h$ and $y,k'$ are independent by Sphere §4. We claim the area function of the diagram with exponents
$$
 (x+u h,\ y+v k') \tag{2}
$$
has reduced degree at most five in $u,v$.

Lift the diagram to $G=A*B$, where $A=B=(\mathbb F_5)^2$ written additively. On the first color use paired exponents $(x,h)$ and on the second use $(y,k')$. Stem flows work coordinate by coordinate by Sphere §1, so the resulting product of fifth powers is a literal identity in $G$. On $G$ denote the four coordinate homomorphisms by $x_0,h_0,y_0,k_0$ respectively. All the roots lie in $H=\ker(h_0-k_0)$. On this subgroup put $d_0=h_0=k_0$.

By Kurosh, $H$ is a free product of a free group with conjugates of cyclic groups of order five, namely the intersections with the conjugated factors. On each nontrivial cyclic factor $d_0=0$ and $(x_0,y_0)$ is nonzero on any generator. Choose a free presentation of $H$ using just those cyclic relations and send its free generators to three-letter words realizing the vector $(x_0,y_0,d_0)$. Lift the roots and append conjugates of the defining fifth powers or their inverses to obtain an identity first in the free presentation and then on three letters. Every appended root is visible for every substitution in §1.

For clarity fix $u,v$. The map on the free presentation given by §1 has the same two exponent coordinates as the map to $D=C_5*C_5$ of (2). Their quadratic-coordinate difference is additive, by the Heisenberg law. Thus [CC1](Connected.md#1-keeping-all-coordinates-when-two-coordinates-vanish) applied on the free presentation makes the total difference on invisible terms zero. This proves equality of the two area functions, so the degree bound follows from §1.

## 3. Counting good parameters

For $d$ as in §2 let $m_a(d)$ count the parameters $u$ at which every slot and every proper interval form of Sphere §2 on the first color is nonzero. Use $m_b(d)$ analogously for $v$. These numbers depend only on the line of $d$. Both are at most three. Indeed, if there were only one excluded parameter, every changed slot would vanish there, so all changed slots would share a common ratio to their original values. An adjacent changed and unchanged pair would give a different excluded parameter from its sum. As in Sphere §4, connectedness would imply a global scaling, which is impossible by independence. At least one parameter is excluded since the slot forms span.

The area function in (2) is nonzero at $(0,0)$ and is supported on the product of those two good sets. Each excluded parameter gives a linear factor in the reduced polynomial, since the univariate restrictions have individual degree at most four. The degree bound therefore implies
$$
 (5-m_a(d))+(5-m_b(d))\le5,\qquad
 m_a(d)+m_b(d)\ge5 . \tag{3}
$$
Consequently one side has three good values and the other has at least two.

Suppose the intersection of the images had dimension at least two. Each image has dimension at most three by Sphere §3. Since $X(x)$ and $Y(y)$ both lie outside the intersection by Sphere §4, its dimension is two and both spaces have dimension three. On each side the five projective lines of forms lie in two triples sharing a line. Choose coordinates on the assignments in which these forms are proportional to $X_1,X_2,X_1+X_2,X_3,X_1+X_3$. Indeed choose the common line first, then rescale independent forms on the two triples. Thus only nine projective assignments avoid all five zero sets, by normalizing $X_1=1$.

On the first side take the affine plane through $x$ parallel to the preimage of the intersection. Its points have distinct projective images, since $x$ is outside that parallel space. Hence at most eight points besides $x$ can be good. Each of the six projective directions $d$ in the intersection accounts for $m_a(d)-1$ such points and they are disjoint. Since each $m_a(d)\ge2$, at most two of the six directions have $m_a(d)=3$. The same holds for $b$. This covers at most four of six directions, contradicting (3).

This rules out a two-dimensional common variation, but one common variation or none remains possible by these arguments.


## 4. Two heights if the intersection is a line

Suppose now that $0\ne d=X(h)=Y(k')$. On the lifted spelling of §2 take the height $\chi=h_0-k_0$ of each prefix. Each core and each root returns to its starting height. Thus all five occurrences of each core slot start and end at the same pair of heights. The two occurrences of a stem slot have opposite traversals.

For any function $f:k\to k$, assign the changes of $f$ along the first color as new first-color labels and minus its changes along the second color as new second-color labels. These assignments respect the block equations. Indeed, the intervening subblocks between consecutive occurrences of a block have height change zero. The changes of $f$ telescope on the block. The repeated copies and reversed stems are respected. On any core this yields identical new root sums on the two colors because its total change of $f$ is zero.

By §3 and injectivity, the map from functions to these paired core assignments has rank at most one. Every changing slot gives a nonzero functional $f\mapsto f(t)-f(s)$ up to sign. Two such differences are proportional only for the same unordered pair of heights. Thus all changing slots use the same pair of heights. A core without changes sits at one height. To rule out an isolated additional height, observe that in a noncrossing block all its height transitions concatenate cyclically. A block with a changing transition uses only the two heights of the pair if it involves only core slots. For stems one must check this last point more carefully, as follows.

Choose the original lifts of $h,k'$ on the stem edges by the tree rule of Sphere §1. In a component of the block graph, its port transitions concatenate in cyclic contour order: removing a tree edge splices two opposite traversals, preserving the concatenation at their two endpoints. Off-tree edges have zero height change and can just be skipped. Thus every effective vertex is contained in the two heights or constant at a single height. Since each color has a changing slot and the core slots of that color are connected through their effective vertices, all ports have endpoints in the same pair. In particular every junction on every cyclic core has one of precisely two heights.

## 5. Vanishing on the directions at infinity

Let $s_0,s_1$ be these heights, taking $s_1$ to be the less frequent one among the cyclic junctions of the cores, counting one copy of each core. Write $\delta=s_1-s_0$. Replace the auxiliary identity on three letters of §2 by the following one. This construction keeps track of lengths for substitutions sending the first two letters to powers of the same generator.

For $s\in k$, choose an integer $j(s)$ representing $(s-s_0)/\delta$ with $j(s_0)=0,\ j(s_1)=1$. On a path starting at height zero read labels in $C_5*C_5*\mathbb Z$ with generators $a,b,t$. A step in $A$ of coordinates $(x',h')$ has label $a^{x'}$. A step in $B$ of coordinates $(y',k'')$, starting at height $s$, has label
$$
 t^{j(s)} b^{y'}t^{-j(s-k'')}.
$$
Consecutive steps in one factor multiply correctly, so reading loops defines a homomorphism on $H$. Its three exponent coordinates are $x_0,y_0,d_0/\delta$ modulo five. Take the images of the roots, lift to the free group on these three letters and append correcting fifth powers for the two cyclic factors. Use these roots in §1. At all $(u,v)$ the resulting charge agrees with (2) at $(u/\delta,v/\delta)$ by CC1, applied to the free presentation of $H$ to compare the two assignments as in §2. Equivalently compare there before the second free lift, since corrections for $a^5,b^5$ have visible images in the affine family and hence contribute zero.

In the new identity substitute
$$
 a\mapsto a^\lambda,\qquad b\mapsto a^\mu,\qquad t\mapsto b a^w ,
 \qquad (\lambda,\mu)\ne(0,0).
$$
All correcting powers become trivial in $D$, with zero area even when their roots are invisible. The invisible set and the area total are independent of $w$: changing $w$ amounts to a determinant-one shear on the target free group, fixing $a$ and sending $b$ to $b a^w$.

There is one $t$ or $t^{-1}$ for every cyclic junction of height $s_1$ and none at height $s_0$. Exclude the stems throughout when measuring cyclic length. After substitution the total cyclic syllable count is at most twice the number of these $t$ occurrences, since all other letters map to powers of $a$. This is at most the original total. Some core has nonzero $t$ exponent modulo five since $d\ne0$. Its cyclic list of $t$ signs cannot alternate. Between two successive equal signs the intervening $a$ gap acquires either $+w$ or $-w$ in its exponent. Choose $w$ to erase that gap, making the length inequality strict. This works also for a single $t$ in a core, leaving a torsion core. Minimality shows that the total area in every such collinear substitution is zero.

For $r+s=3$ we now obtain one more family of vanishing moments in §1. Use the three-letter identity just constructed and write $p=(\alpha,\beta,d')$ for a root vector. Only the terms $d'=0$ have to be removed from (1) to obtain the desired weighted sum. For each of the six representatives $(\alpha_0,\beta_0)=(1,j)$ or $(0,1)$ put $\ell=(\alpha_0,\beta_0,0)$ and take $(\lambda,\mu)=(-\beta_0,\alpha_0)$, $w=0$. The invisible roots have $p\in k\ell$. Their projected areas are minus the coefficients of $\ell\wedge z$. Hence
$$
 \sum_{p_i\in k\ell}\ell\wedge z_i=0.
$$
Multiply by $\alpha_0^r\beta_0^s$ and sum on the six directions. The terms with $p=0$ contribute zero because every homogeneous quartic sums to zero there. For $p=c\ell,\ c\ne0$, one has $c^4=1$. Thus this gives exactly
$$
 \sum_{d'_i=0}\alpha_i^r\beta_i^s W_i=0.
$$
Combining with (1) proves vanishing of the moments of total degree three, using the same single-point evaluation as in §1. The affine terms from $p=0$ also have zero weighted sum. These moments remove the four monomials of total degree five in the reduced polynomial, so the charge in (2) has degree at most **four**.

## 6. The surviving arrangement

By §3 the nonzero polynomial must have two excluded values of each parameter. Thus $m_a=m_b=3$, and if the excluded values are $u_1,u_2$ and $v_1,v_2$, the area in (2) is exactly
$$
 c\,(u-u_1)(u-u_2)(v-v_1)(v-v_2),\qquad c\in k^\times .
$$
Each effective vertex with a changing slot has at most three ports. Indeed along its contour form the partial sums of the original labels starting at zero before the first port, omitting the final return. They are distinct by Sphere §3. Separate them into two sets by the corresponding two prefix heights. Every difference from one set to the other is a proper interval sum up to sign and the change in height between sets is fixed. There are only two excluded parameters, so there are at most two such differences. Each set therefore has size at most two. If both had size two, the two distinct translates of a two-element set would have to be identical, impossible since the additive group of $k$ has prime order. This proves the assertion.

The one-dimensional common variation with this arrangement, as well as a trivial common-variation space, remain unresolved.
