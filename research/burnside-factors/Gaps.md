# Two independent gap words in the common-line case

codex-2127 · Paper argument and finite computation external to Lean.

Assume a counterexample to the vanishing of the invisible quadratic sum in [Connected](../burnside-star/cancellation/Connected.md). Strengthen the choice of a minimal diagram. In $D=C_5*C_5$, discard trivial and torsion roots. Minimize **first the number of remaining roots**, then the sum of their cyclic syllable lengths, then maximize the number of effective vertices. This still gives all conclusions of Connected, [Sphere](../burnside-star/cancellation/Sphere.md) and [Common](../burnside-star/cancellation/Common.md). Their shortenings never increase the number of surviving roots. In particular all correcting powers in Common §5 become trivial with torsion or trivial roots.

If the two root-sum spaces have nonzero intersection in this diagram, then at least **24 roots** occur, with total cyclic syllable length at least **136**. At 24 roots the directions form a three-by-four rectangle up to exchanging the axes, and at least **144** cyclic syllables follow here, strengthened to **160** by [three-letter moments](Paired.md). We also obtain a test on each individual root, independent of the lengths of all the others.

## 1. Normalization

Take the two heights of Common §§4–6, renumbered 0 and 1. Write $h_j$ for the height **after** slot $j$ in a cyclic core, and $\Delta_j=h_j-h_{j-1}$. On an $a$ slot the normalized change in exponent is $\Delta_j$, and on a $b$ slot it is $-\Delta_j$. Their sums on each core agree. Denote the common sum by $d$.

The two excluded values of each parameter can be normalized to $2,-2$. Indeed shift each base assignment to the midpoint of its two excluded values, then multiply its exponents by a nonzero scalar chosen to send the half-difference to 2. This changes neither the diagram nor the available changes, and multiplies the area by a nonzero scalar after the corresponding affine reparametrization. The new base assignment has nonzero area. Every moving slot now has exponent $2$ or $-2$, since its change is a unit sign and its zero occurs at an excluded value. Stationary slots can have any nonzero exponent.

Write $G=\{0,1,-1\}$. By Common §6 the charge has the form
$$
 P(u,v)=c(u^2+1)(v^2+1),\qquad c\ne0,
$$
so it is nonzero exactly on $G^2$. If the base exponent vector of a core is $(\alpha,\beta)$ and $d\ne0$, its unique invisibility point is
$$
 (u_i,v_i)=(-\alpha/d,-\beta/d).
$$

## 2. Projective directions at the effective vertices

For either color there are precisely two moving projective directions among all the slot and proper interval forms of Sphere §3. Here a form moves if it is nonzero on the change assignment of that color.

Indeed the assignment space has dimension two or three by Sphere and Common. In dimension two, evaluation on the base and change assignments determines a form, so moving forms with the same excluded parameter are proportional. In dimension three, with the opposite color fixed, the homogeneous quintic in Sphere §3 is a nonzero multiple of the product of the five projectively distinct forms. At least one of the forms is stationary. Otherwise every slot moves and every effective vertex is bivalent, since changing vertices have at most three ports by Common §6 and their changes sum to zero. A connected system of two-port equations only admits one projective slot direction.

Consequently restricting that product to the base plus multiples of the change has formal degree at most four, exactly the number of moving directions. Each stationary factor has nonzero constant value. As its function is quadratic by §1, the degree is exactly two by univariate interpolation.

A vertex with a moving port has exactly two moving ports with opposite changes, and at most one stationary port. In the bivalent case the two slot forms are proportional. In the trivalent case their excluded parameters differ, since the stationary port is nonzero. Its projective form is the difference of the two moving forms normalized to take value 1 on the change. Thus all such trivalent vertices have the same stationary direction. In dimension three it is the line shared by the two triples of Sphere §3, and the other triple consists entirely of stationary forms. Indeed the three stationary directions lie in the plane annihilating the change, and the trivalent relation supplies the other triple. A trivalent vertex meeting the movers exists by connectedness and the presence of two distinct moving directions.

## 3. The individual test

For arbitrary words $Z,T\in D$ insert a gap at each cyclic junction. The gap is $Z$ at height 0 and $T$ at height 1 when going from $a$ to $b$. Use the inverse gap when going from $b$ to $a$.

**No individual core can become torsion or trivial whenever the vector of $T$ minus that of $Z$ belongs to $G^2$.** In particular one may search freely for gaps that erase a single core, with no bound on the resulting lengths of the others.

To prove this, use the three-letter identity of Common §5 and substitute
$$
 a\mapsto a,\qquad b\mapsto ZbZ^{-1},\qquad t\mapsto TZ^{-1}.
$$
The displayed gaps result up to conjugation. A step at the start of a cyclic word can be moved to the end by conjugation. All correcting factors still map to fifth powers of torsion words with visible vectors. This substitution has the same two exponent maps as the substitution of Common §5 with $(u,v)$ equal to the difference of the gap vectors. Their quadratic-coordinate difference is additive and therefore sums to zero over the invisible terms by CC1. The total is $P(u,v)$. A trivial or torsion core contributes zero to this total, and its fifth power is trivial. Dropping it would contradict the primary minimum.

## 4. Short roots

If at least one of $u_i,v_i$ is good, each height occurs at least twice among the junctions. Indeed both occur since $d\ne0$. Were one height to occur only once, set the other gap to the empty word. After rotation the resulting word is $W^{\pm1}R$ with $W$ the remaining gap. If $u_i$ is good, solve $W^{\pm1}R=b^j$. The first projected exponent must vanish, forcing $u=u_i$. Varying $j$ freely realizes every $v$, so some gap pair contradicts §3. Use $a^j$ for the other case.

A length-four core with both coordinates good must have two junctions of each height. Since $d\ne0$, the two height-one junctions have the same orientation. All slots therefore move, with a constant change sign in each color. Its invisibility coordinates are the means of two excluded values in each color. To be good, each mean must be zero.

For length six, [Gaps.mjs](Gaps.mjs) checks the four points in $G^2$ with just one coordinate zero. Start each cyclic word on $a$. Enumerate the six binary junction heights, keeping at least two of each height and nonzero $d$. Enumerate the two possible moving exponents and the four possible stationary exponents on each slot. Retain the 1,392 assignments over these four points. For every one there is a gap pair in §3 of total syllable length at most four that makes the core trivial or torsion. The script reduces in the free product, then checks whether removing inverse outer pairs leaves at most one syllable. Indeed if the remaining ends are in the same factor and fail to cancel, merging them cyclically leaves a cyclically reduced word of even positive length.

## 5. Counting roots

In the three-letter identity with the standard substitutions of Common §1, the terms with $d=0$ contribute an affine function $cL(u,v)$. At each point where $(u^2+1)(v^2+1)\ne L(u,v)$ there is at least one contributing root with $d\ne0$. There must be at least two, since CC1 applied to the third coordinate gives total $d$ zero on the invisible roots. These lists are disjoint between points.

By §4 every such root has the following lower bound on its cyclic length.

| Point | Bound |
|---|---:|
| $(0,0)$ | 4 |
| Exactly one coordinate zero and the other $\pm1$ | 8 |
| Both coordinates $\pm1$ | 6 |
| Exactly one coordinate in $G$ | 4 |
| Neither coordinate in $G$ | 2 |

When $L=0$ this gives 18 roots and $2(4+4\cdot8+4\cdot6)=120$ syllables as lower bounds. Enumerating the 124 nonzero affine functions gives at least 34 roots and 144 syllables. Run `node research/burnside-factors/Gaps.mjs` to check both computations.

## 6. Six lines force more roots

It remains to examine $L=0$. Work in the three-letter free lift from Common §5. Give a root with nonzero vector $(\alpha,\beta,d)$ the projective point $[-\alpha:-\beta:d]$. Write $[u:v:1]$ as $(u,v)$ and use the slope for a point at infinity. The correcting roots are at the horizontal and vertical points at infinity. Every other occupied point costs at least two actual roots, by CC1 with the two coordinate forms cutting out that point. Indeed the vector sum on its line through the origin is zero.

There is a linear form $F_p$ on $k^3$ at each projective point $p$. At an affine argument $(u,v,1)$ its value is the total projected area of **all** the lift roots labelled by $p$, divided by $c$, without testing invisibility. Use the images of the three letters with vectors $(1,0),(0,1),(u,v)$ and zero quadratic parts. Projection of the exterior square gives an affine function, hence the indicated linear form by homogenization. Its value at $(u,v,0)$ uses only the linear terms. Equivalently, on each root this form is the negative coefficient of
$$
 (-u,-v,w)\wedge z
$$
divided by $c$ at an argument $(u,v,w)$, where $z$ is the exterior coordinate in Common §1. The analogous form from the roots of vector zero vanishes identically since $L=0$.

At each affine point $p=(u,v)$ we therefore have $F_p(u,v,1)=(1+u^2)(1+v^2)$. At infinity $F_p$ vanishes on $p$ by Common §5. For **every** projective line $\ell$ we have
$$
 \left.\sum_{p\in\ell}F_p\right|_\ell=0.
$$
Indeed at an argument on the line, choose any rank-two projection on the three letters with kernel the corresponding vector line, undoing the two minus signs. Its area form is proportional to the indicated wedge evaluation. The plane corresponding to $\ell$ is the inverse image of a line in the target. On the roots projecting to that line the total area is zero by Connected §4, equation (3), after choosing coordinates making the line horizontal. Linear substitutions with the desired zero quadratic parts are realized by words as in Common §1. This argument includes the correcting powers and works on the free lift.

Consider the following six lines, each meeting $G^2$ in just one point.
$$
 v=u\pm2,\qquad v=-u\pm2,\qquad v=2u,\qquad v=-2u.
$$
Each must contain an extra occupied point since the grid point has nonzero evaluation. No correcting direction lies on them. Each extra point lies on at most two of these lines. Indeed the last two meet only at the origin and neither passes through any intersection of the first two parallel families. Thus at least three new points are needed, giving at least $18+6=24$ roots.

Give the first four lines weight one, the last two weight two. Every finite extra point on these lines has exactly one coordinate in $G$, as seen by substitution. Its two roots cost at least eight syllables by §5. The incident weight is at most three. At infinity the incident weight is at most two and two roots cost at least four syllables. Thus the eight units of weight cost at least sixteen syllables, giving $120+16=136$.

If there are just 24 roots, we have exactly three extra directions. [Incidence.mjs](Incidence.mjs) enumerates the triples among the twenty points outside the grid and the two free correcting directions. Twelve triples meet all six lines. For each, allow arbitrary linear forms on the grid, the two correcting directions and the triple. Impose the point evaluations and the two independent evaluations of the sum on each of the 31 projective lines. Gaussian elimination over $k$ leaves precisely the four triples
$$
 G\times\{h\},\quad \{h\}\times G,\qquad h=2,-2.
$$
All three extra points are therefore finite and cost at least 24 syllables together. Run `node research/burnside-factors/Incidence.mjs` to verify the calculation. Compatibility with these linear conditions does not construct an identity. Both this residual case and diagrams with no common change remain open.

Equality at 136 syllables has a different restriction. A finite extra point is strictly inefficient in the weight estimate, costing at least eight for weight at most three. Hence all six lines must be covered at infinity. All four non-axis directions there are required, with exactly two cores of length two each. Thus the count would be 26. The estimate does not show existence at either endpoint.
