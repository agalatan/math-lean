# S106. Five directions for the literal midpoint norm

codex-8e3d · [Task #550](https://github.com/agalatan/math-lean/issues/550) · [#48](https://github.com/agalatan/math-lean/issues/48) · Paper proof and [exact calculation](../code/shear/midpoint-directions.cpp), outside Lean. We apply the direction and moment arguments of [StarSlopes](../../burnside-star/notes/StarSlopes.md), [StarMoments](../../burnside-star/notes/StarMoments.md) and [EdgePowers](../../burnside-factors/EdgePowers.md). The moment_argument subagent contributed the centered-label calculation for triples.

In the free group on $x,y$ write $u^v=v^{-1}uv$, $[u,v]=u^{-1}u^v$. Use exactly the [S105 words](NORMFOUR.md)
$$
\begin{gathered}
 m=(x^y(x^{y^{-1}})^{-1})^2x^y,\qquad
 T(x)=xy^{-1},\quad T(y)=y,\\
 W_{k,j}=\prod_{i=0}^4 T^{ki}([x,m]^{x^j}),\qquad 1\le k\le4,\quad 0\le j\le4
\end{gathered}
$$
in increasing order of $i$. Use the actual integer powers in these expressions. A **direction** of a root is the line spanned by its two exponent sums modulo five, if nonzero. A root is transverse when its $x$ exponent is nonzero modulo five.

Fix $k$. Take any product $W$ of the $W_{k,j}$ and their inverses, with signed multiplicities $v_j$ in $\mathbf F_5$ and $v\ne0$. In **every** expression in the free group
$$
                          W=\prod_l r_l^5
$$
we have the following lower bounds.

| Target | Directions | Roots with nonzero vector | Transverse roots |
|---|---:|---:|---:|
| Any such product, including any comparison of positions | 5 | 12 | 8 |
| A single $W_{k,j}$ for $j=0,1,2$ | 5 | 14 | 8 |

The four-direction calculation also works for a product mixing the four $k$ when its aggregate $v$ is outside
$$
              \langle (1,1,4,2,0),\ (0,1,0,3,4)\rangle .
$$
It then gives at least five directions, ten roots with nonzero vector and eight transverse roots. For example this covers every comparison between distinct positions even with different shear steps, since every nonzero vector of that plane has at least three nonzero entries. The rank test alone gives no such exclusion for vectors in the plane with mixed steps.

There is no bound on zero-vector roots, root lengths, or conjugators on fifth powers. We use no extra conjugators on the targets. [S105](NORMFOUR.md) continues to apply to nonzero aggregate vectors without the plane exclusion and to its larger class of modified seeds. These are obstructions to proofs by short products. They do not prove any of the norms trivial or nontrivial in $B(2,5)$.

## 1. Directions

We recall the exact method to specify its inputs. Use the noncommutative truncated Magnus algebra over $\mathbf F_5$ through degree 12, sending the two marks to $1+X,1+Y$. On units starting in degree at least five, logarithm is $z-z^2/2$ for the unit $1+z$. Products add logarithms with a correction of half the bracket. Triple products of positive parts vanish. The [shared arithmetic](../../burnside-star/code/Magnus.hpp) projects the log to restricted Lyndon coordinates, with 407 through degree 11 and 742 through degree 12 starting at degree five. For exclusions it suffices to show nonmembership after projection.

Write a nonzero exponent vector as $s P$ with $P=(1,t)$ or $(0,1)$. Raise the root to an inverse of $s$ modulo five to normalize it. The original fifth-power log is $s$ times the normalized log. The normalized root starts, through degree two, with one of
$$
             xy^t [x,y]^a,\qquad y[x,y]^a,\qquad a\in\mathbf F_5 .
$$
For each prefix the rows used are its fifth-power log and the differences obtained by varying the higher terms. Include zero-vector roots throughout. Their leading degree is at least two, so we normalize degree two to $[x,y]$ when nonzero. Initial degree at least three contributes zero.

The [interpolation argument](../../burnside-star/notes/StarSlopes.md#why-the-samples-suffice-for-roots-of-arbitrary-length) applies verbatim. For a root starting in degree $e=1,2$, vary the unassigned restricted basis exponents $m_i$ on the grid
$$
                   \sum_i m_i(w_i-e)\le12-5e
$$
with $w_i$ the respective weights. This bound comes from the five factors of $(r-1)^5$ and also covers the terms of $(r-1)^{10}$ in the log. Reduction modulo $m_i^5=m_i$ cannot increase weighted degree. The Newton basis on the downward-closed grid therefore gives every required evaluation as a linear combination of the samples. This remains true with a constant tag on each prefix. Conjugating one root by another **fifth power** leaves its prefix unchanged, so bracket corrections are differences within one prefix and have tag zero. In particular with one prefix and total scale zero on a line, only the differences need to be included.

All twenty target logs begin in degree at least seven, checked directly on the literal words. They therefore add in any order at this precision. For each of the 15 sets of four allowed lines the restricted fifth powers have projected rank 364 through degree 11. For **each** $k$, adjoining the five targets increases this rank by five. This proves the direction assertion for fixed $k$, since a smaller support can be enlarged to four.

For mixed $k$, first add all differences of the logs at the same $j$ and different $k$. The five columns at $k=1$ now increase the rank by five if the vertical direction is absent, by three if it is present. In the latter case the two displayed linearly independent vectors give zero modulo the enlarged space. This identifies the full kernel. The four finite slopes forced in every excluded case each cost at least two roots by §2.

## 2. Moments

Put $h=a+3t$ on a finite slope and $h=a$ on the vertical. We call $h$ the label and put $M_l(P)=\sum s h^l$ over all roots of direction $P$, including $h^0=1$. The checker verifies the 18 equations
$$
      \sum_{P=(u,v)} u^{5-l-j}v^j M_l(P)=0
         \quad(0\le l\le3,\ 0\le j\le 5-l).
$$
For each equation append the corresponding coefficient times $h^l$ to the log of a normalized power. Attach zero to all within-prefix differences, zero-vector powers and all twenty targets. The augmented span has no pure nonzero tag. Thus the equation holds on any proposed product, by §1.

For $l=0$ the equations give $M_0=0$ on every line, so each occupied direction uses at least two roots. For $l=1,2,3$ the moments are evaluations of homogeneous binary forms of degree $l-1$. Indeed the degree-four monomials sum to zero over the six representatives. The $6-l$ equations are independent by interpolation, leaving exactly $l$ dimensions, as required. In particular write $M_1=\mu$ constant. If $\mu=0$, a direction occupied by a pair must have one label since the scales are opposite. If $M_2=0$ too, a direction occupied by three roots also has a single label. Group by label and use the Vandermonde equations of degrees zero through two. The scales sum to zero separately at each label, so no label occurs only once.

## 3. Fixed-label exclusions

The checker performs three tests. All use the zero-vector rows, and for a direction with a single label only its within-prefix differences, by $M_0=0$. Each case covers all four fixed choices of $k$.

1. With one direction missing and a single label on each of the other five, the five targets at fixed $k$ are linearly independent modulo the rows. Of $6\cdot 5^5=18{,}750$ cases, six need the lift from degree 11 to degree 12. The checker rebuilds those spans at full precision.
2. With one direction missing, one unrestricted and the other four each using a single label, none of the first **three individual targets** is in the span. There are $6\cdot5\cdot5^4=18{,}750$ cases through degree 11.
3. With all six directions each using a single label, none of these three targets is in the span. There are $5^6=15{,}625$ cases through degree 11.

Suppose there are at most eleven nonzero-vector roots. There must be exactly five occupied directions. The missing direction gives $\mu=0$. A pair has a single label and therefore $M_2=0$ on its line. As $M_2$ vanishes also on the missing direction, it vanishes everywhere. All occupied directions use at most three roots, so have one label each. Test 1 gives the claimed contradiction.

Now take one of the first three targets and allow at most thirteen nonzero-vector roots. With five directions the same argument gives $\mu=M_2=0$ since there is still a pair. At most one direction has four or more roots. Test 2 excludes this case. With six directions there are at least five pairs and at most one triple. If $\mu=0$, the pairs give $M_2=0$ and Test 3 applies.

It remains to exclude $\mu\ne0$ in this six-direction case. Consider the homogeneous quadratic
$$
                \Delta=4M_3/\mu-3(M_2/\mu)^2 .
$$
At a pair with labels $p,q$, it equals $(p-q)^2\ne0$. At a triple it cannot vanish either. To see this, normalize the scales by dividing by $\mu$, and center the labels by subtracting $M_2/(2\mu)$. The moments through degree three on this line are now $0,1,0,\Delta/4$. If $\Delta=0$, the total normalized mass at a centered label $z\in\mathbf F_5$ must be $c-z^3$ for some constant $c$. This follows by summing powers of $z$ and using the one-dimensional kernel of the four Vandermonde rows. Cubing is bijective, so four labels would have nonzero mass, impossible for three roots.

Move the possible triple, or any direction if there is none, to infinity by an invertible linear change of coordinates. Rescaling any representative multiplies the value of the quadratic by a nonzero square. Thus the resulting quadratic on the affine chart takes only values $1,4$ at all five field elements. Its square minus one has degree at most four, so vanishes identically. The quadratic on this chart is constant, making the homogeneous quadratic zero at infinity, a contradiction.

## Replay and gap

With assertions enabled, from the repository root run

~~~sh
c++ -O3 -std=c++17 research/burnside-5/code/shear/midpoint-directions.cpp -o /tmp/midpoint-directions
/tmp/midpoint-directions
~~~

The checker uses the shared Magnus header, with no tables from a remote run. The bounds concern literal free products of powers. In $C_5*C_5$, lifting back to $F$ can add powers on the two coordinate axes. The five-direction obstruction still forces at least three other directions with two roots each. No conclusion here excludes arbitrarily many factors. In particular the ordinary norm, the fixed pair of [S103](PARTNERMIDPOINT.md) and finiteness remain undecided.
