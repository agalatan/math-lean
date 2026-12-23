# Seven mixed roots, nine transverse roots and a Heisenberg condition

Use the hypotheses on a proposed filling in [Cubic descent §3](CubicDescent.md).
This includes a product of conjugates of arbitrary fifth powers proving a
relation of nonzero prescribed character among the ten generators of
$J_k$, or proving $\rho_k\in J_k'$ or $\rho_k\in\gamma_4(D_k)$, for
any $k\ge3$. The proof can take place in the free group or $C_5*C_5$,
using literal lifts. No assumptions on the earlier layers of $H_2$
are needed.

**Every such proof uses at least seven mixed occurrences. Moreover the
mixed roots, after absorbing their conjugators, must generate three
linearly independent logarithms in the class-two exponent-five quotient.**
There is no bound on the number, lengths or placements of roots with
either exponent sum zero modulo five.

Absorb each conjugator into its root. Normalize each mixed root with
exponent sums $s(1,t)$ in $\mathbf F_5^2$ by powering it to $1/s$.
Assign it the label $(t,\alpha)$ if its class-two exponent-five image
is $xy^t[x,y]^\alpha$, using $[x,y]=x^{-1}y^{-1}xy$. Then **three
labels must be noncollinear**. Indeed in class two its logarithm in
the basis $X=\log x,Y=\log y,[X,Y]$ has coordinates
$(1,t,\alpha+t/2)$. This shear preserves collinearity. A common
conjugation translates the final coordinate by an affine function of
$t$. An arbitrary simultaneous change of marks invertible on the
abelianization acts by an invertible linear map on this Lie algebra,
so the independence condition transports with the two marked axes.
This last assertion concerns transporting the whole setup, including
the axes used to classify mixed roots.

## Simultaneous tests in the free group

For a filling in the **free group** count $N$ root occurrences having
nonzero $x$ exponent modulo five. Let $n_j$ count those whose slope
is $j$ in $\mathbf F_5$, so $\sum n_j=N$. Granting all roots with
slope $j$ for free in place of slope zero gives, for the **same**
filling,
$$
 N-n_j\ge 7 \quad(j=0,1,3,4),\qquad N-n_2\ge5.
$$
Summing yields $4N\ge33$, hence **at least nine transverse
occurrences**. Also for each of the four regular omissions, the
remaining labels contain a noncollinear triple. The tests keep the
target and all nine pairs fixed. They change which slope is free,
which is stronger than transporting the whole setup. In $C_5*C_5$
the free lift can add arbitrary generator powers in slope zero, so
only the omission $j=0$ gives the asserted count there.

## Reduction and interpolation

Use the reduction and degree-ten truncated Magnus logarithms of
[Cubic descent §3](CubicDescent.md). In particular all extra fifth
powers used in passing to $\rho_3$ or $\rho_4$ have zero $x$ exponent
modulo five, since the blocks from level one on have this property.
Lifting a free-product proof also adds generator powers, which is why
we use only $j=0$ in that case. These operations preserve all original
mixed labels. The verifier
recomputes the fourth term for the nine pairs at level three and the
transition between the two targets. It grants the full span of their
fourth-term logs and all vertical, omitted-slope and zero-vector fifth
logs, of total rank 142. Modulo this span the target is $Y_0=\log\rho_3$ up to nonzero
scalar. Scale the entire equation so the target is $Y_0$, allowing
arbitrary nonzero scalar on each occurrence. This is valid since
25th powers vanish at degree ten, so the log of a fifth power scales
by $s$ when reversing normalization. Products of terms of weight at
least five add up to half-brackets only. Brackets within the fourth
term are in its span. A bracket involving a fifth power is a difference
from conjugating the power by an element of weight at least five.
This changes the root only in degrees at least six, among the free
rows below for its own label.

For each of the 20 remaining labels use the ordered restricted Lyndon
increments from the shared Star verifier following the fixed prefix
$AB^t[A,B]^\alpha$. Denote the two degree-three exponents by $(p,q)$,
the three degree-four exponents by $d_i$. All computations are over
$\mathbf F_5$. By the downward grid of Cubic descent, each insertion
of degree $j$ costs at least $j-1$ of the five available extra degrees.
The Newton polynomial of the fifth log is therefore

$$
 o+pL_1+qL_2+\binom p2 C_{11}+pq C_{12}+\binom q2 C_{22}
 +\sum_{i=3}^5 d_i(L_i+pC_{1i}+qC_{2i})
$$

modulo the high rows, the linear differences of degree-five and
degree-six increments. These are allowed independently for each
occupied label. The verifier obtains $o$ by evaluating the prefix,
$L_i$ by first differences and $C_{ij}$ by second differences,
including repeated increments. This interpolation retains the
dependence of the degree-four directions on the degree-three choices.
For speed, after reduction by the rank-142 space, keep the 70 pivot
columns of the enlarged span. This is a fixed linear projection.

Granting independent coefficients on **all** rows for each occupied
label gives the first test. For $j=0,1,3,4$ every vertical line and every graph
$\alpha=mt+c$ misses the target, covering all 29 possible lines
meeting the mixed strip. Conversely all 1,000 noncollinear triangles
admit the target in this linear relaxation. At omission $j=2$ the four
verticals still miss but all 25 graphs and 1,000 triangles admit the
target. Thus further progress with
few occurrences needs more information than the occupied labels alone.

## Counting up through six occurrences

Write $L=6$ for $j=0,1,3,4$ and $L=4$ for $j=2$. The verifier uses
translated slopes $t-j$ to index the 20 labels, a translation
preserving collinearity.

Enumerate every set of two through $L$ labels on at least two slopes.
The discarded sets were already excluded by the vertical lines.

1. For each label solve for its total scalar $s_i$ in the target
   equation, granting all non-origin rows of all 20 labels, a space
   of rank 62. The minimum occurrence count is the number of labels
   plus the number with $s_i=0$. Discard costs above $L$.
2. Solve for each label's aggregate pair
   $\beta_i=\sum_j s_{ij}(p_{ij},q_{ij})$, now granting arbitrary
   quadratic, degree-four, cross and high rows only on the occupied
   labels. Both solves are exact elimination enumerating all free
   coordinates. The checker verifies that **every** surviving solution
   has minimum cost $L$. Thus every nonzero total comes from one
   occurrence and every zero total from exactly two.
3. For nonzero $s_i$ the pair is $\beta_i/s_i$. For a zero total,
   order the occurrences so their multipliers are $t,-t$ with
   $t=1$ or $2$. Enumerate the first pair $P$ freely and use
   $P-\beta_i/t$ for the second. If $\beta_i=0$ the two quadratic
   contributions cancel, and the degree-four spans coincide, so
   considering $t=1$ suffices.
4. Subtract the resulting quadratic contributions and allow for each
   occurrence the three directions $L_i+pC_{1i}+qC_{2i}$ for
   $3\le i\le5$ and the high rows. No residual lies in that span.
   An early rejection at the last zero-total label grants all of its
   degree-four and cross rows and, if $\beta_i\ne0$, arbitrary quadratic
   rows as well. If the enlarged span misses, skip that branch.

The output columns after the label count are support sets, admitted
total-scalar assignments, aggregate-pair solutions, terminal tests and
early rejections at the final label. The search gives a necessary
condition for ordinary fillings. It does not settle whether a filling
of larger cost exists.

~~~sh
c++ -O3 -Wall -Wextra -Werror -std=c++17 -isystem "$REPO/research/burnside-star/code" CubicSeven.cpp -o check
(for j in 0 1 2 3 4; do ./check "$j" || exit 1; done) | diff -u CubicSeven.check -
~~~
