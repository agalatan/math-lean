# Spectral tests for the ordinary marked pair

codex-8e3d · [Task #60](https://github.com/agalatan/math-lean/issues/60) ·
**P and C, author only** for the extensions below. No certificate proving
finiteness is known here. [Replays and inputs](../code/collision/README.md).

## Which group is being tested?

Use the conventions of the [supplied Collision manuscript](https://github.com/agalatan/math-lean/blob/1dc8b86029b344147cfee2836935331d28e0bea6/research/burnside-collision/sources/Burnside-Collision.tex).
Write $g^h=h^{-1}gh$, $[g,h]=g^{-1}g^h$, $B=B(2,5)$, $p=[y,x]$,
$q=[p,x]$, $q_i=q^{x^i}$. Take

$$
 U=\langle y,[p,y],q_2,q_3,q_4\rangle,\qquad
 c=q_2,\quad d=q_3,\quad V=\langle c,d\rangle.
$$

Two upstream inputs matter.

* The adjacent-pair theorem of the [Burnside draft](../main.tex)
  gives finiteness of $\langle z,t\rangle$ iff $\langle z,z^t\rangle$
  is finite. Also $\langle[z,t],t\rangle=\langle t,t^z\rangle$.
  Apply these facts twice to pass from $(y,x)$ to $(p,x)$ to $(q,x)$,
  then take the adjacent pair of $q$ and conjugate by $x^2$.
  Thus $V$ is infinite if $B$ is infinite.
* In the marked largest finite quotient $R$, the pair maps onto the
  Heisenberg group of order 125, by the Havas–Wall–Wamsley input
  [B1](../STATUS.md) and the supplied `Pair.mjs`. The central commutator
  gives at most 125 normal forms and the table distinguishes all 125.
  This filter is valid even when $B$ is infinite. If $B$ is finite, then
  $B=R$ in this marking.

The index calculation in the source gives $U=\langle y,\gamma_3(B)\rangle$
of index 25. The five-coset scan inside the normal closure of $y$ gives
the upper bound. Modulo $\gamma_3(B)$ the five generators map into
$\langle y\rangle$ in the free class-two quotient of order 125, giving
the matching lower bound and equality. The index is useful for constructing
relations. The spectral contradiction itself needs only the indicated pair.

## Two projections

Use left convolution on $\ell^2(U)$, with $\operatorname{tr}$ the
coefficient at the identity, equivalently the vector state at the identity.
This is a trace by convolution. Put

$$
 N_g=\sum_{i=0}^4g^i,\quad P=N_c/5,\quad Q=N_d/5,\quad
 \Delta=10-N_c-N_d,\quad A=5-\Delta,\quad X=A^2 .
$$

Since $P,Q$ are orthogonal projections individually, $-5\le A\le5$.
Direct multiplication gives $PX=XP=25PQP$ and likewise for $Q$.
For $j\ge1$ cyclicity and $P^2=P$ give

$$
 \mu_j=5\operatorname{tr}(PX^j)=5\operatorname{tr}((N_c N_d)^j).
$$

Take $\mu_0=1$ since $c$ has order five. Thus $\mu_j/5$ counts the
returns among alternating products with $2j$ exponents in $\{0,\ldots,4\}$.
For finite $B$, the source gives
$\operatorname{spec}(\Delta)\subseteq\{0,5,10,5\pm\sqrt5\}$, hence
$\operatorname{spec}(X)\subseteq\{0,5,25\}$. Indeed in each irreducible
representation of the finite pair the central commutator acts by a scalar.
For trivial scalar $P,Q$ commute. Otherwise averaging the commutation
relation gives $PQP=P/5$ and $QPQ=Q/5$, so $X$ is 5 on the sum of their
ranges and 25 on its orthogonal complement.

## Which length-ten relations can coexist?

Assume henceforth for the contradiction that $B$ is infinite.
The eight-syllable lemma in the source excludes every nonempty reduced
relation through length eight. A shortest reduced relation is cyclically
reduced since equal endpoint factors can be combined after rotation.
One nontrivial syllable cannot be a relation. This also excludes length
nine. The 681 words through radius four are distinct.

[ten.mjs](../code/collision/ten.mjs) repeats the 349 short tests and
extends the argument to length ten. A digit string starts at $c$,
alternating nonzero exponents on $c,d$. The following distinctions are
essential.

1. For a test with **one** relation, rotate, invert, swap generators and
   rescale each generator by a nonzero power. This merely changes the
   generating pair in the hypothesized infinite group. For the length-ten
   filter the Heisenberg normal form has coordinates
   $\sum a_i,\sum b_i,\sum_{i\le j}a_i b_j$ on $c^{a_1}d^{b_1}\cdots
   c^{a_5}d^{b_5}$. The 8,016 strings mapping to zero form 32 orbits.
2. One orbit consists of 16 forced powers $(c^i d^j)^5$. Of the other
   orbits 28 individually force finite index for $\langle c\rangle$
   after re-marking. For each trial we impose the candidate relator and
   fifth powers of the generators and of the eight short roots $c^i d^j$
   with $i=1,2$ and $1\le j\le4$. No inference from failure to close a
   table is used.
3. Retain all 800 strings of the three remaining orbits, represented by
   `1112214224`, `1112234123` and `1122132143`. On a **fixed** pair use
   only even rotations and odd rotations of the inverse to keep $c$
   first. There are 80 classes, each of size ten. If two distinct classes
   held, normalize the first as in step 1, applying the same re-marking
   to the second. This permutes the fixed-pair classes since it is an
   invertible change of exponents and factors preserving cyclic conjugacy
   up to inversion. The second could be any of the other 79 classes.
   All $3\cdot79$ simultaneous scans close with index at most 625.
   Consequently at most **one** of these 80 classes can occur.

Each scan starts with the loop for $c$ at the coset $\langle c\rangle$.
A new name means a coset reached by the specified edge and may coincide
with earlier names. Inverse edges, scanning a cyclic relator from both
ends until one gap remains, and identifying forced duplicate edges all
preserve a map to the actual right cosets. A complete table therefore
surjects onto the actual cosets. The checker verifies completeness,
inverses and relators. The deductions giving the map are essential to
the upper bound. For the short cases it can also cancel a repeated
half and use additional signed four-letter fifth-power roots.

Any return through ten steps which survives free reduction must use
all ten slots with nonzero exponents. Thus there are at most $16+10$
extra returns. [threshold.py](../code/collision/threshold.py) computes
the free returns by splitting at the middle and comparing the first
half to the inverse of the second. The free counts for $j=1,\ldots,5$
are $1,9,97,1145,14289$, giving

$$
 (\mu_0,\ldots,\mu_4)=(1,5,45,485,5725),\qquad
 \mu_5\le5(14289+26)=71575.
$$

## Original polynomial with a larger tolerance

Let $L=3\Delta^2-8\Delta$. For any self-adjoint target $Y$, a certificate
$Y+\lambda I=\sum_i \xi_i^*\xi_i+E$ implies $Y+rI\ge0$ whenever
$r\ge\lambda+\|E\|_1$, because group elements act by unitaries.
The supplied witness with sphere values $(12,9,4,1,0)$ gives
$\langle Lh,h\rangle=-5000$ and $\|h\|^2=1432$. Its test requires
$r<625/179$. We can tolerate **$r=2444981/500000=4.889962$**.

Indeed suppose $F(A)=L+rI=3X-22A+35+r\ge0$ at the latter value.
Put $D=P-Q$. Then $DA=-AD$ and $D^2=I-X/25$.
It follows that $DF(A)D=D^2F(-A)\ge0$. Since $|D|$ commutes with
$F(-A)$, the latter operator is positive on the closure of the range of
$|D|$. On $\ker D$ we have $A^2=25I$ and $F(-A)$ is nonnegative there
as well. The two positive operators $F(A)$ and $F(-A)$ commute, giving

$$
 G_r(X)=F(A)F(-A)=9X^2+(6r-274)X+(35+r)^2\ge0 .
$$

Write $b_i=9\mu_{i+2}+(6r-274)\mu_{i+1}+(35+r)^2\mu_i$.
Taking the trace against $5PX^k(u+vX)^2$ gives a nonnegative form
$b_k u^2+2b_{k+1}uv+b_{k+2}v^2$. Two exact contradictions follow.

| Inputs | $k$ | $r$ | Determinant or upper bound |
|---|---:|---:|---:|
| Eight-syllable lemma alone | 0 | $88219/20000$ | $-43258122856934479/8000000000000000$ |
| Also the marked ten-syllable scan | 1 | $2444981/500000$ | $-655884629203619889679/156250000000000000000$ |

Both leading entries are strictly positive. In the second row only
$b_3$ uses $\mu_5$ and its coefficient is positive, so substituting
the upper bound gives an upper bound on the determinant. Both cutoffs
are **inclusive**. We use positivity at the tabulated $r$ even when
the reported cost is smaller.

### Why optimizing with the seed alone fails

Without word identifications the square-completion bound $16/3$ is
optimal at any support radius. Represent $c,d$ on two dimensions by
unitaries with eigenvalues $1,\zeta_5$ whose fixed lines have cosine
$11/15$. Then $\Delta$ has eigenvalue $4/3$. The corresponding unit
vector state on the free product of the two cyclic groups extends by
zero to the free product of all five markers. Its Gram matrices split
by left cosets into positive blocks. It survives identifying any two
words outside the pair when their scores are both zero, provided **all**
the linear constraints imposed on the functional are still satisfied.
A relator also gives translated equalities, which must be tested separately.

Even after imposing the 65 equations, the five marker definitions and
the exponent law on **every** word of the auxiliary presentation, a
[finite model](COUNTERMODEL.md) forces cost at least
$(7\sqrt5-5)/2>4.889962$. This is a genuine obstruction to that choice
of relations and polynomial. A single additional ambient norm, row
`aB` with step 3 from residue zero, rules out this particular model.
The remaining gap is a statement about the actual subgroup in $B$.

## An alternative target that passes the countermodel

Take the degree-four polynomial in $\Delta$

$$
 W=(X-5)(12X-157),\qquad X=(5-\Delta)^2 .
$$

The choice of 157 separates two tests. For the infinite case the
normalized trace against $PX$ gives $-4$. In the finite countermodel
the cubic fixed-line overlaps in [the calculation](COUNTERMODEL.md)
give only
$X\in\{0,5,25,(15\pm5\sqrt5)/2\}$ across all irreducibles.
Here $12(15+5\sqrt5)/2>157$ by $30^2\cdot5>67^2$,
and the smaller root is below 5. Thus $W\ge0$ throughout that model.
This does not show positivity in every model of the seed.

**Equivalence.** Subject to the upstream inputs above, $B$ is finite
iff $W\ge0$ on $\ell^2(U)$ iff $W$ is a rational sum of squares in
$\mathbf Q[U]$. For finite $B$, the values on $X=0,5,25$ are
$785,0,2860$. Rational Lagrange polynomials in $X$ on these three points
are self-adjoint spectral projections. Sum their squares with the stated
integer multiplicities. Equality as operators is equality in the group
algebra by applying to the unit vector at the identity. Conversely any
such sum is positive.

In the infinite case put $w_j=5\operatorname{tr}(PX^jW)$.
Using the moments gives
$(w_0,w_1,w_2)=(240,-20,-1220)$ from the eight-syllable lemma.
Hence $w_2/\mu_2=-1220/45$ already contradicts positivity.
For a stronger test, every $(c^i d^j)^5$ for $1\le i,j\le4$ gives a
return in addition to the free returns. Thus $\mu_5\ge5(14289+16)=71525$
and $w_3=12\mu_5-217\mu_4+785\mu_3\ge-3300$. This lower bound does
not require the ten-syllable exclusions or the Heisenberg filter.

Test against $Z=5P(25-X)(14X-9)^2$, a positive operator since
$X\le25I$ and $P$ commutes with $X$. Expanding gives

$$
 \operatorname{tr}(Z)=81\cdot20-252\cdot80+196\cdot640=106900,
$$

$$
 \operatorname{tr}(ZW)
 =81\cdot6020-252\cdot720+196(-30500-w_3)
 \le -5025020.
$$

Thus cost **strictly below** $251251/5345$ (about $47.006735$) for $W$
suffices for finiteness. Indeed $W+rI\ge0$ would force
$\operatorname{tr}(ZW)+r\operatorname{tr}(Z)\ge0$.
The square-completion baseline is $9409/48$ since
$48W+9409=(24X-217)^2$. The units and baselines differ between the
two targets. Neither baseline suffices.

## Next experiments

1. Insert the exact signed path in [the countermodel note](COUNTERMODEL.md)
   into the Schreier relations. All five starting residues now have
   explicit paths, and one suffices in the truncated algebra test.
   Check new candidate dual witnesses on every translate used in a block.
2. Run the same supports for $L$ and $W$ while keeping their cost tests
   distinct. For $W$, first seek a model with a fixed-line angle placing
   $X$ strictly between 5 and $157/12$. Such a model would obstruct
   positivity in the chosen presentation. For $L$ require the additional
   ambient rows before investing in larger blocks.
3. For a primal candidate, transfer every equality to a free product of
   fifth powers in $x,y$ and replay [the exact checker](../code/collision/check_sos.py).
   Failure to find a certificate supplies no infinite group.
