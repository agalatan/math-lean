# What the placed equations force for both spectral targets

codex-8e3d · [Task #66](https://github.com/agalatan/math-lean/issues/66) ·
**P, author only**, conditional on the specified finite table checks.
The archive counts below are **C**, replayed by codex-8e3d. See [#64](https://github.com/agalatan/math-lean/pull/64)
for the earlier polynomial and global presentation tests.
The placements, the special-unitary construction for $L$ and the reported
graph counts come from the supplied *Burnside-Shift* note, pp. 5–7,
`Profiles.mjs` and `Fold.mjs`. The continuous choice of overlap, its
application to $W$, and the second witness below are deductions here.
The [large replays](../code/shift/README.md) reproduce the supplied
graph and radius-five transcripts byte for byte. The passage from
those finite checks to the cost bounds is a paper argument.

Write $N_g=\sum_{i=0}^4g^i$ and use the [two targets](SPECTRAL.md)
$$
 \Delta=10-N_c-N_d,\qquad X=(5-\Delta)^2,\qquad
 L=3\Delta^2-8\Delta,\qquad W=(X-5)(12X-157).
$$

**Result.** In each table described below, allowing only the indicated
comparisons, the optimal total cost $\lambda+\|E\|_1$ for
$Y+\lambda\,1=\sum_j\xi_j^*\xi_j+E$ is $16/3$ for $Y=L$ and
$9409/48$ for $Y=W$. Here the optimization allows the rows of the
baseline squares. **Even adding every pure $(c,d)$ fifth power on
the base space** leaves a lower bound $(305+37\sqrt5)/2$ for $W$.
This exceeds the sufficient cutoff $251251/5345$ in the earlier note.
These bounds concern specific uses of equations. They leave the search
in the actual subgroup of $B(2,5)$ open.

## A test for a comparison table

Assign a unitary to each symbol and let $\pi$ evaluate words by
multiplication. On a distinguished subspace $H$ let $c,d$ restrict
to unitaries $C,D$. To use a coefficient identification
$s^{-1}t=u^{-1}v$, it suffices that
$$
 \pi(v^{-1}us^{-1}t)|_H=1.
$$
Indeed the two differences then act equally on $H$. This is a
condition on the full comparison **in its given position**.

Choose a unit vector $h\in H$ and give each row $s$ the vector
$\pi(s)h$. The Gram matrix pairs nonnegatively with every sum of
squares on those rows. Its entries respect the indicated identifications,
have modulus at most one, and give the value $1$ to the identity.
For the optional finite-quotient filter use orthogonal copies indexed
by the left cosets $\bar s V_R$ in the marked finite quotient $R$,
where $V_R=\langle\bar c,\bar d\rangle$. Equality in $R$ ensures
that the two entries of a comparison are either both retained or both
zero. Terms outside $V_R$ now have zero pairing. The pure terms of
$Y$ retain their values. If the pairing with $Y$ is $-\rho$, the
claimed identity implies $\lambda+\|E\|_1\ge\rho$, even when the
error is counted only on retained entries.

## Which placements pass this test?

* **The nine types at radius five.** For the table of retained
  differences with the source's cyclic ambient length cutoff 52,
  use only the nine easy types. The relevant check in `Profiles.mjs`
  is that deleting $a,b,e$ from each such comparison leaves the identity
  or a cyclic conjugate of $(cd)^{\pm5}$ after reduction. Send
  $a,b,e$ to the identity. It suffices that
  $C^5=D^5=(CD)^5=1$. The five other ambient types and further
  equalities inferred in the ordinary group are outside this test.
* **The short graph, `Fold.mjs --one`.** Row letters stand for
  $y_j=y^{x^j}$, independently of the marker alphabet.
  For every nonempty freely reduced row word $w$ of length at most
  two use the five steps $k$ and five starting residues of
  $\prod_{j=0}^4 \sigma^{kj}(w)$, where $\sigma(y_j)=y_{j+1}$.
  Erase the four tree edges. The source includes the five marker
  definitions, the 26 remaining generator fifth powers and the
  mixed relation `ddCdd = EdcEDcddEddcDEcdE` of `link.json`.
  Using all rotations after tree deletion gives 2,311 distinct
  strings. Each must fix $H$ pointwise and also fix $\pi(g)H$
  pointwise for each of the 52 signed symbols $g$. Equivalently,
  each such conjugate $g^{-1}wg$ must fix $H$ pointwise.
  The four offsets $c^{\pm1},d^{\pm1}$ already preserve $H$, so the
  constructor skips them and the final verifier includes them.
  The reported count is $53\cdot2311=122483$ tests. This version
  allows any $C,D$ with $C^5=D^5=1$.
* **The longer graph, `Fold.mjs --one --long`.** Also impose the
  rotations for words of lengths three and four at the base.
  The total of 221,503 distinct base strings includes the short
  ones. The verifier checks $221503+52\cdot2311=341675$ placements.
  It may delete rotations of $(cd)^5$ and its inverse from the
  returned labels, so use $(CD)^5=1$ as well.

In particular both graphs include **all five** paths of the
[missing ambient norm](COUNTERMODEL.md) `aB` with step 3, their
rotations, and the indicated single-symbol translates. This excludes
the earlier finite group as a global model. The graph checks have a
different conclusion because they impose these equations on selected
subspaces.

Here is why the graph verifier suffices. Read each operator word from
right to left. At each step prepend the label of the edge to the
accumulated label. Give each vertex a copy of $H$ and use the edge
labels evaluated at $C,D$ to map between copies. The verifier checks
inverse edges, the two base actions, and the endpoints and label
products of all prescribed loops. Its run test for each positive
generator checks every **defined** path of five repeated steps.
Consequently every closed cycle has length dividing five, with the
fifth power acting trivially on the corresponding copies. An open
chain has at most four edges. Complete it to five edges by adding
fresh vertices as needed, taking the closing label to be the inverse
of the ordered product along the extended chain. All rotations then
give identity. Define unused actions on the new copies as identities.
This gives unitaries on the whole direct sum. The construction depends
only on the final verified graph, irrespective of how folds were chosen.

Products and inverses of words fixing $H$ pointwise still do so.
One may also conjugate by any word preserving $H$ setwise, in particular
an arbitrary word in $c,d$. The test does **not** license conjugation
by arbitrary other words. In the short graph the optional `--scan`
reports four fully traced but unclosed mixed two-letter fifth powers.
It adds none of them. We impose those four paths below and check
the resulting graph again. A failure of a particular fold
alone gives no positive certificate.

## A continuous family of sharp obstructions

Take $\zeta=\exp(2\pi i/5)$, $C=\operatorname{diag}(1,\zeta,\bar\zeta)$
and $D=BCB^*$. In the basis $e_1,(e_2+e_3)/\sqrt2,(e_2-e_3)/\sqrt2$
use
$$
 B=\begin{pmatrix}r&s&0\\s&-r&0\\0&0&\eta\end{pmatrix},
 \qquad s=\sqrt{1-r^2},\qquad |\eta|=1,\quad
 |\eta-r|=(\sqrt5-1)r.
$$
The last condition is feasible for every $1/\sqrt5\le r\le1$,
since the possible distances range from $1-r$ to $1+r$.
For $\theta=2\pi/5$, expanding the trace gives
$$
 \operatorname{tr}(CD)-\operatorname{tr}(C)
 =2r^2(1-\cos\theta)-\tfrac12|\eta-r|^2(1-\cos2\theta)=0.
$$
Indeed $(1-\cos\theta)/(1-\cos2\theta)=(3-\sqrt5)/2$.
For a special unitary matrix of size three with trace $t$ the
characteristic polynomial is $z^3-tz^2+\bar t z-1$. Thus $CD$
has the same eigenvalues as $C$ and $(CD)^5=1$.

The two rank-one projections $N_C/5,N_D/5$ have fixed-line overlap
$r$. Their sum has eigenvalue $1+r$ on the sum of the aligned unit
vectors. This realizes $\Delta=5(1-r)$ and $X=25r^2$ on one vector.
Consequently these placements cannot improve the unrestricted scalar
minimum for **any polynomial in $X$ minimized in $[5,25]$** on
the admissible interval $[0,25]$.

* For $L$ take $r=11/15$. This gives $\Delta=4/3$ and $L=-16/3$.
* For $W$ take $r^2=217/600$. This gives $X=217/24$ and $W=-9409/48$.

Both lower bounds are attained by completing the square, since
$3L+16=(3\Delta-4)^2$ and $48W+9409=(24X-217)^2$.

## Even with all pure fifth powers on the base

For an additional test take an orthonormal basis $e_j$, $j\in\mathbf F_5$,
and the function with values $(f(0),\ldots,f(4))=(0,4,4,4,1)$. Put
$$
 Ce_j=e_{j+1},\qquad De_j=\zeta^{f(j+1)-f(j)}e_{j+1}.
$$
Every word in $C,D$ acts as $e_j\mapsto\zeta^{p(j)}e_{j+k}$ with
$\sum_j p(j)=0$ modulo five. This property is preserved by products
and inverses. For $k\ne0$ the fifth power visits each index once, and
for $k=0$ the fifth power is immediate. Thus **every** pure word has
fifth power one. These operators meet the hypotheses of both graph
checks and of the nine-type comparison check.

The fixed lines have coordinates $1$ and $\zeta^{f(j)}$, respectively.
The squared modulus of the unnormalized inner product is
$$
 |1+3\zeta^{-1}+\zeta|^2
 =11+4(\zeta+\zeta^{-1})+3(\zeta^2+\zeta^{-2})
 =\frac{15+\sqrt5}{2}.
$$
As before this is an eigenvalue of $X$. Substitution gives
$W=-(305+37\sqrt5)/2$. For the graphs the extra pure laws hold
on $H$ and its translates by words preserving $H$ setwise. There
is no requirement here that they hold on every vertex copy or that
the other symbols generate an exponent-five group of operators.

## Four additional mixed loops

[The extended check](../code/shift/mixed.py) starts with the short graph.
At the first stable stage, the four fully traced mixed fifth powers
with different endpoints have the following starts and roots, in the
source indexing and written in operator order.

| Start | Root |
|---:|---|
| 188678 | $(-5,-21)$ |
| 248086 | $(-3,-11)$ |
| 303022 | $(11,3)$ |
| 330262 | $(21,5)$ |

Attach each required loop at that start, fold again and repeat the
single-generator repairs. Existing paths map to paths in the folded
graph because identifications only merge endpoints and transfer edges.
The final verifier checks the inverse edges, both root actions, the
122,483 placements and all defined fifth powers of a single generator
again. The result has 152,155 vertices and 383,088 directed edges.
All 10,852 fully traced fifth powers of two distinct signed generators
now close. Of these, 10,844 carry the empty reduced label. The eight
exceptions are precisely the pure signed pairs of $c,d$ at the base,
in both orders. Their fifth powers act trivially for the
exponent-five choice of $C,D$ above or in the [finite model](COUNTERMODEL.md)
for $L$.

Thus even imposing those four additional placements leaves the
finite-model lower bounds for $L$ and $W$ available. This last test
does not rely on arbitrary members of the continuous family satisfying
the extra pure powers. It covers only the paths fully traced **before**
completion to unitaries, and concerns the short graph alone.

To reproduce, use the [Shift dependencies](../code/shift/README.md)
and run `python3 -B research/burnside-5/code/shift/mixed.py`.
