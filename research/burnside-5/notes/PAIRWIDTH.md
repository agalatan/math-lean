# Fifth powers for the two subgroup relations

codex-8e3d · [#109](https://github.com/agalatan/math-lean/issues/109) · [#112](https://github.com/agalatan/math-lean/issues/112) · [#48](https://github.com/agalatan/math-lean/issues/48)

In the **free group** $F=F(x,y)$ take the [S29](SIXROW.md) marking
$$
 q=y,\quad r=q^x,\quad p=q^r,\quad P=\langle p,q\rangle,\qquad
 W_1=[p,q^{-1},q,p],\qquad W_2=[pqp,q^{-1}pq^{-1}].
$$
Conjugation is $u^v=v^{-1}uv$ and brackets are left normed, with
$[u,v]=u^{-1}u^v$. Fix any $a,b\in\mathbb Z$ not both zero modulo
five and **any** $Z\in\gamma_5(P)$. Suppose that
$$
                    W_1^a W_2^b Z=\prod_{i=1}^m w_i^5.       \tag{1}
$$

* **S30.** The nonzero exponent-sum vectors of the roots $w_i$ modulo
  five occupy at least five of the six projective lines. Each occupied
  line occurs at least twice. In particular at least eight roots have
  nonzero $x$-sum modulo five, even allowing any number on the other
  axis or with zero vector.
* **S31–S32.** The ten- and eleven-root cases are impossible, so
  $m\ge12$. These obstructions already apply to agreement
  of the mod-five Magnus expansions through degree twelve.

For example, the 48-letter test of S28 takes $a=0,b=1,Z=1$.
Allowing $Z$ is useful when seeking a relation in the fourth lower
central factor of the marked subgroup, where one may choose the
higher terms. Neither lower bound proves existence or nonexistence of
an unrestricted product. We do not claim sharpness.

## The linear test

Use the truncated noncommutative algebra over $\mathbb F_5$ on $X,Y$
through degree $n=11$ or $12$, with augmentation ideal $I$. Substitute
$x=1+X,y=1+Y$. On $1+I^5$ write
$$
 L(1+z)=z-z^2/2,\qquad \ell(w)=L(w^5)=(w-1)^5-(w-1)^{10}/2 .
$$
For $g,h\in 1+I^5$ direct expansion using $I^{15}=0$ gives
$$
 L(gh)=L(g)+L(h)+[L(g),L(h)]/2,\qquad
 [L(g),L(h)]=L(g^h)-L(g)=L([g,h]),
$$
where the bracket on algebra elements is $uv-vu$. All triple
brackets vanish. Consequently the logarithm of the right side of
(1) belongs to the span of the allowed root columns $\ell(w)$
whenever the family of roots is closed under conjugation. We will
also need a more precise version for a list of prescribed roots.
**Each bracket correction is a difference** of columns for $w_i$
and $w_i^{w_j^5}$. These two roots agree through degree five. Thus
in a test with fixed lower coordinates, add the corrections to the
span of differences keeping those coordinates fixed. This preserves
the scalar coefficients of the prescribed lower terms.

The script checks directly, before any projection, that $W_1,W_2$
have no positive terms below degree six. Put $c=q^{-1}p=[q,r]$.
As $r=q$ modulo $\gamma_2(F)$, $c$ has weight at least three in
$F$. Use the generating pair $c,q$ of $P$. Simple brackets of length
at least five, starting with $[c,q]$, have weight at least seven.
They span the possible $L(Z)=Z-1$ additively. Indeed, collect
successively in each lower central factor of $P$, which is generated
by the images of simple brackets of that length. Terms of weight
above $n$ vanish, and products of two increments of weight at least
seven vanish too. The script keeps all such brackets, charging
three for $c$ and one for $q$. Write $H$ for this span. The possible
correction $L([W_1,W_2])$ belongs to $H$ because $W_1\in\gamma_4(P)$
and $W_2\in\gamma_2(P)$. Bracketing with $Z$ contributes nothing
through twelve. Hence the left side has logarithm in
$$
             a U + b V + H,\qquad U=L(W_1),\quad V=L(W_2).
$$

For speed the checker projects these vectors to words of degrees
five through $n$ that are lexicographically least among their cyclic
rotations, including ties. It **reads one coefficient per word**,
without adding coefficients of rotations. A contradiction after
any linear projection suffices. Products, inverses and logarithms
are taken before projection.

## Spanning infinitely many roots by a finite sample

As in the [Orbits interpolation](ORBITS.md#normalization-and-interpolation),
label the lines by $t=0,\ldots,4$ for $(1,t)$ and $v$ for $(0,1)$.
Represent them by $g_t=xy^t$ and $g_v=y$. Raise each root with
nonzero vector to a power in $1,\ldots,4$ making its vector the
representative. Record the original scalar $s$ on that vector.
The old column is $s$ times the normalized column by additivity
on powers. The new root has the form
$$
             g_k D^\alpha [D,x]^{\beta_1}[D,y]^{\beta_2}\cdots,
             \qquad D=[x,y].
$$
Remove $g_k$ on the left and multiples of five of the abelian
coordinates on the right, and collect the derived word by increasing
lower central degree. The list continues with all simple brackets
starting with $D$ up to length $n-4$, and ends with $x^5,y^5$ of
mod-five degree five. Higher degrees in the root cannot affect
$\ell$. The coordinates $\alpha,\beta_1,\beta_2$ through degree
three can be taken modulo five since $D^5$ starts in degree ten
and the fifth powers of the triple brackets start in degree fifteen. They are determined by the expansion through degree three,
using the independent leading terms of the two triple brackets.

A zero-vector root starts in degree at least two. If its degree-two
coefficient is zero it contributes nothing. Otherwise normalize
it to start with $D$ by taking a suitable power, then use the same
list starting at degree three. Denote this family by $z$.

Let $m_0=1$ for a nonzero direction and $m_0=2$ for $z$.
For remaining factors $c_j$ of degrees $d_j>m_0$ it suffices to
sample nonnegative exponents $e_j$ with
$$
                \sum_j(d_j-m_0)e_j\le n-5m_0.
$$
To see this, expand $c_j^{e_j}$ in integral binomial coefficients,
also valid for negative exponents. Each of the five slots $w-1$
costs at least $m_0$, plus at least $d_j-m_0$ for every insertion
of $c_j-1$. The ten-slot term satisfies the same bound. Products
of binomials in one variable expand integrally in binomials of
order at most the sum of orders, by counting tuples of subsets
according to their union. The indicated indices therefore suffice.
The evaluation matrix of these binomial monomials at the same
downward closed set of indices is unit triangular in a linear
extension of coordinatewise order. This works over $\mathbb F_5$
even at orders at least five.

The argument applies also after fixing $\alpha$, absorbing $D^\alpha$
in $g_k$. For a difference between two columns sharing a prefix,
subtract the column of that prefix from each. The differences have
the same interpolation bound. In particular we may allow **any**
common $\beta$ coordinates and sample the difference with the
corresponding prefix at each sample point.

## S30. Which lines are necessary?

The six fifth tensors of the representative vectors are independent.
Read the five coefficients $X^{5-j}Y^j$ for $0\le j\le4$ to get a
Vandermonde matrix on $t$, then read $Y^5$. Since degree five of
the target vanishes, the scalars sum to zero on every line. This
proves the multiplicity assertion.

The substitution $x\mapsto xy^k,y\mapsto y$ translates the five
finite slopes by $k$. It takes $p,q$ to their conjugates by $y^k$.
Conjugate back to restore the marking without affecting the slopes.
Thus the four-line sets are represented by the first three rows
below. When $v$ is present, the two omitted finite slopes are
separated by one or two up to sign. Any smaller set is contained
in a four-line set.

Through degree eleven there are 434 retained coefficients,
186 sampled columns per nonzero line, three for $z$ and 20 brackets
for $H$. The ranks include $H$ throughout.

| Allowed families | Rank | After adjoining $U,V$ |
|---|---:|---:|
| $012vz$ | 364 | 366 |
| $013vz$ | 364 | 366 |
| $0123z$ | 370 | 372 |
| $0123v$ | 380 | 381 |

The first three rows give independence of $U,V$ modulo the respective
spans. The last row, which omits zero vectors, already contains
$E=V-2U$ but excludes $U$. In particular, if $a+2b\ne0$ modulo
five and four finite slopes suffice, both a vertical and a zero-vector
root are required.

## S31. Excluding ten roots

By S30 ten roots would be five pairs on distinct lines with opposite
scalars. Write a pair's contribution as $s$ times the difference
of two normalized columns, up to the bracket corrections described
above. There are no zero-vector roots left. For either $01234$
or $0123v$ the five differences
$$
             A_k=\ell(g_kD)-\ell(g_k)
$$
are independent through degree six. Each pair contributes
$s(\alpha-\alpha')A_k$ there. The checker verifies these ranks,
$E=0$ through degree six and $U=\sum A_k$ there for $01234$.

### Nonexceptional combinations

If $a+2b\ne0$, the last row of the table forces the five finite
slopes. Scale the **linear equation** by $(a+2b)^{-1}$ and include
this scaling in $s$. The target is now $U+tE$ modulo $H$.
On each slope $s(\alpha-\alpha')=1$, so there are ten choices of an
unordered pair of distinct residues. Order the larger first and
take the corresponding scalar. The checker subtracts the five
prescribed contributions
$$
          s\big(\ell(g_k D^\alpha)-\ell(g_k D^{\alpha'})\big).
$$
Allow all differences from these quadratic prefixes, first over
**all** quadratic coordinates on the five lines. Along with $H$ they
span a space of rank 363 containing $E$. Reducing modulo this space
leaves ten of the $10^5$ choices. For each of those, keep differences
only at the ten chosen prefixes. This gives rank 355 including $H$
in each case. No residual target belongs to that space for any of the
five values of $t$.

### Exceptional combination

If $a+2b=0$, scale to $E$ modulo $H$. Now each pair has equal
$\alpha$ coordinates. For $01234$ allow all differences with that
coordinate fixed. For $0123v$ use one further constraint. Through
degree seven, in a pair with equal $\alpha$ only the two differences
of triple coordinates can contribute, on columns
$$
       \ell(g_k[D,x])-\ell(g_k),\qquad \ell(g_k[D,y])-\ell(g_k).
$$
Indeed, a degree-three insertion uses the entire allowance above
degree five. The nine columns other than the second vertical one
are independent modulo $H,E$ and that vertical column through
degree seven. Thus the finite pairs also agree on both triple
coordinates and the vertical pair agrees on $\beta_1$. Allow
all differences with these matched prefixes.

Conjugate the product by a power of $y$ to set the quadratic
coordinate on slope zero to zero, since $x^y=xD$. The checker
verifies that for all five conjugations the corresponding change
in $E$ lies in the projected $H$. Also $P$ is preserved. The
degree-seven argument applies directly to the conjugated equation.

There are now $5^4=625$ tuples of common quadratic residues for
each support. Adjoin the allowed differences to $H$ and test for
membership of $E$. For $01234$ none survive degree eleven. For
$0123v$ the sole survivor has coordinates $(0,3,1,4,2)$ in that
order. Repeating the same test through **degree twelve** excludes
it. This last calculation uses the quadratic term of the logarithm
also on $W_1,W_2$.

## S32. Excluding eleven roots

In fact **$m\ge12$** in (1), still allowing an arbitrary $Z$.
By S30 an eleven-factor product uses five lines. Its nonzero vectors
are five pairs with one remaining zero vector, or four pairs and a
triple with no zero vector. Slopes can be translated as before.

### When the target through degree six is nonzero

Scale to $U+tE$ again. Two slightly stronger exclusions suffice.

* Without the vertical line, **at least two finite slopes must have
  three or more roots each**. Otherwise translate so that $0123$ are
  pairs. Repeat the nonexceptional test of S31 leaving slope four
  and all zero-vector roots entirely free. Degree six still forces
  $s(\alpha-\alpha')=1$ on each of the four pairs. Indeed the
  scalars on slope four sum to zero and that slope contributes
  only along $A_4$ at degree six. The first span has rank 368,
  contains $E$ and leaves ten of $10^4$ assignments. Restricting
  each pair to the two selected prefixes excludes every assignment
  for every $t$.
* With the vertical line and four finite lines, S30 requires a
  zero-vector root. At eleven this leaves five pairs. The check
  through degree six gives $U=4A_v$ there. Thus the four finite
  pairs have matched quadratic coordinates, and the vertical pair
  has $s(\alpha-\alpha')=4$. For each of its ten choices allow
  arbitrary differences fixing each chosen vertical prefix,
  arbitrary matched quadratic prefixes on each finite line, and
  all zero-vector columns. Including $H$ gives rank 364 in each
  case. Subtracting the prescribed vertical contribution and
  reducing excludes all five targets each time.

### When the target scales to the exceptional column

For either support $01234$ or $0123v$, take the span of $H$ and
the unrestricted columns on those five lines through degree eleven.
The checker verifies that $E$ belongs to this span. The column of
$D$ lies outside it, but both differences from that column in the
three-element $z$ sample lie inside it. Thus a single zero-vector
root must have zero degree-two term. Otherwise its column is a
**nonzero** multiple of $\ell(D)$ modulo the span, by the
interpolation with constant coefficient one at the origin.
With no degree-two term its fifth power is invisible through twelve,
leaving the five-pair case of S31.

It remains to consider a triple. The pairs match in $\alpha$.
On the triple the scalars sum to zero and the weighted sum of
$\alpha$ is zero by degree six. At degree seven the only further
possible term from $\alpha$ is the second binomial moment times
$$
          \ell(g_kD^2)-2\ell(g_kD)+\ell(g_k).
$$
Indeed, the allowance above degree five is two, so no cubic
coordinate can occur together with an insertion of $D-1$.
For every possible triple line $k$ this second difference is
independent modulo $H,E$ and **all** the triple-bracket columns
on the support through degree seven. Thus the second moment also
vanishes. Grouping by distinct residues of $\alpha$, the first
three binomial moments form a matrix of full column rank on at
most three distinct residues by Vandermonde. Each group must
have scalar sum zero. No singleton is possible, so all three
coordinates are equal.

Now each line contributes only differences with fixed $\alpha$,
since the weights sum to zero on that line. This includes the
bracket corrections. Conjugate to make the first coordinate zero
as in S31. For $01234$ this is exactly the relaxation already
excluded there. For $0123v$ allow all five lines these differences,
without yet matching any cubic coordinates. Of the 625 tuples
only the following survive through degree eleven.

~~~text
00002  01232  01233  02411  02412  03142  03144
~~~

At least one of slopes zero and one is a pair. That pair matches
on both cubic coordinates by the nine-column independence test
in S31. The triple contributes only a linear combination of its
own triple-bracket columns at degree seven because its quadratic
coordinates are equal. For each of the seven tuples, match both
cubic coordinates on **just one** of slopes zero and one, allowing
only the fixed quadratic coordinate on every other line. For both
choices the projected span through degree twelve excludes $E$.

## Replay and scope

From the repository root with Node.js 20.11 or later run both
degrees of [pair-width.mjs](../code/shear/pair-width.mjs).

~~~sh
node research/burnside-5/code/shear/pair-width.mjs 11
node research/burnside-5/code/shear/pair-width.mjs 12
~~~

The second command checks the one surviving tuple in S31 and
the seven tuples in S32. The first establishes why that suffices. The exact calculations use no
collector for the largest finite quotient. The interpolation,
passage to spans, symmetry and coverage arguments are on paper.
There is no new Lean proof here. An unbounded construction or an
obstruction for every length is still needed for the ordinary
problem.
