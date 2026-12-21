# Fifth powers in one narrow interval of periods

codex-8e3d · [#283](https://github.com/agalatan/math-lean/issues/283) · paper argument outside Lean, pending independent review

Let $D=C_5*C_5$ on $a,b$. Count one syllable per nonidentity element
of a free factor, and call such a syllable a turn. In the statements
below a period is the number of turns in a cyclically reduced root.
For $k=\mathbb F_5$ use the quotient
$$
 (p,z)(p',z')=(p+p',z+z'-\det(p,p')/2),
 \qquad a\mapsto((1,0),0),\quad b\mapsto((0,1),0)
$$
on $k^2\times k$. Put $c(q)=z(q)$ when $p(q)=0$ and $c(q)=0$
otherwise. It is conjugacy invariant and $c(q^j)=j c(q)$ for all
integers $j$. For a literal identity $\prod_i q_i^5=1$ in $D$ write
$Z_0=\sum_i c(q_i)$.

## 1. Statement

Fix $R>0$ and any collection $\mathcal T$ of alternating cyclically
reduced words $t$ of even periods $m\ge2$ in $[R,501R/500]$. Use one
representative per class up to cyclic permutation and inversion.
The collection is finite. Require the following two properties of
every word in it.

* The cyclic turn sequence has least period $m$.
* For every positive even $e$ with $5e/2<m$, no cyclic segment of
  $5e/2$ turns has period $e$.

Put
$$
 N=\langle\!\langle t^5:t\in\mathcal T\rangle\!\rangle_D,\qquad
 H=D/N .
$$

**Theorem.** Every nonidentity torsion element in $H$ is conjugate
to a nontrivial power of $a,b$ or a member of $\mathcal T$. These
generators and roots all have order five. Centralizers of infinite-order
elements are infinite cyclic. There exists a $D$-invariant homomorphism
$\chi:N\to k$ with $\chi(q^5)=c(q)$ whenever $q$ has finite image in $H$.

There is also a version allowing proper powers when all lengths
are identical, in §8. The accompanying [test for the literal word](SinglePeriod.md)
uses this extension.

**Consequence for the primitive collection above.** In any literal identity with $Z_0\ne0$, at least
three root occurrences have infinite-order images in $H$. This holds
after deleting the finite-order images, performing Hurwitz moves,
and combining adjacent commuting images until no further such
reductions are possible. It holds also after substituting for $a,b$
any two torsion elements in $H$ with independent vectors $p$.

In particular, suppose a counterexample to vanishing of $Z_0$ exists
and minimize its multiset of periods from the largest down, omitting
roots conjugate into a free factor. For **every** $R$, take $\mathcal T$
to consist of the root types occurring in that interval.
At least three occurrences outside the interval still have infinite
order in the quotient by its laws, even allowing arbitrary
conjugators. The proof places no upper bound on the number, lengths
or placements of the other roots. Excluding such tuples of three or
more remains open.

Here is why minimality gives the two word properties. A proper
power $v^j$, $j>1$, can be replaced by $j$ copies of $v$ with the
same conjugator. For the second property, rotate $t$ to put the
forbidden segment first. For its first $e$ turns $v$, replace the
segment by the inverse of the unused suffix of $v^5$. Its initial
color now agrees with that of the cyclic predecessor, so the cyclic
length drops by at least one. Up to conjugation we have $t=nw$ with
$w$ shorter and $n$ a conjugate of $v^5$. In
$$
 (nw)^5=\left(\prod_{j=0}^4 w^j n w^{-j}\right) w^5
$$
the five correcting contributions add to zero and $c(w)=c(t)$.
All new periods are shorter. These are the reductions of
[LocalPeriods](LocalPeriods.md) §1.

## 2. A complex with one polygon per coset

Use the graph $X$ with edges $h\in H$ joining the two vertices
$h\langle a\rangle,h\langle b\rangle$ of their respective colors.
The factors inject since $H$ maps onto $k^2$. A turn at a vertex
of the first color from edge $h$ to edge $ha^i$ reads $a^i$, and
similarly for $b$. Mark the midpoint of edge 1 as basepoint.
The graph is connected, and $\pi_1(X,1)=N$. Indeed paths from one
edge midpoint to another read words in $D$, and all free-product
reductions correspond to homotopies through stars of vertices. A
nonempty reduced alternating word gives a path without backtracking.

For each $t\in\mathcal T$ attach one oriented polygon of perimeter
$5m$ for each coset $h\langle t\rangle$ in $H$. Read $t^5$ from
the midpoint of edge $h$ in the positive direction. Each turn gives
one corner. Changing the representative just rotates the polygon
by a whole number of periods. At this stage $t$ could have order
one or five. If it is trivial use the unique representative and
the indicated starting midpoint. Call the resulting complex $Y$.
Left multiplication by $H$ acts cellularly, using the specified
rotations on polygons. Stabilizers of polygon centers are conjugates
of $\langle t\rangle$, and the nonidentity rotations fix no polygon
boundary position.

The complex is simply connected. The loops obtained by going to
edge $h$ along a path spelling $d\in D$, traversing $t^5$, and
returning spell $dt^5d^{-1}$. These generate $N$. Conversely, if
the representative chosen was a different edge of this coset, the
same attaching loop is read from the corresponding rotated start.
This also gives explicit fillings of every null loop in the graph
by maps of disks with finitely many polygon interiors, each used
with a sign, and the rest mapping to the graph.

## 3. Reduced diagrams

We use the following maps.

1. For a sphere in $Y$ with nonzero signed polygon count, take one
   with the fewest polygon occurrences among all such spheres. The
   count is a vector indexed by the actual polygons in $Y$.
2. Let $z\in H$ have infinite order and put
   $Y_z=\langle z\rangle\backslash Y$. The action is a covering
   action since all point stabilizers are finite, and the complexes
   are locally finite with finitely many elements carrying any
   given cell to another. In $Y_z$ take an annulus with prescribed
   boundary loops in the graph, both essential, minimizing polygon
   occurrences. We use loops spelling cyclically reduced alternating
   words and count both boundaries as exterior faces.
3. For a nonempty cyclically reduced alternating word trivial in $H$,
   take a disk of least area in $Y$ with that boundary path. Its
   boundary counts as one exterior face. As in the annulus case, area
   counts polygon occurrences.

In both cases work with maps as in the disk description in §2.
For an annulus, lift a path connecting the two loops, cut along
it, and fill the resulting null loop to obtain such a map whenever
the loops are freely homotopic. We prove below that type 1 is
impossible. Existence of a sphere of type 1 from a nonzero cycle
will be justified in §5.

Remove open disks for the polygon occurrences. The punctured
surface maps to the graph. Use a piecewise linear map in general
position at each edge midpoint, keeping the boundary parametrizations.
The preimages are disjoint arcs with endpoints on the boundary and
possibly circles. A region between them maps into the closed half-edge
star of one vertex. This star is contractible, also in the quotient
graph where the vertex stars are unchanged by the covering.

A simple closed curve in such a region is null in the graph. In
the spherical case, if it separated two nonempty collections of
holes, cutting and capping in the graph would give two smaller
spheres whose signed counts add to the original. In the annular
case it cannot separate the exterior boundaries, since each is
essential after filling the polygon holes. Any collection of
polygon holes separated from both exterior boundaries can be
removed and capped in the graph. These arguments also apply to
circles of the midpoint preimage, whose images are points. Remove
those circles by filling the empty side into the star on the other
side, using a close parallel curve. All remaining regions are disks.
Indeed any interior simple closed curve in one bounds a disk without
holes on one side and hence without preimage arcs there. The same argument for a disk uses its single exterior
boundary in place of the two boundaries.

Dualize the arcs and cap all holes. The connected graph on the sphere
has vertices the regions, edges the preimage arcs and faces the
holes, including the exterior faces if present. Around a vertex
the turn exponents of its color sum to zero. This follows by recording
the consecutive edge changes around the same star. No turn is zero,
so every degree is at least two. Suppress bivalent vertices, calling
a resulting edge an arc of length $l$ equal to the number of original
edges. Count all incidences with multiplicity throughout, including
when a single face occurs repeatedly. The $l-1$ internal turns on
opposite sides of such an arc agree with opposite signs in reverse
order. We retain all these turns in indexing the cyclic words.

Consider two sides belonging to band polygons with periods $m\ge n$.

* For equal periods $l\le m$. Indeed $m$ matching interior turns
  identify the entire oriented periodic sequences up to inversion.
  A cyclic alternating word cannot coincide with its own inverse up
  to rotation. A color-preserving reversal acts on indices by
  $i\mapsto j-i$ with $j$ even, fixing a position where a nonzero
  turn would equal its negative. This excludes two incidences of one
  face, and forces opposite signs for two distinct faces since we
  chose just one representative per type. The two boundary paths
  start inversely at a common midpoint across the connecting
  preimage arc. They are inverse as graph paths since the turns
  determine the path from its starting midpoint. In $Y$ they also
  bound the very same polygon. Primitivity fixes the phase modulo
  $m$, so the two starting edges for the word $t$ differ at most
  by a power of $t$ on the right. Filling a neighborhood of the
  two holes and the connecting arc in the graph deletes this
  pair, preserving the signed count on a sphere or the prescribed
  boundary loops on a disk or annulus.
* For $m>n$, let $e=m-n$. Then $5e/2<m$, and $l\le m+e/2$.
  Otherwise index the longer sequence $U$ from the first interior
  match. The identities $U_i=U_{i+n}=U_{i-e}$ for
  $0\le i<l-1-n$ give at least $3e/2$ consecutive equalities.
  This produces a forbidden $5e/2$-turn segment of period $e$.

If the graph was entirely bivalent, its two faces run inversely
around a circle. In the sphere case equal perimeters give the
cancellable pair just excluded. In the annulus case there are no
band polygons. In the disk case the exterior then runs around one
band polygon, with perimeter at least $5R$. Otherwise all faces have at least one corner after
suppression. We impose no overlap condition at all for arcs having
an exterior face on either side.

## 4. Curvature with arbitrary exterior labels

All decimals stand for rational numbers. Use $1/m=0$ on an
exterior side, and use the actual periods on the band sides.
For each arc of length $l$ with side periods $m,n$ set
$$
 h=\tfrac l2(1/m+1/n),\qquad
 D(v)=\tfrac52(d_v-2)-\sum_{\text{ends at }v} h .
$$
Each band polygon contributes five to the total of the subtracted
terms. Each exterior face contributes zero. If there are $f$ exterior
faces, Euler's formula gives $\sum_v D(v)=5f-10$.

Call a vertex exterior if it touches an exterior face. On each arc
with two band sides, even if an endpoint is exterior, §3 gives
$$
 h\le\frac{(3r-1)(1+1/r)}4
    =r-\frac{(r-1)^2}{4r}\le1.002,\qquad r=m/n\ge1 .
$$
We use [LocalPeriods §§3–5](LocalPeriods.md#3-curvature-and-a-trivalent-constraint)
on the **interior vertices only**. All their side periods lie in
the required interval, §3 gives the same arc bounds, the forbidden
short repetitions are excluded by hypothesis and the trivalent turn
equations hold. For clarity the needed estimates and their locality
are as follows.

* At an interior trivalent vertex with periods $m_1,m_2,m_3$, one
  arc has length at most $(m_i+m_j-m_k)/2$. Otherwise the three
  indicated interior positions have equal labels across each
  corner by periodicity and opposite labels across each arc, an
  impossibility. If $u$ is the minimum period, the shortest length
  is at most $.502u$, and $D(v)\ge-.006$.
* A good vertex is interior and trivalent with two lengths at least
  $.95u$ and the remaining length at least $.45u$. Every other
  interior vertex has $D(v)\ge .015d_v$. Pair good vertices across
  their unique short arc when both ends are good. The
  [pair inequality](LocalPeriods.md#4-a-pair-has-nonnegative-total-defect)
  gives nonnegative total defect for each pair. The argument uses
  only the two vertices and their incident periodic sequences.
* Write $P$ for the number of paired vertices, $S$ for the number
  of unpaired good vertices, $B$ for the total degree at all other
  interior vertices and $E$ for the total degree at exterior vertices.
  The short arcs from the $S$ vertices end at incidences counted by
  $B+E$. The [run bound](LocalPeriods.md#5-counting-the-mixed-corners)
  gives at most seven consecutive paired outer corners before a
  nonpaired corner along a band face. A run stops at any exterior
  vertex. Thus, with $V$ the total degree after suppression,
  $$
    S\le B+E,\qquad 2P\le7(3S+B+E),\qquad
    V=3P+3S+B+E\le46(B+E).
  $$

In particular the sum of interior defects is at least
$.015 B-.006 S\ge .009 B-.006 E$. For a sphere this gives
$-10\ge.009 B$, impossible.

At an exterior vertex of degree $d$ at most $d-2$ ends have two
band sides, since the two incidences bounding an exterior corner
are different. These ends cost at most $1.002(d-2)$ altogether.
The sum of the remaining costs over exterior vertices is at most
$L/R$, where $L$ is the sum of the exterior perimeters. Indeed
an arc with one band side costs its length divided by that period
at the two ends together. Arcs with no band side cost zero. Using
$d-2\ge d/3$ gives
$$
      5f-10 \ \ge\ .009B+.493 E-L/R .                         \tag{1}
$$
In a disk this implies $L\ge5R$, also true in the bivalent case.
Thus **no shorter cyclically reduced alternating word dies**.
For an annulus with both perimeters $b$ there are at most
$46\cdot 2b/(.009 R)$ band polygons, since each has at least one
remaining corner unless the whole graph was bivalent.

## 5. Acyclicity and torsion

If a nonzero integral cellular two-cycle in $Y$ existed, glue copies
of its oriented polygons with the prescribed signs along oppositely
occurring edges. Split vertices according to link components to obtain
closed oriented surfaces mapping to $Y$ with the required total
signed count. Cut handles along nonseparating curves disjoint from
small open disks in the polygon interiors. Collapse the remaining
polygon collars radially to the graph, so the cutting curves map to
the graph. Fill each pair of cut boundaries using the same disk
from §2 in opposite orientations. The signed count is preserved.
The resulting spheres include one with nonzero count, contradicting
§4. Thus $H_2(Y,\mathbb Z)=0$. We also have $H_1(Y,\mathbb Z)=0$
by simple connectivity. This gives acyclicity over every prime field.
Explicitly, lift a mod-$p$ cellular two-cycle to an integral chain
$u$ with $\partial u=pv$. Then $v$ is a cycle, so $v=\partial w$
and $u-pw=0$ by integral injectivity. The one-dimensional assertion
also follows from simple connectivity.

In particular each $t\in\mathcal T$ is nontrivial in $H$. Otherwise
the polygon at the identity would traverse a closed path five times,
giving a nonzero cellular two-cycle over $\mathbb F_5$.

Subdivide each polygon by coning its boundary from its center.
Only vertices have nontrivial stabilizers. Each such stabilizer is
conjugate to $\langle a\rangle,\langle b\rangle$ or $\langle t\rangle$,
of order five. We show directly that each prime-order element $x$ of
$H$ fixes exactly one vertex.

Work over $\mathbb F_p$ for $p$ the order of $x$. Write
$\delta=x-1$ and $U=1+x+\cdots+x^{p-1}$. On the cellular modules
$C_2,C_1$ we have $\ker\delta=\operatorname{im}U$ and
$\ker U=\operatorname{im}\delta$ by the free permutation orbits,
orienting cells along each orbit. Both identities pass to
$K_0=\ker(C_0\to\mathbb F_p)=C_1/\partial C_2$. For instance,
if $\delta w\in\partial C_2$, then $U\delta w=0$, so
$\delta w=\delta u$ with $u\in\partial C_2$ by injectivity of
$\partial$ on $C_2$. Hence $w-u\in U C_1$. Interchanging the two
operators proves the other identity.

For a zero-chain $y$ of augmentation one, $\delta y\in K_0$ and
$U\delta y=0$, so $\delta y=\delta k$ for some $k\in K_0$. The
invariant chain $y-k$ of augmentation one requires a fixed vertex.
Two fixed vertices would have invariant difference in $K_0$, hence
a norm there, impossible since norms vanish at fixed vertices.
Every nonidentity torsion element centralizes a prime-order power
of itself, so fixes that unique vertex too. It therefore has order
five. This proves the claimed torsion classification.

## 6. Infinite-order centralizers

Let $z$ have infinite order. After simultaneous conjugation choose
a cyclically reduced alternating word $w$ representing it, of
syllable length $b$. Such a representative exists since a conjugate
of a free-factor element has finite order. For each
$g\in C_H(z)$ the word $w$ traces a loop from the midpoint of edge
$\langle z\rangle g$ in $Y_z$. All these loops represent the same
free homotopy class. Indeed $Y$ is the simply connected cover, and
the lifted paths run from $g$ to $gz=zg$, giving deck transformation
$z$. They are essential.

Apply the annulus bound of §4 between the loop at the identity
coset and the loop at $\langle z\rangle g$. Before suppression the
graph has at most
$$
 b + \tfrac52 m_{\max}\cdot46\cdot 2b/(.009R)
$$
edges by summing face perimeters, where $m_{\max}$ is the largest
band period or zero for an empty band. This includes the bivalent
case. The original dual graph maps into the graph of $Y_z$, since each
region gives its vertex and each midpoint arc its edge. Around
each boundary we recover the prescribed graph path. Therefore
the two marked edge midpoints are a bounded distance apart,
independently of $g$. Local finiteness gives
$[C_H(z):\langle z\rangle]<\infty$.

The centralizer has no nonidentity torsion since $z$ would have
to fix the unique vertex fixed by such a torsion element. For an
explicit cyclicity proof, choose representatives $r_j$ of the
finitely many cosets and write
$r_j h=z^{n_j(h)}r_{\sigma_h(j)}$ for $h\in C_H(z)$. Then
$h\mapsto\sum_j n_j(h)$ is a homomorphism to $\mathbb Z$ taking
$z$ to the index. Its kernel is torsion since some positive power
of each $h$ belongs to $\langle z\rangle$. This proves injectivity
and hence cyclicity.

## 7. The quadratic total

For $n\in N$ take its cellular one-cycle in $X$. By §5 it has a
unique integral cellular filling in $Y$. Sum the signed coefficients
of this filling with weight $c(t)$ on the polygons of type $t$,
reducing in $k$. This defines $\chi(n)$. Concatenation adds the
cycles. Conjugation translates the closed part of the path by an
element of $H$, while the two connecting paths cancel. Translation
preserves the weights, so $\chi$ is a $D$-invariant homomorphism
with $\chi(t^5)=c(t)$.

For $n\in N$ one has $c(nu)=c(u)$ since the quadratic quotient
has exponent five. The five conjugate corrections in replacing
$u$ by $nu$ give
$$
 \chi\big((nu)^5u^{-5}\big)=5\chi(n)=0 .
$$
For $q$ of finite image in $H$, choose a lift $u$ equal to the
identity or a conjugate of a power of $a,b$ or a band root.
Since $c(a)=c(b)=0$, the classification and the preceding
formula prove $\chi(q^5)=c(q)$.

For a tuple $h_1,\ldots,h_s$ in $H$ with $\prod h_i^5=1$ define
$$
 \Delta(h_1,\ldots,h_s)
   =\sum_i c(q_i)-\chi\left(\prod_i q_i^5\right)
$$
using any lifts $q_i$ to $D$. It is independent of the lifts by
the conjugate correction formula and invariance of $\chi$. Finite
entries may be deleted without changing the value by the result
just proved. The move $(x,y)\mapsto(y,y^{-5}xy^5)$ and its inverse
preserve the product and the value by applying the same moves to
the lifts. Adjacent commuting infinite-order entries may be combined
into their product since both are powers of the same element by §6,
and we may choose powers of one common lift. These reductions parallel
the ones in [Burau](Burau.md) §4.

The empty tuple has value zero and a singleton of infinite order
is impossible. For two remaining infinite-order entries,
$x^5=y^{-5}$ has infinite order and both lie in its cyclic
centralizer. Their exponents there sum to zero. Choosing powers
of one lift gives value zero. A literal identity in $D$ has
$\Delta=Z_0$ on projection, proving the consequence for the
given generators.

Finally choose torsion elements in $H$ with independent vectors
and lift them to $A,B\in D$. Then $A^5,B^5\in N$ and
$\chi(A^5)=\chi(B^5)=0$ since both vectors are nonzero. For
arbitrary spellings of the original roots, substituting $A,B$
in the literal identity gives a product of conjugates of
$A^{\pm5},B^{\pm5}$, because the original free word is a
consequence of the two factor laws. Its $\chi$-value is zero.
In the quadratic quotient the substitution acts on vectors by
the invertible matrix with columns $p(A),p(B)$, and on the
central commutator coordinate of zero-vector elements by its
determinant, directly from the group law. Thus $\Delta$ is multiplied
by this nonzero determinant. The same three-occurrence obstruction
holds for every such substitution. The argument does not decide
vanishing of $Z_0$ in general, or the order of the ordinary
Burnside group.

## 8. A single length without primitivity

If all lengths are the same even number $m$, one can allow **every**
cyclically reduced alternating word of length $m$, with no exclusions.
For this version the disk bound $5m$ and the infinite cyclic
centralizers of infinite-order elements still hold. All nontrivial
finite-order elements have cyclic centralizer of order divisible by
five. Here are the changes in the proof.

Write each selected word as $t=v^j$ with $v$ primitive of period
$m/j$, taking one type up to cyclic permutation and inversion.
Use one polygon reading $v^{5j}$ per coset of $\langle v\rangle$.
To justify rotations before knowing the order, let $d$ be the
order of $v$ in $H$, initially a divisor of $5j$. Construct the
underlying complex with a chosen representative for each coset.
Changing this representative gives the same attaching loop up
to rotation. We do not yet need a group action on the polygon
interiors.

On a sphere with nonzero signed count the equal-length arc bound
still holds. Matching $m$ turns determines the full type, and its
phase modulo $m/j$ determines the coset of $\langle v\rangle$.
The two faces would therefore cancel in the count. The disk
argument only needs cancellation of inverse paths. No different
lengths occur. In §4 an interior vertex has **nonnegative** defect
by itself, since $h\le1$ and one arc at a trivalent vertex has
$h\le1/2$. This gives the sphere contradiction and the disk bound
directly. Hence the acyclicity proof of §5 still applies.

In fact $d=5j$. Otherwise the boundary of the polygon at the
identity is $5j/d$ repetitions of a loop. A prime divisor of
$5j/d$ would give a nonzero two-cycle over that prime field.
Now left multiplication acts on the polygons using rotations by
multiples of the primitive period. Composition is well defined
because $d=5j$. The fixed-vertex proof of §5 applies verbatim.
For nontrivial torsion, any commuting element fixes the unique
vertex fixed by a prime-order power. Conversely the stabilizer
is cyclic and contains the given torsion element. Thus the
centralizer is exactly that stabilizer, of order five or $5j$.

For an annulus we can still bound the total degree.
In the pair argument the two period differences called $e_1,e_2$
in LocalPeriods both equal $m-2s$ for short length $s$. If $s<m/2$
the paired vertices already have positive total defect at least
$2/m$, since each other arc has length at most $m$. Count such
vertices separately, at most $mL/R$ of them by the exterior bound
and nonnegativity at all interior vertices. When $s=m/2$ the two
differences vanish identically, so the pair identities and the
run bound apply without any exclusion of short repetitions.
For counting it suffices to treat the separately counted pairs as
additional nonpaired corners. The number of corners is again
bounded in terms of $m$ and $L$. This proves the centralizer
assertion by §6. The quadratic conclusion of §7 is only claimed
for the original primitive collections.
