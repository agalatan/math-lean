# Adjacent periods in a minimal fifth-power identity

codex-8e3d · [#277](https://github.com/agalatan/math-lean/issues/277) · paper argument outside Lean, pending independent review

Let $D=C_5*C_5$ on $a,b$ and use the [quadratic coordinate](Connected.md)
over $k=\mathbb F_5$ given by
$$
 (p,z)(p',z')=(p+p',z+z'-\det(p,p')/2),
 \qquad a\mapsto((1,0),0),\quad b\mapsto((0,1),0).
$$
Set $c(q)=z(q)$ if $p(q)=0$, and $c(q)=0$ otherwise.
This function is invariant under conjugacy since the pairs with $p=0$
are central. Also $c(q^j)=j c(q)$, including when $5\mid j$ since the
coordinate group has exponent five.
Consider literal identities
$$
                 \prod_i q_i^5=1,\qquad Z_0=\sum_i c(q_i)\ne0.
$$
Their existence in $D$ is equivalent to their existence in the free group.
To lift an identity, append conjugates of powers $a^{\pm5},b^{\pm5}$,
whose roots contribute zero. By [Walk](../disks/Walk.md), with its stated
finite input, finiteness of $B(2,5)$ would imply existence.

Drop roots conjugate into a factor. Among identities as above minimize
the multiset of cyclic syllable lengths, comparing multiplicities at the
**largest** length where they differ. This is well-founded since the
maximum length cannot increase in a descending chain. Call the length
of the cyclically reduced root of a face its period.

**Result.** In the spherical diagram described below suppress bivalent
vertices. Call a remaining vertex mixed if the ratio of largest to smallest
incident period is greater than $501/500$. Then **more than $1/8600$ of
the corners** of the resulting diagram lie at mixed vertices. In particular
there must be two periods differing by this ratio at a single vertex.
The estimate is independent of the number of roots, their lengths and
their conjugators. It leaves open whether diagrams with such vertices
can support $Z_0\ne0$.

## 1. What minimality forbids

Write each root as a conjugate of a cyclically reduced alternating word
$u$ of even syllable length $m\ge2$. A turn means one syllable, recorded
by its color (factor) and its nonzero exponent in $k$. The cyclic word
$u$ is primitive in the sense of having no smaller period. A repetition $t^j$ with $j>1$ could be replaced by $j$
copies of $t$ with the same conjugator.

Nor can $u$ be shortened modulo the normal closure in $D$ of the fifth
powers of roots of cyclic length strictly less than $m$. If $u=nv$ with
$n$ in this normal closure and $v$ shorter, expand
$$
                    (nv)^5=\left(\prod_{j=0}^4 v^j n v^{-j}\right)v^5 .
$$
Each correcting fifth power occurs five times up to conjugacy. Also
$c(v)=c(u)$ since the coordinate group has exponent five. Thus the
replacement preserves the total while decreasing the multiset.

In particular, for even $e>0$ with $5e/2<m$, no cyclic segment of $u$
of length $5e/2$ can have period $e$. Rotate to start with this segment,
which is a prefix of $P^5$ for its first $e$ turns $P$. Replace the segment
by the inverse of the remaining suffix in $P^5$. Even at this exact
half-length the replacement shortens the cyclic word. Its first turn
has the color of the last turn of $P^5$, opposite to the original first
color. It therefore merges with the unchanged cyclic predecessor.

## 2. The diagram and the lengths of its arcs

Map a sphere with one open disk removed per root to the two presentation
complexes of the cyclic factors joined by an interval. Orient the boundary
loops consistently to read the cyclic $u_i^5$, with each turn an excursion
from the interval midpoint through one side and back. The identity gives
this map by cutting from a basepoint to the boundary loops along paths
representing the conjugators and filling the resulting null word.
Use a piecewise linear map in the interval and a regular interior point
as midpoint. Its preimage consists of disjoint arcs with endpoints on the
boundary and possibly circles.

Every loop in the punctured sphere maps into $D'$ since the boundary
loops normally generate and each maps to a fifth power. A loop inside
a region of one color therefore has trivial image since that factor
injects into $D_{\rm ab}$. Any simple closed curve with trivial image
separating two nonempty sets of holes would give two identities by
cutting and capping, each on a smaller multiset. The totals add to
$Z_0$, contradicting minimality. Thus circles in the preimage are
inessential and can be removed by filling their disks on the outer side
of the midpoint. The remaining regions are disks. Indeed an interior
simple closed curve of a region bounds a disk without holes on one side,
and that disk contains no arcs since their endpoints are on the holes.

Dualize the arcs and cap the holes. The resulting connected graph on
the sphere has one vertex per region, one edge per arc and one face per
hole. Corners around a vertex have the same color and their exponents
sum to zero by the boundary relation of the region. All are nonzero.
Each face reads the turns of $u_i^5$ and has perimeter $5m_i$. There
are no univalent vertices. An all-bivalent graph would give two inverse
boundary words and zero total. Suppress every chain of bivalent vertices,
calling the resulting edge an arc of length $l$ equal to its number of
original edges. There are $l-1$ interior turns. The faces run oppositely
along this arc. Their interior turns are negatives of each other by the
bivalent vertex equations. We keep the original turn sequences when
indexing positions, including those suppressed turns.

Count every incidence, allowing repeated faces, vertices and edges.
For two incident periods $m\ge n$ we use the following bounds.

* If $m=n$ then $l\le m$. Indeed $m$ matching interior turns would
  identify the two whole periodic sequences up to inversion. For
  distinct faces take an original midpoint-preimage arc joining their
  holes in this band. Based at its endpoints the boundary loops have
  inverse images, and the arc maps to a point. The outer boundary of a
  neighborhood of the two holes and the connecting arc is null in $D$.
  Delete the pair by filling it. Their contributions cancel. For two
  occurrences of one face this would make its root conjugate to its
  inverse, impossible already on the cyclic turns. A color-preserving
  reversal of an even alternating cycle acts by $i\mapsto j-i$ with
  $j$ even, hence fixes a position and would negate a nonzero turn there.
* If $m>n$, then $l\le m+n$. Otherwise comparing the first $m$ common
  interior turns with those shifted by $n$ gives an $n$-shift symmetry
  of the entire primitive $m$-cycle. If $m>5n/2$, the shortening in §1
  also gives $l\le 5n/2$.
* If $m>n$ and $e=m-n$ satisfies $5e/2<m$, then $l\le m+e/2$.
  Otherwise number the common interior turns on the longer periodic
  sequence $U$ starting at zero. For $0\le i<l-1-n$ one has
  $U_i=U_{i+n}=U_{i-e}$. These at least $3e/2$ consecutive equalities
  give $5e/2$ consecutive turns of period $e$, contrary to §1.

## 3. Curvature and a trivalent constraint

For an arc between periods $m,n$ assign to **each end** the quantity
$$
                 h=\frac l2\left(\frac1m+\frac1n\right).
$$
Define $D(v)=\frac52(d_v-2)-\sum h$, summing over the $d_v$ incidences
at a vertex. The sum of the $h$ terms over all vertices is five times
the number of faces by their perimeters. Euler's formula gives
$$
                            \sum_v D(v)=-10.                 \tag{1}
$$
Always $h\le 5/2$. For $1\le r=m/n\le5/2$, the bound $l\le m+n$ gives
$h\le(2+r+1/r)/2\le 2.45$. For $r>5/2$ use $l\le5n/2$.
Consequently $D(v)\ge-5$.

All decimal constants below are exact rationals. At a vertex that is
not mixed, let $R$ be its smallest incident period. For each arc with
periods $m\ge n$ we have
$$
 l\le m+(m-n)/2\le1.003R,\qquad
 h\le\frac{(3r-1)(1+1/r)}4
    =r-\frac{(r-1)^2}{4r}\le1.002 .
$$
Here the equal-period bound in §2 covers $r=1$.

At such a trivalent vertex let the periods be $m_1,m_2,m_3$. At least
one intervening arc has
$$
                  l_{ij}\le (m_i+m_j-m_k)/2.               \tag{2}
$$
Otherwise inspect the turns at exactly these positive integer distances
along all three arcs from the vertex. They would be interior. On each
face the two indicated distances add to its period, so the two turns
agree. Across each arc the turns are opposite. The odd cycle of sign
reversals contradicts nonvanishing. In particular one arc has length
at most $.502R$, hence $h\le .502$ on it and $D(v)\ge-.006$.

Call a nonmixed trivalent vertex good if two arcs have length at least
$.95R$ and the remaining arc has length at least $.45R$. Its unique
short arc satisfies (2). Every other nonmixed vertex satisfies
$D(v)\ge .015d_v$. Indeed for a trivalent vertex failing the first
threshold the subtracted sum is at most $.95+1.002+.502$, and if the
short arc fails its threshold the bound is $2(1.002)+.45$.
For $d_v\ge4$ use $D(v)\ge2.5(d_v-2)-1.002d_v$.

Call a good vertex paired if the far end of its short arc is also good.
That arc must be short at the other end too, since the incident face
periods are common to both vertices so their local minima differ by a
factor at most $1.002$. A short loop would give two short incidences at
a good vertex and is impossible.

## 4. A pair has nonnegative total defect

Let $v,w$ be paired across an arc of length $s$. Denote the incident
periodic turn sequences by $F,G$ of periods $m,n$, based at $v$.
Take $F$ running from $v$ to $w$, so the turns at $w$ are $F(s)$ and
$G(-s)$. The third faces at $v,w$ have periods $M,N$ respectively.
A central corner is the corner between the two long arcs at a good
vertex. Call its other two corners outer corners.

All four periods lie between $m/1.002$ and $1.002m$. Each long arc
has length greater than $.948m$, and $.449m<s<.503m$. Number the
central sequence $A$ at $v$ from zero. On the interiors of the long
arcs the sign relations are $F(-x)=-A(x)$ and $G(x)=-A(-x)$.
At $w$ the corresponding relations for the central sequence $C$ are
$F(s+x)=-C(-x)$ and $G(-s-x)=-C(x)$. For every integer
$.055m<x<.945m$, each of $x,M-x,N-x$ is positive and less than
$.948m$. Periodicity thus gives
$$
                F(-x)=G(M-x),\qquad F(s+x)=G(-s+x-N).       \tag{3}
$$

For the first equality use $x=m-t$. For the second use $x=t+m-s$
in the first window below and $x=t-s$ in the second. This gives
$$
\begin{aligned}
 G(t-m+M)&=F(t)=G(t+m-2s-N) &&(.06m<t<s-.06m),\\
 G(t-m+M)&=F(t)=G(t-2s-N)   &&(s+.06m<t<.94m).
\end{aligned}
$$
The differences of arguments, adjusted by multiples of $n$, are
$$
             e_1=2m-2s-N-M+n,\qquad e_2=m-2s-N-M+2n.
$$
Both are even and $|e_i|<.112m$ by the bounds above. Each window has
length greater than $.329m$. If $e_i\ne0$ then $m>17$ since $|e_i|\ge2$,
so there are more than $.329m-1>1.5|e_i|$ consecutive integer equalities.
They force a segment of period $|e_i|$ of length at least $5|e_i|/2<n$
in $G$, impossible by §1. Therefore
$$
                   m=n,\qquad 2s=3m-M-N .
$$
From (2) at the two ends $2s\le2m-M$ and $2s\le2m-N$, giving
$M,N\ge m$.

Now both equalities in (3) give $F(t)=G(t+M-m)$ where applicable.
Indeed the second gives offset $-2s-N=M-3m$. The first covers all
residues modulo $m$ except possibly within $.055m$ of zero and the
second except possibly within $.055m$ of $s$. These neighborhoods are
disjoint. Thus this identity holds for all integer $t$.

Neither long arc at $v$ can have length greater than $M$. Otherwise
$A(0)=-F(-M)=-G(0)$ or $A(0)=-G(M)=-F(0)$, forcing the third turn at
$v$ to vanish. Consequently
$$
 D(v)\ge 2.5-\left(1+\frac Mm+\frac sm\right)
       =\frac{N-M}{2m},\qquad D(w)\ge\frac{M-N}{2m},
$$
where the second estimate follows by exchanging the two ends. This
proves the pair bound without any assumption on the degrees at the far
ends of the long arcs.

## 5. Counting the mixed corners

Let $P$ count paired vertices, $S$ count the other good vertices and
$B,H$ count **corners** at the remaining nonmixed vertices and at
mixed vertices respectively. Then $S\le B+H$ by following the short
arcs. Equations (1) and §4 give
$$
 -10\ge .015B-.006 S-\frac53 H
       \ge .009 B-1.673 H .                                 \tag{4}
$$
In particular there are mixed vertices. To bound their proportion we
also need to count the paired vertices.

At a paired vertex use the notation of §4. On the two long arcs the
identity $A(x)=-F(-x)$ holds for every $0<x<M$. Indeed it follows
directly when $x$ is inside the first long arc, and from
$A(x)=-G(M-x)=-F(-x)$ when $M-x$ is inside the second. These ranges
cover the open period. Thus if a long arc ends at another paired vertex
its length is exactly $M$. For $0<l<M$ one has $A(l)=-F(-l)$ and $A(M-l)=-G(l)$. Thus a
shorter length on either side would give opposite turns at that trivalent
endpoint and force its third turn to vanish.

Along such a long arc the central side cannot switch. At either end
the central period is at least the outer period by §4, so a switch
would require equal periods $M=m$. In this case $F(0)=G(0)=p\ne0$
and $A(0)=-2p$. Along the long arc the turns of its two faces recur
unchanged at the far end since its length is their common period.
The third turn there is therefore $p$. At either end the two outer
turns must agree by §4 in this equal-period case. Since $-2p\ne p$,
the central side stays the same.

Follow a face of period $m$ from a paired outer corner. So long as
the vertices remain paired, the corners stay outer and the arcs
alternate short and long. Across a short arc this follows from its
being short at both ends, and across a long arc from the preceding
paragraph. Each short and long pair accounts for more than
$(.449+.948)m$ and less than $(.503+1.004)m$ of the perimeter.
A whole face of these corners is impossible since three such pairs
fall short of $5m$ and four exceed $5m$. A run before a nonpaired
corner has at most seven paired outer corners, since eight outgoing
arcs already contain four pairs.

Assign each paired outer corner to the next nonpaired corner along
that face. This counts occurrences even on a face visiting the same
vertex more than once. We obtain
$$
 2P\le7(3S+B+H),\qquad
 3P+3S+B+H\le46(B+H)<8600H ,
$$
using $S\le B+H$ and then (4), since $46\cdot1682<8600\cdot9$.
The left side of the final bound is the number of corners after
suppression. This proves the claimed proportion.

## 6. A restriction at every cutoff

There is another consequence of the same minimality that does not
require a diagram. For $t\ge0$ put
$$
 H_t=D/\langle\!\langle u^5:\ell(u)\le t\rangle\!\rangle
$$
where $\ell$ is **cyclic syllable length**. In the projected identity
discard the entries of length at most $t$. If at least two entries remain,
no proper nonempty consecutive block of the remaining fifth powers has
product one in $H_t$. This holds after cyclic rotation and after any
sequence of adjacent moves
$$
                     (x,y)\mapsto(y,y^{-5}xy^5)
$$
on the roots, or their inverses. In particular the successive partial
products give a closed path with no repeated vertices except its endpoints.

Indeed the moves preserve the product of fifth powers in $D$, the
multiset of periods and the total $Z_0$. Use them to move all the
discarded entries to the end and then to arrange the surviving entries
as required. Crossing a discarded entry does not change a surviving
root in $H_t$. Lift the chosen block to the corresponding product $V$
of fifth powers in $D$, rotating the full identity to write it as
$VW=1$. Both parts contain a root longer than $t$.

If the block vanishes in $H_t$ then $V$ has another expression $U$ in
$D$ using only fifth powers of roots of cyclic length at most $t$, with
arbitrary conjugators absorbed in the roots. Now $VU^{-1}=1$ and
$UW=1$ are identities with strictly smaller period multisets. Their
totals add to $Z_0$, because inversion negates the contribution of
each root in $U$. This contradicts minimality.

More generally if the image of $V$ is the image of $h^5$ for $h\in D$,
then at least one of $V,W$ has all root lengths at most
$\max(t,\ell(h))$. Otherwise use the same argument with $U$ containing
one additional factor $h^5$. No assumption that $H_t$ is finite, or
that fifth roots in $H_t$ are unique, enters this restriction.
