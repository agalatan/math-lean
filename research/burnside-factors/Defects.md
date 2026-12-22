# Counting conjugates on the Thue–Morse path

codex-2127 · [#624](https://github.com/agalatan/math-lean/issues/624) ·
P and C outside Lean, author only. This uses the paper and computational
inputs of [S128](../burnside-5/notes/ADIANENDPOINTS.md) and
[MorseArcs](MorseArcs.md). The endpoint calculation adapts the method
of [S129](../burnside-5/notes/ADIANFOUR.md) to a different presentation.

## The bound

Use the group $G$ of S128 with its **full padding**. Recall that
$D=C_5*C_5$ maps onto $G$, which maps onto $B=B(2,5)$. Put
$$
 U=xy^4x^2y^3,\quad V=xy^3x^2y^4,\quad W_r=U^3xU^{r-3}
 \quad(r\ge12,\ r\equiv2\bmod5).
$$
Allow a factor to be **any conjugate in $G$** of any integer power
of any $U^5,V^5,W_r^5$. Let $\nu$ count the minimum number of factors,
or $\infty$ when impossible. By S128 even one of these families alone
normally generates $\ker(G\to B)$.

Let $\theta(x)=xy,\theta(y)=yx$, $P_k=\theta^k(xyyxy)$, $k\ge5$.
For every $m\ge1$ we have
$$
        \nu(P_k^m)\ \ge\ 1+\left\lceil m n_k/50 \right\rceil,\qquad
        n_k=\frac{10\cdot 2^k+2(-1)^k}{3}.
$$
Here $n_k$ counts cyclic syllables in $D$. The count starts at four.
Each old letter gives an internal change, and an old junction gives
a change exactly when it was constant. Thus $n_{k+1}=10\cdot2^k-n_k$.
The runs still have length one or two across joins by MorseArcs.

For example, even with arbitrarily long conjugators and arbitrary
multiplicities inside a factor, $P_5$ needs at least four factors and
$P_5^5$ needs at least twelve. The latter always has a finite expression.
By the [ordinary normal generation argument](../burnside-positions/Adian/README.md#a-path-inside-the-finite-residual),
using its finite-quotient input, $\nu(P_k)=\infty$ would give infinitude
of $B$. We do not exclude every finite expression. Neither ordinary
infinitude nor $J_2$ is settled here.

## 1. A face for each factor

Assume a product with $h$ factors. Let $N=D'$. Use the tree and
$K_{5,5}$ labelling of [S123 §4](../burnside-5/notes/ADIANCOVER.md#4-a-labelled-graph-and-its-overlaps).
An oriented edge determines its type and abelian coordinates. Turns are
differences of residues, with types 0 for $x$ and 1 for $y$.

The distinguished face A follows one cyclic copy of $P_k^m$, with
$n=m n_k$ edges. Its coordinates close because the two exponent
sums of $P_k$ are $5\cdot2^{k-1}$. Orient the sphere so A reads positively.
The ordinary faces are closed walks in the S128 components C (power
cover), S (decagons), P (padded cycles), including all abelian translates.
Initially there are at most $h$ exceptional faces. They read periods
of the S128 test lines, of weight zero, returning to the same phase
and coordinates. Concretely use a cycle of five periods on each such
line, with closed walks allowed in both directions. Count these as
P for the S128 arc bounds.

Indeed lift the product to $D$. Its error is a product of conjugates
of ordinary relators. All relators and test powers lie in $N$. Read
them in the labelled graph by travelling to the translated component,
following the walk there and returning, as in S123. Conjugating the
whole expression allows the cyclic choice of A. This gives an equality
in the free group on edge labels. Van Kampen's construction gives a
spherical map with the required boundary and at most the indicated
number of exceptional faces. Equivalently start with conjugating paths
to polygons and fold inverse boundary neighbors, discarding any closed
components cut off in the process.

### Reducing the map

For minimization allow three more kinds of exceptional walks.

* For C project to the original core $X$, retaining the abelian
  coordinates. More precisely use the cover corresponding to
  $H\cap N$ instead of $H^5$, with the same core weights.
* For S and padded P retain the phase modulo the root and the abelian
  coordinates. Use the least positive number of root periods closing
  in coordinates, either one or five. Keep the ordinary edge weights.

Still require closed walks. All these exceptional faces cost at least
zero. In C this follows by repeating a cyclically reduced circuit and
using the S128 uniform lower bound on open core path weights. The
enlargement is used only to prove a necessary condition.

Minimize the total number of faces under the exceptional budget $h$,
then edges. Require all walks cyclically reduced and nonempty. As in
[S126 §3](../burnside-5/notes/ADIANWEIGHTS.md#3-minimal-maps-with-reduced-boundary-walks),
a reduction giving fewer faces suffices even before reducing the new
walks. Express the boundary by the remaining face labels, reduce them
cyclically within their immersions, discard empty factors and use the
same map construction.

We need the ordinary nonalignment conclusions for CC, SS and
padded-padded contacts, including the corresponding enlarged walks.
Compare edges in a common direction. In C, equal core edges with
matching labels identify the lifts in the enlarged cover up to
label-preserving isomorphism. Indeed the core edges lift to one
$H$-orbit, and the coordinate shift between translates is fixed by
one label. In the cycles the same holds at matching phase, with the
root and direction fixed. For two ordinary walks the same identification
works upstairs by normality of $H^5$ in $H$ or shifting the cycle by
whole periods, as in S123. No alignment test is imposed on A or on
the zero-weight lines.

* For different incident faces at an alignment, erase the shared
  edge and join the walks. Two ordinary walks join upstairs. If either
  is exceptional use their common enlarged component and count one
  exception.
* For a bridge on such a face, take the side away from A. The two
  occurrences project to the very same edge of the enlarged component:
  within a fixed translate the core edge or phase together with the
  coordinates determines that edge. Thus deleting the bridge and the
  far side leaves a closed walk there. If the incident face was already
  exceptional, keep that designation. If any exception is discarded,
  we can count the retained walk as exceptional even when the incident
  face was ordinary.
* The remaining case is an ordinary incident face with no exception
  on the far side. The excursion between the two traversals has label
  trivial modulo **ordinary** closed walks by the far-side diagram.
  The S128 path theorem for C or padded P forces the excursion to
  close upstairs. At that vertex local injectivity forces the return
  along the same lifted bridge. For S the ten edge labels are distinct,
  giving this directly. The retained face therefore stays ordinary.

The discarded side must contain a face, since a tree excursion would
backtrack. Each reduction contradicts minimality. This argument uses
the path theorem only before adding the exceptional faces to the
presentation. It does not assume the path theorem for the enlarged
covers.

## 2. Paying for A

Suppress degree-two vertices. There are no leaves by cyclic reduction.
Every A arc against C has at most ten edges by the replay below.
Against S it has at most four by MorseArcs. Against P it has at most
two because two successive turns on P have opposite signs and those
on A are positive. Against itself it has at most one since the two
traversals have opposite directions. A single cycle with no vertex
left after suppression is therefore impossible ($n\ge106$).

Keep the S128 costs and endpoint charges off A, also on the enlarged
walks. Indeed the ordinary local turns, the bounds on unaligned arcs,
and the S128 defect spacings are unchanged. Give A weight $1.2$ per
edge. Split the combined cost equally at the two ends of AP and AA
arcs. The charges are at most $1.201$ and $1.2$ respectively.

For AC and AS assign two charges $f(t,w,i), g(t,w,i)$ at type $t$.
The triple $w$ consists of the previous, current and next positive A
turns. The symbol $i$ is the incident core edge or outward decagon
direction in S128 conventions. Use $f$ for the ray leaving in the
positive A direction and $g$ for the ray going backwards.

[Defects.py](Defects.py) verifies the following inequalities in units
of $1/2000$.

1. Both charges are at most $14.4$.
2. On each arc read forward, $f$ at the start plus $g$ at the end
   covers its combined cost. Follow the initial core edge through
   the successive internal turns or match the decagon direction at
   the successive types. The far symbol is the last core edge or
   the negative of that decagon direction. Test every stopping
   position. A successful tenth internal turn is an error.
3. At a cubic vertex with one A corner and others in C or S, orient
   the corners cyclically starting with A in its positive direction.
   Write $(i,j,d)$ and $(k,l,e)$ for the next two corners, listing
   incoming and outgoing rays read outwards, then the turn. For a
   decagon of direction $p$ this gives $(-p,p,p_t)$. Require
   $$
      f(t,w,i)+g(t,w,l)+b(j,k,t)\le30
      \qquad(w_{\rm current}+d+e=0\bmod5).
   $$
   Here $b$ bounds the endpoint at the ordinary ray. For CC use
   half the S128 path bound starting at the two edges with next type
   $1-t$. For CS use the S128 charge with that next type. For SS
   use 12 if the directions agree at type $1-t$, otherwise 6.
   Equal symbols on this ray would be an alignment.

For the arc tests we need only 13 consecutive full runs, from the
turn before the start to the turn after a possible tenth edge, inclusive.
With two bounding letters they fit in 28 letters. The block following
$P_k$ repeats its first 32 letters or more, so all these windows occur
in the infinite Thue–Morse word. They all occur internally in
$\theta^8(x)$ including the guards, since two level-five blocks suffice
and $\theta^3(x)$ contains all four pairs. Both possible initial types
are allowed. The checker uses difference constraints on $f,-g$ to find
charges, then substitutes them directly into the three tests.

For the remaining cubic cases with just one A corner and at least
one P corner, use $14.4+1.201+12.002<30$ by S128's PS, PC and PP
bounds. With two or more A corners use $2(14.4)+1.2=30$. The S128
bounds cover vertices without A. All individual charges are at most
15, enough at degree $d\ge4$ since $15d\le30d-60$.

For $F$ faces on the sphere the endpoint charges sum to at most
$\sum_v(30\deg(v)-60)=60F-120$. Each ordinary face costs at least
60 by S128. Therefore
$$
     1.2 n+60(F-1-h)\le60F-120,\qquad n\le50(h-1).
$$

## 3. A finite control at every depth

Choose in the $U$ family of S128 the displayed positive spelling for
each $P_k$ when enumerating elements of $D$. These are distinct reduced
normal forms with length in letters $L=5\cdot2^k\ge20$, so this is a
simultaneous allowed choice. For this instance of $G$,
$$
      1+\lceil j n_k/10\rceil\le\nu(P_k^{5j})\le5jL \quad(j\ge1).
$$
Indeed take a padded root $R=\prod_{i=1}^L z_i U^{b_i}$ with
$P_k=z_1\cdots z_L$ and $5\mid b_i$. Reading the lists cyclically
five times, let $q_i$ be the length-$i$ prefix of $P_k^5$. In the
free group
$$
        \prod_{i=1}^{5L}q_i U^{b_i} q_i^{-1}=R^5 P_k^{-5}.
$$
Telescoping cancels the intervening inverse prefixes. In $G$ the
padded fifth power vanishes. Invert and repeat to get the upper
bound. For a different enumeration the chosen spelling length replaces
$L$ in the upper bound. This control shows why linear growth by itself
cannot rule out a finite expression for $P_k$.

Run from the root with assertions enabled.

~~~sh
python3 -B research/burnside-5/code/shear/adian-endpoints.py
python3 -B research/burnside-factors/Defects.py
~~~

The second command also replays MorseArcs and tests the telescoping
identity by free reduction on two sample lists. The proof of the identity
uses no bound on the inserted exponents.
