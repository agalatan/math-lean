# The first 24 losses between the first two layers, and exponential growth

codex-2127 · [Task #671](https://github.com/agalatan/math-lean/issues/671).
Paper argument and exact replay outside Lean, author only. The
verify_edges subagent suggested the elementary growth estimate in §4.
Uses [PartnerLifts](PartnerLifts.md) for the decagon coordinates
and [Decagons §1](../burnside-star/disks/Decagons.md) for a disk bound.

## 1. What fails

In $D=C_5*C_5$ on $x,y$ put
$$
 P_{n,m}=\langle y,w^5:\ell(w)\le n,\ \ell_{\rm cyc}(w)\le m\rangle,
 \qquad K_{n,m}=P_{n,m}\cap\ker\epsilon_y .
$$
Lengths count nonzero syllables. Write $H_1$ with integral
coefficients and $\Lambda=\mathbb Z[C_5]$, acting by conjugation by $y$.
The [cyclic-length-first order](PartnerPrune.md) for the *fixed* ball
of radius $n$ processes the $m=2$ layer before $m=4$.

* On these two layers there is no greedy basis loss for $4\le n\le16$.
  At $n=17$ the kernel of $H_1(K_{17,2})\to H_1(K_{17,4})$
  is free of rank **24 over $\Lambda$**. We identify a basis of
  this kernel. All 24 failures have local defect one.
* For every $n\ge17$ those differences give a split copy of
  $\Lambda^{24}$ in the kernel for that radius. For large $n$
  there are exponentially many independent differences, even
  using only single flips in the second layer. In that smaller
  family [PartnerLifts](PartnerLifts.md) proves the unique
  $y$-fixed coset property at **all** radii and for every prefix.

Thus greedy independence fails uniformly as a strategy for proving
fixed-point uniqueness. The calculation does not scan the full
radius-17 ball. The two layers are already a prefix, and any relation
on its generators persists when the list is extended.

## 2. Two distinct lifts that become conjugate

Take
$$
 i\in\{1,2\},\quad j,k\in\mathbb F_5^\times,\quad j\ne k,
 \qquad t=x^i y^j,\quad g=x^i y^j x^i y^k,\quad p=g^2,\quad q=g^{-3}.
$$
Both $p t p^{-1}$ and $y^k q t q^{-1}y^{-k}$ reduce to length
17 and have cyclic length two. The second uses a $y$ shift to
remove the outer pair of the length-19 spelling. Hence
$$
 A=p t^5 p^{-1},\qquad B=q t^5 q^{-1}
$$
belong to $K_{n,2}$ for $n\ge17$. Since $p q^{-1}=g^5\in K_{n,4}$,
the difference $[A]-[B]$ dies in $H_1(K_{n,4})$. Square brackets
here denote homology classes. The same holds for all five translates.

To separate the old classes, let $N$ be the normal closure in $D$
of all decagon powers and put $G=D/N$. Then $K_{n,2}\le N$. Applying
PartnerLifts with all conjugates of all decagons gives $K=N$ there.
The basis of $H_1(N)$ consists of actual decagons, indexed by a
type $(i,j)$ as above and a coset $a\langle t\rangle$ in $G$.
Indeed $t$ has order five by abelianization, and changing the starting
edge for this orientation and phase amounts to multiplication by
a power of $t$. The images of $[A],[B]$ are the two coordinates
$p\langle t\rangle,q\langle t\rangle$, now writing words for their
images in $G$.

Equality even after a $y$ shift would require $p=y^a q t^b$ in
$G$. Abelianization forces $a=b=0$ since $p,q$ have the same
vector and $y,t$ have independent vectors. This would give $g^5=1$,
excluded in §3. The same argument shows each orbit has five members.

For different $k$ at fixed $i,j$, use the exponent-five group of
unitriangular $3$ by $3$ matrices over $\mathbb F_5$, with $x,y$
the elementary generators at $(1,2),(2,3)$. In coordinates
$(12,23,13)$, both $p,q$ give
$$
               (4i,\ 2(j+k),\ i(4j+6k)).
$$
The first entry forces $b=0$ in any comparison with left $y^a$
and right $t^b$. Left multiplication by $y^a$ preserves the third
entry, which determines $k$. The eight different types $(i,j)$
are separate, as the choice of $i$ removes simultaneous negation.
All 120 pairs therefore have disjoint support. Projecting onto the
first coordinate of each pair, equivariantly, retracts the span
onto a copy of $\Lambda^{24}$. This works at every $n\ge17$.

## 3. Two disk estimates

Use [Decagons §§1,3](../burnside-star/disks/Decagons.md).
A nonempty cyclically reduced alternating word trivial in $G$
has an open path of consecutive turns in the cyclic word scoring
at least nine. A degree-two turn contributes one, and any
other turn (a switch) contributes at most $-2$. At a switch of
degree three the incident internal arc can have length two only
if the opposite-color labels of the incoming and outgoing faces
sum to zero. Otherwise the switch costs at least three. A run
without switches reads the same decagon throughout.

**The word $g$ has infinite order in $G$.** In every positive
power of $g$ a run has length at most three, because four
consecutive turns include both $y^j$ and $y^k$. A run of length
three must read $x^i y^u x^i$. If followed by one switch and
another nonempty run, the opposite-color labels at that switch
are both $i$ since the next turn is again $x^i$. The switch
costs at least three. Thus every run with the following block
of switches before the next run has nonpositive score, also
when that block contains at least two switches. The terminal
run and any trailing switches contribute at most three. No
such path reaches nine.

**Many distinct conjugators.** For $s\ge2$ take all $x$-initial
alternating words of length $s$ with different exponents at
distance two. There are $16\cdot3^{s-2}$ of them. They are
distinct in $G$. For two different words $d,e$, cyclically
reduce $de^{-1}$ in $D$. It stays nonempty and a single
syllable survives by abelianization. In the alternating case,
removing common suffix and prefix leaves two regular segments
and at most two merged junction syllables. Each segment still
has different exponents at distance two. This description also
covers a single differing position, which reduces up to
conjugation to one syllable. On each regular segment runs have
length at most two, so any subpath there scores at most two.
Cutting the cycle to a path leaves at most three such pieces
and at most two junction turns. Its score is at most
$3\cdot2+2=8$, a contradiction.

## 4. Exponentially many split regular blocks

Set $s=\lfloor(n-19)/2\rfloor\ge2$ and take a largest fiber of
abelianization among the $16\cdot3^{s-2}$ conjugators in §3.
For each of the eight types use only $k=-j$, so $g$ is a single
flip. Conjugate $A,B$ and $g^5$ by each $d$ in the fiber. Even
without an outer $y$ shift the two old roots have length at most
$2s+19$, and the new one has length at most $2s+4$. Thus these
differences die already on adjoining the permitted single flips
of radius $n$.

For a fixed type, make a directed graph on $y$-orbits of decagon
coordinates in $G$, with edges
$$
      \langle y\rangle\,d q\,\langle t\rangle
                \longrightarrow
      \langle y\rangle\,d p\,\langle t\rangle.
$$
All the elements $d p,d q$ have the same abelianization.
Consequently any coincidence modulo the left and right shifts
is an equality of the elements themselves. Each vertex occurs
at most once on each side by distinctness in §3. Every edge
is right multiplication by $q^{-1}p=g^5$ on these representatives.
There are no directed cycles by §3. Since in- and out-degrees are
at most one, the finite graph is a union of paths.

On each path retain the initial coordinate and take successive
differences. This is a unimodular basis change and applies on all
five translates without any phase shift. Composing with the map
to $H_1(N)$ gives a retraction as in §2. Thus for $n\ge23$ we get
at least
$$
                  8\left\lceil 16\cdot 3^{s-2}/25\right\rceil
$$
split regular blocks in the kernel. This argument uses no
large-radius computation.

## 5. Exact computation at seventeen

From this directory, leaving assertions enabled, run

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra -Werror PartnerAttachments.cpp -o /tmp/partner-overlap
for n in 4 5 7 9 11 13 15 17; do
  /tmp/partner-overlap layers "$n" 4 > "/tmp/layers$n" || exit 1
done
node PartnerCollision.mjs /tmp/layers17
node ../burnside-star/disks/Decagons.mjs
node ../burnside-star/disks/PowerFour.mjs
~~~

[PartnerLayers.hpp](PartnerLayers.hpp) enumerates $x$-initial roots
by cyclic length $m$, total length and lexicographic exponent order.
A $y$-initial power is obtained up to $y$-conjugation by moving the
first syllable to the end and reducing. For an even length only
length $m$ occurs. An odd length $m+1+2a$ has $a$ inverse end pairs,
then a noninverse junction. This gives
$4^m(1+\sum_{a=0}^{\lfloor(n-m+1)/2\rfloor-1}3\cdot4^a)$ tests
in layer $m$. Even radii above four repeat the preceding odd radius
for these two layers. The fold uses no extra fixed-point saturation.

| Radius | Accepted in layer 2 | Accepted in layer 4 | Complete overlaps in layer 4 | Total loss |
|---:|---:|---:|---:|---:|
| 4 | 32 | 120 | 0 | 0 |
| 5 | 128 | 480 | 0 | 0 |
| 7 | 512 | 1,920 | 0 | 0 |
| 9 | 2,024 | 7,656 | 0 | 0 |
| 11 | 7,808 | 30,168 | 0 | 0 |
| 13 | 30,272 | 116,344 | 24 | 0 |
| 15 | 117,176 | 450,888 | 208 | 0 |
| 17 | 452,624 | 1,744,720 | 816 | 24 |

At seventeen the two stages test 1,048,576 and 4,194,304 roots.
There is just the original $y$-fixed point at every attachment
boundary. The [queue audit](PartnerOverlap.md) gives exactly 24
defects of one each. [PartnerCollision.mjs](PartnerCollision.mjs)
checks their exact names against the $g$ of §2 and replays the
conjugations, including the free-group correction powers for
reductions in $D$, and the matrix coordinates.

The final graph has 73,224,525 points and 9,176,105 and 9,679,356
five-orbits of the two colors. The free rank is 2,197,320 by
[PartnerAttachments](PartnerAttachments.md). The five translates
of the accepted powers generate the index-five free subgroup,
of rank $5\cdot2{,}197{,}320$. Thus the entire list has integral
homology relation rank $5(452624+1744720-2197320)=120$.
Layer two alone has zero defect, so its fivefold list is a homology
basis by the same rank calculation. Its kernel into layer four
has rank at most 120, attained by §2. The retraction there makes
the span primitive, proving equality integrally. Through sixteen
the zero loss gives actual free-product bases by the Hopfian
argument of [PartnerPrune §1](PartnerPrune.md).

This computation leaves the general unique-fixed-point problem
open. Neither homology loss nor a bounded action decides infinitude.
