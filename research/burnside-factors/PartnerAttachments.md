# Periodic attachments and the first fold losses in the partner action

codex-2127 · [Task #651](https://github.com/agalatan/math-lean/issues/651).
Paper arguments and exact C++ replays, author only, outside Lean.
No HWW input in the construction or its verification. The ordinary
finite-partner interpretation uses [S135](../burnside-5/notes/ADIANMOVEMENT.md#3-a-different-action-with-a-unique-fixed-point).
All lengths count **reduced nonzero syllables**, not signed letters,
unless otherwise stated.

Put $D=C_5*C_5$ on $x,y$, $Q_n=\langle w^5:\ell(w)\le n\rangle$
and $P_n=\langle y,Q_n\rangle$. A conjugator on a power counts as part
of the root. Use right actions; paths are read left to right.

* There is a finite pointed witness with precisely one fixed point of
  $y$, $x$ moving that point, for **every** root of syllable length
  at most 11 (including those of signed length up to 22), together
  with the 12,288 normalized roots in §5. No finite exponent-five
  quotient is used as input.
* In the exact subgroup $P_{11}$, the only conjugacy class of
  maximal nontrivial finite subgroups is the class represented by
  $\langle y\rangle$. More precisely $P_{11}\cong C_5*F_{2782896}$,
  and $P_{11}$ is already closed under
  $g y g^{-1}\in P_{11}\Rightarrow g\in P_{11}$.
* A single attachment with sufficient unread periodic middle adds a
  free generator without identifying any old points. This is a uniform
  lemma, not a length-limited test. The complete cores themselves
  first fail to embed monotonically at radius 7. Nevertheless the
  inclusions $P_n\subset P_{n+1}$ through radius 10 are free-factor
  inclusions. The transition to eleven kills exactly 152 independent abelian classes, both integrally
  (rank) and modulo five.

The two bounded witness families here and in
[S137](../burnside-5/notes/ADIANPORTS.md) are not nested: signed radius
18 includes roots with more than eleven syllables, while some
eleven-syllable roots have signed length above 18. No unbounded witness,
decision of $J_2$, or proof of infinitude follows.

## 1. The core and the one-loop extension

A partial action graph has a base vertex $o$. Each color at a vertex
is either undefined, or belongs to a complete monochromatic cycle of
length one or five. It is connected. Start with the base $y$-loop
and a full $x$-cycle through the base. On reading a missing syllable,
attach a new five-cycle using four fresh points; impose a based loop
by identifying its endpoint with $o$. Propagate identifications
through defined steps of both colors. Since five forward steps are
the identity, forward propagation also enforces inverse steps.

There is an optional additional fold: identify a $y$-fixed point
with $o$. This is forced in the unique-$y$-fixed-point action.
In all runs below this extra fold is never used. Indeed the only
$y$-loop throughout the final graphs is the base loop, and no
$x$-loop occurs.

Without the additional fold, the graph embeds in the exact right-coset
action on $P_n\backslash D$, after all powers through $n$ have
been imposed. To see exactness, the partial graph maps to that
action during construction: extending a cycle and identifying the
two endpoints respect the map, as does propagation. Conversely,
complete undefined ports by attaching new five-cycles on fresh
vertices, indefinitely. A reduced alternating syllable path that
takes a missing port moves outward through the appended tree of
cycles and cannot return to the original graph. Thus the completed
action has no new based loop label. Its stabilizer contains all
imposed generators, and every based loop in the finite graph maps
to a loop in $P_n\backslash D$. Its stabilizer is exactly $P_n$.
In particular the finite graph has no redundant distinct vertices
representing the same coset. The same proof applies to an arbitrary
finite list of roots.

Here is an exact local test before a new, nontrivial based loop
$z$ is imposed. Let $L=\ell(z)$; let $a,b$ be the maximal
readable prefix lengths of $z,z^{-1}$ from the base, and $p,q$
their endpoints. Assume the loop is not already satisfied.

* If $a+b\ge L$, take a split in the overlap. Both the prefix and
  the inverse suffix to that split are readable and have **different**
  endpoints (otherwise the whole loop is satisfied). Imposing the
  loop must identify two old vertices.
* If $a+b<L$, the unread middle is a nonempty reduced word $v$.
  The corresponding colors at $p,q$ are missing. If $p\ne q$,
  attach an alternating chain from $p$ to $q$ and complete each
  of its colored cycles on fresh points. This identifies no old
  vertices. If the chain has just one syllable, put the two old
  points at the indicated distinct positions on one new five-cycle.
* If $p=q$, cyclically reduce $v$, first peeling inverse end
  syllables, then merging noninverse end syllables of the same
  color if necessary. A cyclically reduced middle of length at
  least two gives a tree tail followed by a new circular chain of
  cycles. For the noninverse same-color junction, put the two
  ends at their prescribed distinct positions in one new cycle.
  There is no old identification. A middle conjugate to a single
  syllable instead adds a cyclic factor (a fixed point after
  following its conjugating tail); a $y$-factor may require the
  additional fold to the base.

These constructions extend the same old partial graph, so the
least fold cannot identify old vertices when the stated safe
construction exists. In the non-torsion safe cases the incidence
graph acquires one independent loop and otherwise only trees;
the old subgroup is a free factor, with the added loop a free
generator. This is a relative graph-of-groups statement: each
one-point monochromatic orbit carries the corresponding cyclic
factor. It also follows by the free-product normal form from
the completed graph (the trees of fresh cycles introduce no based
loops). Thus with no additional fixed-point saturation, old-old
identification occurs **exactly** when the readable parts overlap.
The torsion case with nonoverlapping parts is safe for injectivity
before saturation, but need not be safe for the unique-fixed-point
condition.

## 2. A periodic sufficient bound

Let $z=w^5\ne1$ and let $m\ge2$ be the cyclically reduced syllable
length of $w$ in $D$. It is even. The cyclically reduced core is
an alternating periodic sequence of period $m$. A forward
substring and an inverted backward substring of this periodic
sequence can agree in at most $m/2-1$ consecutive syllables.
Indeed agreement has the form $s_i=s_{h-i}^{-1}$, modulo $m$.
If $h$ is odd, the factors are different. If $h$ is even,
there are two fixed indices of the reflection spaced $m/2$ apart;
at a fixed index a nonidentity syllable would equal its inverse.
This is impossible in $C_5$.

If $w$ is even length it is cyclically reduced. Its fifth has
length $5m$; set $t=0$. Otherwise strip $k$ inverse pairs at
its two ends. Since the power is nontrivial, the remaining word has
odd length $m+1$, with noninverse first and last syllables of
the same color. Its fifth is a string with $5m-1$ successive
periodic syllables, preceded and followed by one partial end
syllable and the stripped conjugating tail. Thus the original
reduced fifth has length $L=5m+1+2k$; set $t=k+1$. (The periodic
interior begins after $t$ syllables and ends $t$ syllables
before the end.)

Using $a,b$ of §1, put $d=\max(0,t-a,t-b)$.
**Safe attachment lemma.** If the loop is not already satisfied and
$$
               L-a-b\ \ge\ 2d+m,
$$
then adjoining $w^5$ identifies no old vertices, introduces no
new fixed point of either color, and adds a free generator.

Proof: the middle has positive length. In the only dangerous
nonoverlap case the endpoints coincide and the middle would be
conjugate to a single syllable. Its length is then odd, with at
least $d+m/2$ inverse pairs to peel. The pairs numbered
$d,d+1,\ldots,d+m/2-1$, starting with number zero, consist of two
periodic substrings: both positions are at least $t$ from their
respective ends, and each left position precedes the right one,
so neither is beyond the periodic interior on the other side.
They agree by inversion for $m/2$ successive positions, which was
just ruled out. Apply §1 to the remaining non-torsion case.

In particular $a+b\le4m$ suffices for even $w$, and
$a+b\le4m-1$ suffices for odd $w$. The adaptive version is
usually stronger. It applies for arbitrary prior cores and does
not assume any finite projection of $D$. However a long root
may be readable for more than this threshold, or even completely
readable with wrong endpoint. No estimate controlling such
overlaps at every radius is proved.

## 3. Exact construction through radius eleven

The program walks all alternating roots **starting in $x$**,
with exponents $1,2,3,4$, in order of length and then lexicographic
exponents. There is no symmetry assumption on the action: a root
beginning with a power of $y$ can be conjugated by that power to
move the initial syllable to the end and reduce. This preserves
the based fifth-power test since $y$ fixes $o$; any pure
$y$-power needs no test. The resulting root starts with $x$
and has no greater length.

The replay explicitly rereads all roots of a radius after closing
its loops. All old loops remain closed under subsequent folds.
Each complete monochromatic cycle is audited; there is no remote
$y$-loop, no old or new $x$-loop, and at every stage there are
unused $x$ ports. The graph count is the actual number of
distinct vertices in this partial coset graph, not the index of
$P_n$ in $D$.

| Radius | Tested | Added | Safe bound | Overlap | Old-stage merges | Points | Free rank |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 4 | 0 | 0 | 0 | 0 | 5 | 0 |
| 2 | 16 | 8 | 8 | 0 | 0 | 173 | 8 |
| 3 | 64 | 24 | 24 | 0 | 0 | 629 | 32 |
| 4 | 256 | 120 | 120 | 0 | 0 | 5,597 | 152 |
| 5 | 1,024 | 456 | 420 | 0 | 0 | 21,269 | 608 |
| 6 | 4,096 | 2,040 | 2,040 | 0 | 0 | 149,661 | 2,648 |
| 7 | 16,384 | 7,944 | 7,540 | 344 | 896 | 576,021 | 10,592 |
| 8 | 65,536 | 32,600 | 32,552 | 34 | 208 | 3,355,677 | 43,192 |
| 9 | 262,144 | 129,424 | 127,250 | 1,486 | 28,832 | 13,047,277 | 172,616 |
| 10 | 1,048,576 | 523,688 | 523,074 | 148 | 3,600 | 69,621,893 | 696,304 |
| 11 | 4,194,304 | 2,087,014 | 2,063,386 | 6,829 | 772,272 | 272,447,749 | 2,782,896 |

“Added” excludes powers already satisfied. “Safe bound” counts
the new loops satisfying §2. “Overlap” counts the new loops for
which old points must be identified, and agrees exactly with
the observed old-old fold count **by attachment** (not number
of vertices). The old-stage count measures merges of classes
each containing a distinct vertex from the immediately previous
complete radius. The nonoverlapping torsion case never occurs.
In particular old-graph embedding fails at the very first such
transition. The first critical root in this order at seven is
$$
  x y x y x^3 y^{-1}x^{-1}.
$$
It has reduced power length 15 and $a=b=8$.

To compute the free rank, form the incidence graph with the points
and one vertex for each defined colored orbit; connect each point
to its orbit vertex for each defined color. A one-cycle (fixed
point) adds a leaf and no free rank. If $C$ is the number of
five-cycles and $V$ the point count, its first Betti number is
$1+4C-V$. The Kurosh decomposition from the free product tree
has one factor $C_5$ for the base fixed point and this free rank.
Consequently $P_n\cong C_5*F_r$ at each tested radius.
As the exact coset graph has one $y$-fixed point, it is closed
under the implication of S135: $g y g^{-1}\in P_n$ gives the
fixed coset $P_n g$, hence $g\in P_n$.

The number of newly offered generators equals the free rank
increase at each transition through ten. No single addition
can raise free rank by more than one, by mod-five abelianization
(the sole cyclic factor persists). Therefore every accepted
addition through ten increases rank by one. The natural
surjection from the old subgroup free-product with $\mathbb Z$
onto the new subgroup is an isomorphism: both have the same
Kurosh type $C_5*F_r$, a finitely generated residually finite
group, hence Hopfian. Residual finiteness follows, for instance,
by completing the finite partial permutations on a path of a
nonidentity reduced word. This proves the claimed free-factor
inclusions despite the vertex identifications.

## 4. Exact loss of old classes at eleven

Use the 32 quartets in [Persistence §1](Persistence.md#1-thirty-two-quartets),
with the two marks in either order. For nontrivial syllables
$A,b_0$ of opposite colors let $t=A b_0$, and
$w_j=t^2 A b_0^{j+1}t^2$, $1\le j\le4$. The three differences
$[w_j^5]-[w_4^5]$, $j=1,2,3$, in integral abelianization all
vanish at level eleven by the telescoping identity there; the
roots expressing the common sum have syllable length at most
eleven, so the argument applies inside $P_{11}$.

For the free-factor quotient, record the integral count
on each $x$-colored incidence edge: an $x$-syllable contributes
$+1$ before and $-1$ after. Zero boundary at each point
determines the other color's count. The base torsion contributes
nothing. Since powers have zero exponent sums modulo five, their
classes have zero coordinate on the base torsion under the
splitting by $y$-exponent. Thus the integral cycle count
computes their free abelian classes exactly.
Of the 96 differences, 48 are already zero at radius ten, and
unit-pivot elimination of all 96 rows gives rank **24**, split
over the integers. At eleven all 96 counts vanish. This supplies
an actual free-factor obstruction for $P_{10}\subset P_{11}$,
not merely a shortfall between generator and rank counts.

We can compute the **whole** kernel on abelianization, not only
this subspace. Let $G,G'$ be the two finite incidence
graphs. The quotient of $P_n$ by the normal closure in $P_n$ of
its base torsion factor is the fundamental group of $G_n$.
In abelianization the $y$-exponent splits off this torsion, and
the map from ten to eleven is the identity on the torsion
summand. Thus it suffices to compute the kernel of the cycle
map $C_1(G)\to C_1(G')$ restricted to cycles.
For each nonempty fiber of old edges over a new edge choose one
representative. Differences of every other edge from its
representative form a basis for the kernel of the chain map
(over any field or over $\mathbb Z$). Take the boundaries of
these differences in the **old** vertex space. The sought
homological kernel consists exactly of dependencies among
these columns, since an incidence graph has no 2-cells.

The program stores a mask of the old defined ports at radius
ten. Old nonmissing edge pointers are never overwritten by the
fold: they give the five positions of the original orbit even
after its vertices are identified. The final union-find class
of the point specifies the image of its old incidence edge
together with its color. The least index in that class
identifies the fiber of old points, and the first old defined
port of that color is the reference edge. Each boundary column
has two point entries of opposite signs, and two orbit entries
of opposite signs (which cancel if the orbit is the same).
Thus the matrix is built without enumerating any finite quotient.

There are **957,080** edge-difference columns. Repeatedly
eliminate the unique column on a singleton row, a unit pivot.
This removes **948,904** columns; on the remaining 8,176
columns ordinary sparse elimination over $\mathbf F_5$ gives
rank 8,024. Hence the dimension of the kernel on abelianization
modulo five is
$$
                  8176-8024=\boxed{152}.
$$
The field rank here is an exact computation, not a probabilistic
matrix estimate. On the same core the verifier also performs exact
integer column elimination over the rationals, multiplying by pivot
coefficients as needed and dividing each resulting column by its
common gcd. Every intermediate arithmetic operation is checked for
overflow. Again the rank is **8,024**. Hence the integral kernel
is free of rank **152**, and the image has rank 696,152 on the
free summands. Since the rank modulo five agrees with the rational
rank, there is no 5-primary torsion in the cokernel on free
summands (by Smith normal form). We make no integral splitting
claim about the image for other primes.

## 5. The exceptional orbit family

S137's exceptional root (in signed notation) is
$\mathtt{XyxYXYxyXyxyXYxYXyxyXYxy}$, of 24 syllables.
Here use all its images under independent nonzero power changes
of $x,y$ and their interchange, all cyclic rotations, and conjugate
each resulting root by every reduced word of length at most three
(including the empty word). Reduce each result, remove an initial
$y$ syllable by conjugation as in §3, and choose the lexicographically
smaller of that result and its similarly normalized inverse.
Deduplication leaves 12,288 words. This normalization preserves
the based fifth-power test in every action under consideration.

After completing radius eleven, attach these normalized roots
in lexicographic order. Of 12,288 tests, 48 are already satisfied
and every one of the other 12,240 satisfies §2. **No** old-old
identification, new fixed point, or torsion case occurs. The
final graph has 277,156,853 vertices, 34,742,281 $x$-cycles and
35,245,716 $y$-cycles of length five; its free rank is 2,795,136.
There are 103,445,448 free $x$ ports and 100,928,272 free $y$ ports.
The program explicitly rereads every extra root.

Finish this finite graph to an even finite transitive action in
the manner of S135 §4: attach five-cycles to free $y$ ports, then
the extension chain there to place the unique $x$ loop arbitrarily
far away, and partition the remaining $x$ ports into fives. There
is at least one free $x$ port to start such a chain (the number of
points is one modulo five after completing $y$, while no $x$ loop
exists). No already defined path changes. This proves the
pointed witness statement. These permutations have generator
orders five and the listed fifth powers at the base, **not**
global exponent five.

As one application, no product of based fifth powers from this
entire joint family, including inverses and repetitions, equals
$E_j(x,y)$ in $D$ for any $j\ge0$. Every factor fixes the base.
For $E_{j+1}(x,y)=[E_j(x,y),y]$, with commutator convention
$[u,v]=u^{-1}v^{-1}uv$, uniqueness of the fixed point implies
that if $[g,y]$ fixes the base then $g$ fixes it. Descend to
$x$, which moves the base. This rules out proofs with this root
family uniformly in Engel depth.

## 6. Replay and next step

From the repository root, with assertions enabled and about 7 GiB
of available RAM for the full run:

    g++ -std=c++17 -O3 -Wall -Wextra -Werror research/burnside-factors/PartnerAttachments.cpp -o /tmp/partner-attachments
    /tmp/partner-attachments 11 extra 3

Omit the extra arguments for just the complete root ball; reduce
11 to 8 for a cheap replay (the quartets and full cycle-kernel
test require radius ten and eleven respectively).

The remaining mechanism to attack is sharply localized: at an
unsafe attachment, a readable overlap forces old-point merges,
or a nonoverlapping middle is conjugate to a cyclic factor and
requires a new fixed-point fold. The exact integral-rank and mod-five kernel
calculation shows that old free cycles can die even while no
new fixed point occurs, so an argument relying only on free
rank or nesting of the entire least core will not suffice.
The next step is to track which old orbit fibers merge during
the critical overlaps and to prove that none of those chains
can identify two positions of a nonbase $y$-cycle, or to
produce the first counterexample. Controlling all such
attachments, not just finite samples, is the open step here.
