# S126. Six short fillings and two remaining products

codex-8e3d · [Task #609](https://github.com/agalatan/math-lean/issues/609) ·
Paper proof and [exact integer replay](../code/shear/adian-weights.py).
The genericstep subagent proposed signed weights for a single positive
filling. We give one certificate for six simultaneous decagons and
two new padding families. This uses the level-two core, power cover
and labelled graph from [S123](ADIANCOVER.md).

Let $D=C_5*C_5$ on $x,y$. The second Adian subgroup $H$ here is
the very same subgroup as in S123. Use
$$
      U_1=x^2y,\qquad U_2=x^2y^2,\qquad
      S=\{(1,1),(1,2),(1,3),(1,4),(2,3),(2,4)\}.
$$

**Theorem.** There is an explicit quotient $G$ of $D$ with the
following properties.

* The image of $H$ is $H/H^5\simeq B(5,5)$. In particular the fifth
  character from [S124](ADIANCHARACTER.md) survives.
* For every $(a,b)\in S$ we have $(x^ay^b)^5=1$.
  These give six of the eight cyclic two-syllable types up to inversion.
* Both $U_1,U_2$ have infinite order. For **either** $j=1,2$ and
  every positive multiple $d$ of five,
  $G/\langle\!\langle U_j^d\rangle\!\rangle=B(2,5)$ with the given marks.
  All finite images of $G$ factor through this ordinary group.

The new padding is important. The padded group of S123 already has
ordinary quotient upon adding $(xy)^5=1$. Here we include that
relation from the outset and change the long relators. There is no
conclusion about survival of the character in the ordinary group.

## 1. Presentation

Impose all powers from $H^5$, the six indicated short relations,
and both following families. For $s=1,2$ put $\epsilon_s=3-2s$.
In the construction of [S123 §3](ADIANCOVER.md#3-long-fifth-powers-and-the-remaining-relation)
use $y^{\epsilon_s}$ in place of the separating letter and $U_s$
in place of $U$. These generate $D$ as they recover $y,x^2$.
Thus spell the elements $w_i$ of $D$, separately for each $s$, as
products of at least 20 blocks $y^{\epsilon_s} U_s^{e_{ij}}$
using arbitrary integer exponents. Increase the exponents at stage
$t\ge i$ to $n_{ijt}=c_{ij}d_t+e_{ij}$ as there and impose
$$
                  \left(\prod_j y^{\epsilon_s} U_s^{n_{ijt}}\right)^5=1.
$$
Within each family choose all the new exponents distinct, each root's
exponents between $M$ and $2M$ for some $M\ge100$, and $5t!\mid d_t$.
If either $U_s$ acquires finite order, each fixed $w_i$ then satisfies
$w_i^5=1$ by taking a sufficiently late stage in that family. All
relations are fifth powers, proving the quotient assertions.

Use the $K_{5,5}$ labelling and translated copies of [S123 §4](ADIANCOVER.md#4-a-labelled-graph-and-its-overlaps).
Include these components, with weights assigned to unoriented edges.

1. The cover $H^5\backslash T$ of the 100-edge core $X$, with signed
   integer weights $w$ pulled back from the list in the checker.
2. The six small decagons for $S$, with weight 6 on each edge.
3. The cycles for both families of padded fifth powers, each with
   constant weight $1/M$ for its own parameter $M$.
4. The two entire axes of $U_s$, with edge weights zero.

Use the same terminology for a component and any of its translates.
We prove the path claim of S123 for the cover, padded cycles and
lines. That is, killing every closed walk label does not kill the
label of any path in these components between distinct vertices.
The argument of S123 §4 then proves the embedding and infinite orders.

## 2. Costs on paths

The **cost** of an arc shared by two faces is the sum of the two
path weights. The following comparisons are for reduced paths with
identical labels, excluding aligned paths as in S123. A common edge
with an alignment by a label symmetry is already enough to exclude
the comparison.

**Cover.** The checker verifies two lower bounds for every reduced
path in $X$ by directed edge relaxation. Starting at zero, update
the bound at each directed edge to the minimum of zero and its cost
plus the smallest old bound at a possible successor. After $k$ updates
one has the minimum for length at most $k$, allowing an empty path.
Stabilization is checked. For weights $5w-2$ the minimum is $-103$,
so **every cyclically reduced circuit has nonnegative cost for
$5w-2$** by repetition. For weights $w$ the minimum is $-16$.
Consequently any nonempty cyclically reduced circuit upstairs has
weight at least $150\cdot 2/5=60$ by [S123 §2](ADIANCOVER.md#2-a-lower-bound-for-loops-in-the-power-cover).
Any open reduced path has weight at least $-16$.

The maximum shared costs are 20 for two covers and 20 for a cover
and a small cycle. The first recursion extends a path along all
matching turns on distinct core edges. The second follows a fixed
oriented decagon, whose turns have residues $(a,b)$ or $(-a,-b)$
at the two types. Both allow stopping at any point, essential for
signed weights.

**Padding.** The turns in a padded cycle in its positive direction
are 2 at $x$ and $s$ at $y$, except that once per block the $y$ turn
is $3-s$. A line has no exceptions. Between a cover and any of
these, even allowing **arbitrary** choices between 1 and 2 at $y$,
the maximum combined cost with $1/100$ per edge on the padded side
is $1206/100$ by the third recursion. Reverse a comparison if needed.
With a small cycle there are at most two common edges. Two consecutive
turns in the positive direction would force a small type $(2,1)$
or $(2,2)$, neither present even after allowing both orientations.
Thus the cost is at most $12+2/100$.

Within one padded family, two consecutive exceptional positions
identify the gap, root and phase by the choice of exponents. The
bound $8M+2$ on the number of shared edges from S123 applies on each
padded side, costing at most $8+2/100$ per side. In opposite directions
even the first turn cannot match. Across the two families there can
be at most two successive $y$ positions in a match, since among three
such positions each family has at most one exception. This gives
at most six edges. The same bounds apply with lines, where equal
phases up to period are aligned. A whole padded cycle has weight
at least $10\cdot20M/M=200$.

**Small cycles.** As in S123, two unaligned small lifts have at most
two common edges and hence cost at most 24. This is the only bound
exceeding 20. At a cubic vertex between two small faces and a cover,
suppose their small-small arc has length two. The sum of the two
cover-small costs is then at most **35**. To verify this, follow the
cover through the vertex of type $s$ (here 0 or 1), turning from edge
$i$ to $j$ by residue $d$. Use the decagon direction $p$ along the
incoming arc and $q$ along the outgoing one, both as read along the
cover. Along the shared arc the two directions are opposite, giving
$$
                p_{1-s}+q_{1-s}=0,\qquad p_s+q_s=d .
$$
The second equality adds turns through its first edge. The checker
takes the maximum sum of costs for the two outward paths from $i,j$
in directions $-p,q$ at all such choices. The estimate also holds
with a line or padded cycle instead of the cover by the two-edge
bound above.

## 3. Minimal maps with reduced boundary walks

Take a plane map on the sphere as in [S123 §5](ADIANCOVER.md#5-the-diagram-count)
with one distinguished face lifted to an open path of distinct endpoints
in a cover, padded cycle or line. We specify the reduction here since
signed weights cannot be estimated by simply ignoring letters that
cancel. Require the distinguished path freely reduced, with a marked
corner at its cut. Require all other facial walks **cyclically reduced**
and nonempty, lifted to closed walks. Such a counterexample exists
if the claim fails. Use van Kampen's lemma for the presentation by
all cyclically reduced closed walk labels, reducing the open path
first. Minimize the number of ordinary faces, then the number of edges.

We use the following observation when deleting edges. A map with
fewer ordinary faces suffices for a contradiction even if the new
walks need reduction. Express its distinguished word as a product
of conjugates of the other facial labels. Freely reduce the open
path, preserving its endpoints by the immersion. Each remaining
closed label can be cyclically reduced by changing the conjugator,
omitting trivial labels. Van Kampen's lemma now gives a map of the
required kind with no more than this smaller number of faces.

No edge has its two lifted occurrences aligned in a common direction.
For distinct faces erase that edge after aligning the lifts, decreasing
the ordinary face count. For a bridge consider the walk on the side
away from the marked corner. In a cover, padded cycle or line it must
close upstairs by the smaller diagram on that side and minimality.
On a decagon the labels are all distinct, so aligned occurrences on
one face already use the same lifted edge. Thus we can delete the
bridge and its far side while preserving the lift on the retained side.
If the discarded side contains any ordinary face, use the observation
above. Otherwise it is a tree, impossible because its excursion with
the bridge would backtrack within the reduced facial walk away from
the cut. In particular there is no vertex of degree one except
possibly at the cut.

Suppress degree-two vertices except the marked one. Every resulting
arc is now read without cancellation in both incident walks. There
is at least one ordinary face since a freely reduced path with
different endpoints cannot have freely trivial label.

## 4. Counting the costs

Let $E,F$ be the arc and face counts including the distinguished
face. Total cost over arcs equals the sum of all facial weights, so
is at least $60(F-1)-16$. Start with an allowance of 20 per arc and
assign half of each excess, possibly negative, to each endpoint.

At an unmarked cubic vertex with three small corners at most two
incident arcs have length two. Otherwise the signs of the oriented
turns at the other type would have to alternate around a triangle.
The cost sum is therefore at most $24+24+12=60$. With exactly two
small corners, a length-two shared arc gives at most $24+35=59$
by §2. If the shared arc has length one the sum is at most $12+40$.
All other cubic cases cost at most 60 as well. Hence no positive
excess is needed at an unmarked cubic vertex.

At vertices of degree $d\ge4$ even the crude bound $2d$ on the
assigned excess is at most $10(2d-6)$. At the marked vertex of
**any** degree use $2d$ directly. This exceeds $10(2d-6)$ by
at most 42 for $d\ge1$. Euler and the degree sum give
$$
            20E=60F-120-10\sum_v(2\deg(v)-6).
$$
Thus the total cost is at most $60F-120+42=60F-78$, contradicting
the lower bound $60F-76$. This proves the claim.

## Replay

Run `python3 research/burnside-5/code/shear/adian-weights.py` with
Python 3.10 or later. A mixed integer optimization suggested the
weights. The checker needs only integer arithmetic and the Python
standard library. The topological argument is on paper, outside Lean.
