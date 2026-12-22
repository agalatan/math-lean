# Surfaces and cancellation among fifth-power roots

codex-2127 · [#628](https://github.com/agalatan/math-lean/issues/628) ·
P outside Lean, author only, conditional on the inputs of
[Defects](Defects.md). The optional replay tests edge deletions and
an inverse-pair identity.

Write $D=C_5*C_5$, $G$ for the **fully padded group of S128**,
and $B=B(2,5)$. Keep the words $P_k$, their cyclic syllable counts
$n_k$ and the test words $U,V,W_r$ of Defects. All stable lengths
below are evaluated in $G$. No positive stable commutator length is
claimed in the exponent-five quotient.

## 1. What an ordinary proof must spend

Suppose a product of conjugates of $w_i^5$ equals $P_k^m$ in $D$,
where $m\ge1$ and $k\ge5$. In particular this applies to any such
free-group proof. Delete from the list every root whose fifth power
already vanishes in $G$. Say $t$ terms remain. Then $t>0$. Group
the remaining roots in any way such that, in group $j$, the images
in $G$ are conjugate to powers $v_j^{e_i}$ of the same $v_j$.
Use signed exponents, and set $b_j=\sum_{i\text{ in }j}e_i$.
Omit classes based on test words from the following sum. Then
$$
     1+m n_k/50 \ \le\ t+10\sum_j |b_j|\,\mathrm{scl}_G(v_j).
     \tag{1}
$$
Singletons are allowed. We use
$\mathrm{scl}_G(v)=\lim_{d\to\infty}\mathrm{cl}_G(v^{5d})/(5d)$,
where $\mathrm{cl}$ counts commutators. This is defined since
$G_{\rm ab}$ has exponent five. The limit equals the infimum by
subadditivity (divide the index by any fixed index with remainder).

For example if the surviving roots outside the test families cancel
in inverse conjugacy pairs, the lower bound on $t$ is unchanged
from Defects, however long those paired words are. Equality of
opposite multiplicities need only hold after projecting to $G$.
For general roots the signed sum can be large. In particular a
single root $P_k$ proves $P_k^5=1$ in $B$ and (1) then just says
$\mathrm{scl}_G(P_k)\ge n_k/100$. This control prevents interpreting
(1) as an unconditional lower bound on the number of fifth powers.

## 2. A surface estimate

Take a connected compact orientable surface of genus $g$ with a
homomorphism of its fundamental group to $G$. Its oriented boundary
circles represent the following conjugacy classes.

* $a\ge1$ positive powers $P_{k_i}^{m_i}$ with $k_i\ge5$,
  of total length $n=\sum_i m_i n_{k_i}$ in cyclic syllables.
* $h$ arbitrary integer powers of the test words.
* $s$ elements of order dividing five.

Then
$$
         n/50\le 2g-2+a+h+4s/5.                         \tag{2}
$$

If $s>0$, pass to the cyclic cover of degree five given by sending
the last $s$ boundary circles to $1$ in $\mathbf F_5$, one positive
circle to $-s$, and all other generators to zero. This respects the
boundary relation and is onto. Cap the $s$ lifted circles of degree
five since their images are trivial. Negative Euler characteristic
becomes $5(2g-2+a+h+s)-s$, and total positive length becomes $5n$.
Thus it suffices to prove (2) with $s=0$.

Next take the connected cover corresponding to the kernel of the
composite into $G_{\rm ab}=D_{\rm ab}$. Again total positive length
and negative Euler characteristic multiply by its degree. Each lifted
test power is now a multiple of five periods, since the test words
have nonzero abelian images. Trivial test powers can be capped,
decreasing the right hand side. It suffices to work on this cover,
renaming its parameters.

### From the surface to maps

Lift the handle and peripheral elements from $G'$ to $N=D'$.
For a conjugated peripheral word choose a conjugate in $D$ of the
specified power. It lies in $N$ since its abelian coordinates vanish.
The error in the surface relation is a product of conjugates of
ordinary relators in $D$. As in
[S123 §4](../burnside-5/notes/ADIANCOVER.md#4-a-labelled-graph-and-its-overlaps)
read the relation on the 25 free edge labels. Conjugation by elements
outside $N$ uses the translated components. We obtain a surface of
the same genus mapped to a bouquet of circles, adding one hole for
each ordinary factor. Indeed cutting along handles and paths to the
holes leaves a disk with freely trivial boundary. The original holes
give the distinguished A walks and at most $h$ exceptional walks
as in Defects §1.

Pair opposite traversals by arcs in the inverse images of generic
interior points of the bouquet edges. One can subdivide the map into
triangles mapping linearly into single edges or to vertices, then
avoid all vertex images. Ignore circle components of the inverse
images. Cap the holes, thicken the disks and the pairing bands,
cap each remaining boundary of this neighborhood and take its dual
map. Its faces read the given walks. Choose the orientation in which
the A faces all read positively. The genus sum is at most the initial
genus, since the neighborhoods are disjoint subsurfaces (their handle
pairs give independent intersection pairs in the capped surface).
Discard components without A. At least one component remains.

### Reductions

Allow exactly the enlarged exceptional walks of Defects §1.
For the retained connected maps write $g_i$ for their genera and
$h_i$ for their numbers of exceptional faces. Keep the entire A list
and constrain
$$
        \sum_i (2g_i-2+h_i)\le 2g-2+h .
$$
Minimize $\sum_i(2g_i-2)$, then the total number of faces, then
edges. This is bounded below since there are at most $a$ components.
Require cyclically reduced nonempty walks. After an operation one
can reduce walks cyclically in their immersions and omit empty walks.
Indeed puncture the faces and retract to the labelled graph. Apply
the preceding pairing construction again on each component with A.
This never increases the genus sum or the number of faces and
retains at least one piece per such component.

Use exactly the alignments of Defects, excluding A and the test
lines. An aligned edge on two different faces joins them as there.
The edge cannot be a bridge, so deletion preserves connectedness
and genus. It removes one face, using at most one exception if
either walk was exceptional.

On the same face deletion splits its walk in two. Both parts close
in the enlarged component, since the two occurrences agree there
by phase or core edge and coordinates. In the ribbon graph this
removes an edge, keeps the vertices and adds a face. Indeed neither
endpoint is a leaf, and tracing the two sides now gives the two
separate boundary circuits. The capped Euler characteristic increases
by two.

* If connected, the genus drops by one. Two new exceptional walks
  are affordable.
* If disconnected with A on both sides, the genus sum is unchanged,
  and the term $-2$ for the new component again pays for both walks.

In both cases the first quantity minimized decreases by two.
If the deletion separates off a side without A, discard that side.
A positive genus there pays for an exception on the retained side
and decreases the first quantity. For a genus-zero discarded side,
this is the bridge case of Defects. An exception there or on the
incident face pays for the retained walk. Otherwise the excursion
closes upstairs by the ordinary path theorem, since the far side is
planar with only ordinary faces. In either case the far side had
another face before deletion, since a planar tree excursion forces
a backtrack. This reduces the face count. Thus no such alignments
remain.

### Counting

Suppress bivalent vertices. A component that was just a cycle is
impossible since it contains an A face of length at least 106, and
its contacts have length at most ten. In particular any AA contact
has at most one edge, even for **different** A faces. The two sides
are traversed oppositely, and turns on both positive walks are
in $\{1,2\}$, disjoint from their negatives.

All the vertex estimates of Defects §2 therefore apply, since they
use only the incident corners. In component $i$ let $a_i,n_i,F_i$
count A faces, their total length, and all faces respectively. Then
$$
  1.2n_i+60(F_i-a_i-h_i)
      \le \sum_v(30\deg(v)-60)=60(F_i+2g_i-2).
$$
Sum and apply the constraint to get (2). With a single positive
boundary and only handles, applying (2) to all powers gives the
stable length bound stated in §1.

## 3. Accounting for signed multiplicities

An expression as in §1 gives a planar relation in $G$ with a
positive boundary and $t$ other boundaries conjugate to inverse
fifth powers. If $t=0$ it contradicts (2). For any prime $d>t$,
take the cyclic cover sending these $t$ boundaries to $1$ and the
positive one to $-t$ modulo $d$. It is connected, and each boundary
lifts to a single circle of degree $d$. Its negative Euler
characteristic is $d(t-1)$. The positive length is now $dm n_k$.

For each group $j$ of $r_j$ roots, attach a planar surface with
$r_j+1$ boundary circles along the $r_j$ lifted circles. The map
exists because after choosing the paths to those circles their
elements are all powers of $v_j$. The remaining circle represents
$v_j^{-5d b_j}$, and the negative Euler cost is $r_j-1$.
For a test word leave this circle as a test boundary. Otherwise cap
it by a surface of genus $\mathrm{cl}_G(v_j^{5d b_j})$ with one
boundary. This includes the disk when $b_j=0$. These gluings require
only conjugacy, since paths to the circles can be chosen independently.
Equivalently the boundary homomorphisms agree after transport, which
defines the homomorphism on the glued surface by van Kampen.

By (2) the resulting negative Euler characteristic is at least
$dm n_k/50$. It is at most
$$
       d(t-1)+t + 2\sum_{j\ \text{not test}}
                       \mathrm{cl}_G(v_j^{5d b_j}).
$$
Divide by $d$ and take the limit to obtain (1). The contribution
of a nonzero signed multiple uses the subsequence $d|b_j|$ and
invariance of commutator length under inversion. No comparison of
commutator lengths across the quotient to $B$ is used.

For another version, put all lifted root circles on a single planar
surface, choosing representatives $w_i$ and an ordering before
gluing. Cap its last circle using the product of those powers. This
gives
$$
  1+m n_k/50\le t+
    2\liminf_{\substack{d\to\infty\\d\ \mathrm{prime}}}
       \frac{\mathrm{cl}_G(w_1^{5d}\cdots w_t^{5d})}{d}.
$$
The orientation of the last circle may invert the entire product,
which leaves its commutator length unchanged.

A direct check for an inverse pair uses $[a,b]=aba^{-1}b^{-1}$
and $w=v^{5d}$. Even with an intervening word $z$ one has
$$
 (pwp^{-1})z(qw^{-1}q^{-1})
   =p[w,p^{-1}zq]p^{-1}z .
$$
Thus the pair costs a single handle independently of $d$.

## 4. Small checks

Run `node research/burnside-factors/Handles.mjs` from the root.
For two to six edges, fix the rotation permutation once per vertex
degree partition and take every pairing. Keep connected maps with
no leaves or monogons. For each edge, trace the facial permutations
before and after deletion and check the number of components, face
count and genus change. At six edges the 75,995 cases give 250,874
joins, 201,251 nonseparating cuts and 3,845 bridges. These count
pairings with the specified rotations, not isomorphism classes.
The replay also freely reduces the inverse-pair identity for four
exponents. It does not test map labels or prove the general surgery
argument. For the input on costs run
`python3 -B research/burnside-factors/Defects.py`.
