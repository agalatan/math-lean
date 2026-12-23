# Five independent readings per basis orbit

Paper continuation of [Four fifths](FourFifths.md), with the marked
HWW input. Keep $J=\ker(D\to R)$ distinct from $J_m=\langle Q_m,H\rangle$.
Write $V(L)=H_1(L;\mathbb F_2)/(1+s)$ and
$$
     d=\dim V(J)=(3\cdot5^{33}+5^{16})/2.
$$

Suppose $m\ge n\ge1438$ and **the rank is four at $m$**.
Then
$$
           \operatorname{rank}(V(L_n)\to V(L_m))\ge5d-4.
$$
This strengthens the unconditional lower bound $d$ for these radii
in [Four fifths §3](FourFifths.md). We will improve it further using
a ball in $J_m\backslash J$. The assumption at $m$ makes this a consequence of survival. The
weaker conclusion in §4 is unconditional.

## 1. A free basis adapted to the reflection

There is a free basis of $J$ made of letters $a_i$ sent to their
inverses and pairs $b_i,s(b_i)$ exchanged by $s$. One exchanged
pair is $H,s(H)$. All basis words have syllable length at most 1334.

Start with the uncontracted incidence graph $X$ over $R$ and its
quotient by $s$. In the quotient delete the orbit of the incidence
from $ga$ to the center $g\langle a\rangle$. By
[Affine §4](Affine.md) the path of $H=AC^{-1}$ traverses this orbit
exactly once because $C$ enters from $ga$, and $A$ uses the other color.

Distances in the original quotient from the base to any vertex are
at most $2\cdot658+1$ by [Diameter](Diameter.md). Deleting the edge
increases the bound by at most 16. Indeed any shortest path using it,
unless ending at the center itself, crosses the center between two
distinct point orbits. Lift that two-edge segment to a move
$u\to u a^k$ at this center. The other nine syllables around
$(a^k b)^5$ give a detour of eighteen edges. None of their $a$-moves
can use that center because its $b$-coordinate in abelianization is
zero and the other four $a$-moves have nonzero $b$-coordinate.
The center itself is reachable via $A$ and one edge. Thus choose a
shortest path tree of the punctured quotient with depth at most 1333.

Lift this tree from the base to a tree $T$ in $X$, choosing a lift
of each outgoing edge at the already chosen parent. This is possible
because the fibers are reflection orbits. The reflected tree $sT$
together with $T$ contains every vertex. They meet in a forest of
fixed vertices and fixed tree edges. The fundamental group of their
union has a free basis of one loop
$$
                   a_v=p_v\,s(p_v)^{-1}
$$
per nonbase component of the intersection, where $p_v$ is the path
in $T$ to a chosen vertex of that component. Indeed contract each
component to a point and then contract the first tree. The second
tree with these points identified has the stated basis, given by
paths to the identified points. The loop is independent of the
choice of $v$ within a component, and $s$ inverts it. Use $a_v=1$
on the base component.

For each missing fixed edge from $u$ to $v$ the loop
$b=p_u e p_v^{-1}$ is a new free generator, and
$s(b)=a_u^{-1}b a_v$. All fixed edges form disjoint stars, so these
missing edges join components of the intersection in a forest.
Root each tree of components, using the base component if present.
Process its edges outwards. For the edge to a child, replace the
child generator $a_v$ by $s(b)$ while keeping $b$. This is an
invertible free basis change because the parent word has no $a_v$.
It leaves one inverted generator per nonbase fixed star and adds an
exchanged pair per missing fixed edge.

For every remaining orbit of two non-tree edges add a pair of loops
made with the tree paths in $T$ or $sT$ to their endpoints, choosing
the loops to be reflections. Each uses one fresh edge exactly once,
so these complete a free basis. For the deleted orbit, $H$ uses one
of its two edges once and avoids the other, and $s(H)$ does the
opposite. We may therefore take that pair itself to be $H,s(H)$.
The loops built with tree paths have length at most $2\cdot1333+1$
in edges and start and end at a point, so they cost at most 1334
syllables. This proves the claimed basis statement.

## 2. Reading a five-sheeted orbit of a basis letter

The number of basis orbits is $d$ by taking binary abelianization
modulo $1+s$. Use the Schreier graph of $L_m\backslash J$ with
these free basis labels. Write $p_j=L_m H^j$ for the five distinct
base points. They are all fixed by $s$. We read edge traversals in
either direction modulo two, keeping parallel edges separate. An
$s$-invariant reading on cycles gives a linear form on $V(L_m)$.

Choose a representative $x$ of each basis orbit except $H,s(H)$.
If $x\notin J_m$ put $w=x$. If $x\in J_m$ put
$w=x H^{-k}$ where $k\in[-2,2]$ represents its voltage in $J_m/L_m$.
In the latter case $w\in L_m$. For an inverted letter the voltage
must be zero whenever defined, since $s$ preserves the voltage.
In all cases $\ell(w)\le1334+104=1438$, so
$$
       H^j w^5 H^{-j}\in L_n\qquad (0\le j<5).
$$
The choice may depend on the later stage.

* For an exchanged letter use the reading at $p_i$ of the two
  outgoing edges for $x,s(x)$. The value on the displayed word is
  $\mathbf 1_{i=j}$. Indeed if $x\in J_m$ the path of $w$ closes
  at $p_j$ each time and reads the single $x$ there. Otherwise
  $p_jx^a$ cannot be a base point for $1\le a\le4$, since
  $x^5\in Q_n$ and $x^a\in J_m$ would imply $x\in J_m$.
* For an inverted letter take the $x$-edge out of $p_i x^2$.
  Reflection reverses this same edge since $p_i x^5=p_i$.
  Its reading on the displayed word is again $\mathbf 1_{i=j}$,
  whether $x$ fixes each base point or has five disjoint five-cycles
  through them.

Readings for distinct orbits do not interfere. Hence these loops
supply $5(d-1)$ independent classes. Add the class of $H^5$,
which none of those readings sees. It is nonzero by counting the two
edges for $H,s(H)$ out of $p_0$. This proves the lower bound.

## 3. Other cycles in the quotient by the five sheets

Let $r\ge0$ satisfy $2668r+156\le n$. In the graph on
$J_m\backslash J$ with the same basis, let $c$ count the orbits
of right multiplication by $H$ meeting the radius-$r$ ball in that
basis, **excluding** the base orbit. We claim the stronger estimate
$$
             \operatorname{rank}(V(L_n)\to V(L_m))\ge5d-4+5c .
$$

Choose a shortest path $x$ from the base to each such orbit.
Then $\ell(x)\le1334r$. Set $q=x H x^{-1}$. Since $q^5\in Q_n$,
the orbit has length one or five. If it has length one, $q\in J_m$
and we set $w=qH^{-k}$ with $k$ the representative of its voltage as
before. If it has length five, put $w=q$. Thus
$\ell(w)\le2668r+156$ and the five old classes of $H^j w^5 H^{-j}$
are available in $L_n$.

For an orbit represented by $x$ and index $i$, count the $H$-edge
out of $p_i x$ together with the $s(H)$-edge out of $s(p_i x)$.
This reading is invariant under reflection. On the five displayed
classes for this orbit its values are $\mathbf 1_{i=j}$.

Indeed in the one-point case the path $w$ closes at the base sheet
$p_j$ on each repetition, reading one $H$ at $p_j x$. In the five-point
case the middle of $w^5=x H^5 x^{-1}$ reads that edge once on a
five-cycle with five distinct projected vertices. Neither case has
other contributions at the chosen orbit from the stem. A shortest
stem stays at smaller distances until its final step. The only possible
contact by an edge based on the orbit or its reflection would use a
last inverse letter $H^{-1}$ or $s(H)^{-1}$ whose positive edge starts
at the corresponding chosen vertex. But its other endpoint is then
in that same orbit or its reflection, contradicting minimal distance.
The same reasoning applies to a return along a translated stem.
The short corrections along $H$ at the base cannot meet a nonbase
orbit.

Thus these readings vanish on the earlier classes of §2 and on the
new classes of all distinct orbits whose minimum distances are no
greater than the chosen one. The diagonal blocks are identity
matrices, proving the bound by triangularity.

Under the rank-four assumption and for $r\ge1$ one has $c\ge1$. Otherwise all generators fix the
base of $J_m\backslash J$, yet $J_m=J$ contradicts [the shared suffix argument](Private.md),
since the nonzero voltage would kill $Q_{1317}$. More generally
$5c+1$ bounds the size of that ball from above.

## 4. An unconditional loss bound

When the rank has dropped at $m$, the identical extra-orbit construction
with just **one** sheet still gives a gain of $c$ over $d$. Indeed
$L_m=J_m$, so use $p_0$ alone, $k=0$ everywhere, one fifth for each
basis representative $x\ne H$ and $H^5$ for the distinguished orbit.
The same initial-edge and middle-edge readings separate them, and
the extra readings still give the triangular matrix with scalar
diagonal entries one. Consequently, whether or not the rank survives,
$$
 \dim\ker(V(L_n)\to V(L_m))
       \le \dim V(L_n)-d-c
       \qquad(m\ge n\ge1438,\;2668r+156\le n).
$$
This strengthens the fixed finite bound of [Four fifths §3](FourFifths.md)
whenever the later group has other vertices in this ball. It permits
$c=0$ if $J_m=J$. For $r\ge1$ this is the only way $c$ can vanish.
