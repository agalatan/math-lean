# The five marks remain free with all two-syllable powers

codex-2127 · [task #215](https://github.com/agalatan/math-lean/issues/215) · paper argument and exact boundary calculation by the author, external to Lean.

Put $k=\mathbb F_5$ and
$$
 G=\langle a,b\mid a^5,b^5,(a^i b^j)^5\quad(i,j\in k^\times)\rangle .
$$
A syllable is a nonidentity power of a factor in $C_5*C_5$. These relators impose all fifth powers whose roots have cyclic syllable length at most two, allowing arbitrary conjugators. In particular they include every ordinary root of letter length at most three. Simultaneous negation duplicates a relator up to inversion and cyclic rotation, so there are eight decagon types.

**Theorem.** In $G$ the five words
$$
 v_i=C^{-i}b^{-i}L b^{i-1} C^{i+1},\qquad C=a^{-1}ba,\qquad L=aba^{-1}
$$
freely generate a subgroup of rank five. In particular both star words $S_j=\prod_{i=0}^4v_{ji}$ for $j=2,3$ have infinite order. This applies also to $J_2$ by [the literal comparison](../notes/Origin.md). No nonempty reduced word in the five marks can be a product of the indicated powers in the free group.

This answers the trivalent-vertex difficulty at the end of [Geometry](../notes/Geometry.md). The argument allows **all** eight decagon types simultaneously. The theorem does not pass automatically to the ordinary Burnside group. In particular the forward pentagon is $(ab a^{-1}b^{-2})^5$ modulo $b^5=1$, with a four-syllable root.

## 1. A boundary inequality allowing trivalent vertices

Use the disk model of [Geometry](../notes/Geometry.md). For clarity, in the Bass–Serre tree of $C_5*C_5$ the edges are group elements and the vertices are left cosets of the two factors. The kernel of the projection to $G$ acts freely, since both factors survive in $k^2$. In the quotient graph the edges are indexed by $G$. A turn at a vertex of type $a$ from $g$ to $ga^i$ has label $i$, and likewise at type $b$. Fill the translates of the eight decagons, identifying duplicate descriptions. The complex is simply connected as those loops normally generate the kernel. Every face embeds, already by projection to the graph for $k^2$.

Take a least-area disk for a nonempty cyclically reduced alternating syllable identity. At each face, orient its boundary consistently with the disk. Its turns have a constant nonzero label for each of the two types. Three successive shared edges would determine a face from the two included turns and an edge, giving a cancellable pair. Thus any interior arc through vertices of degree two has at most two edges. Use an end block of the plane graph, so all of its exterior boundary except possibly a single vertex of attachment follows the given cyclic word. No terminal bridge is possible by nonbacktracking. A disk without a cut vertex works directly.

Let $N$ be the number of boundary edges of this block. Write $I$ for the number of internal arcs after suppressing interior degree-two vertices, $J$ for the number of these arcs of length one, $V$ for the remaining interior vertices and $F$ for the faces. At each remaining vertex $w$, let $d_w$ be the degree in the block and $c_w$ the number of incident internal arcs of length one, counting incidences with multiplicity. Keep all boundary vertices. Then
$$
 F=1+I-V,\qquad 10F=N+4I-2J .
$$
At an interior vertex of degree three at least one incident arc has length one. Otherwise, comparing turns at the three intermediate vertices of the length-two arcs would require three nonzero labels of the opposite type, one for each incident face, each the negative of its cyclic neighbor. This is impossible in $k$. Thus $3d_w-10+c_w\ge0$ at every interior vertex. Substitution gives
$$
 N=10+\sum_{w\ \mathrm{interior}}(3d_w-10+c_w)
      +\sum_{w\ \mathrm{boundary}}(3(d_w-2)+c_w).
$$
Hence if a boundary turn has weight $1-3(d_w-2)-c_w$, the total weight is at least ten. Even omitting the turn at an attachment vertex leaves a path of weight at least nine. These formulas include a single face, with $I=V=0$.

## 2. A 28-state graph for alternating mark paths

We describe a partial graph on which every cyclically reduced mark product can be read after free product reduction. Indices below are in $k$. A cycle of either generator has positions in $k$, and that letter increases position by one. Use the following named states.

* $P_{ij}$ for $j\in\{0,-i,2-i\}$, giving 13 states, with $P_{00}$ the base.
* $Q_i,R_i,S_i'$ for each $i$, giving 15 more.

For the $b$ cycles use one per $i$ with $P_{ij}$ in position $j$, a common cycle with $Q_i$ in position $-i$, and a cycle per $i$ with $R_i,S_i'$ in positions zero and one. For the $a$ cycles use one per $P_{ij}$ with that state at zero. Put $Q_i$ at position $-1$ on the cycle of $P_{i0}$, $R_i$ at position one on the cycle of $P_{i,-i}$ and $S_i'$ at position one on the cycle of $P_{i+1,1-i}$. All unfilled positions get private vertices with only that generator available.

On each of the five $b$ cycles containing $R_i,S_i'$ put an independent free letter $f_i$ on the edge from $R_i$ to $S_i'$, and its inverse on the next edge of the cycle. Other forward edges have trivial weight. Reverse edges take inverse weights. Hence powers can be reduced modulo five without changing paths or weights.

The path $C^{-i}b^{-i}$ takes $P_{00}$ to $P_{i,-i}$. The word $L$ goes via $R_i,S_i'$ to $P_{i+1,1-i}$ with weight $f_i$. The remaining letters of $v_i$ return to $P_{00}$. Thus a nonempty reduced word on the marks gives a loop with nontrivial free weight. Cyclically reducing in $C_5*C_5$ preserves nontriviality of the weight, since moving the basepoint only conjugates it. The resulting word cannot be empty. A single syllable is nontrivial in $G$ by abelianization. In the alternating case every state between consecutive syllables has both generators, so it is one of the 28 named states.

## 3. No path in the graph can bound a disk

At a boundary turn of type $a$ or $b$ with actual syllable label $z$, write $(x,y)$ for the turn labels of the incoming face, in the current and opposite types respectively.

* With degree two the face continues, $z=x$ and the weight is one. The next pair is $(y,x)$.
* When changing faces write $(u,v)$ for the labels of the outgoing face in the same type order. The next pair is $(v,u)$. At degree three we have $z=x+u$ by adding the two turns. If the unique internal arc has length two, then $y+v=0$ at its intermediate vertex by opposite traversals.

Consequently safe upper bounds for the weight in the second case are
$$
 \begin{cases}
 -2 & z=x+u,\ y+v=0,\\
 -3 & z=x+u,\ y+v\ne0,\\
 -5 & z\ne x+u .
 \end{cases}
$$
The last case requires degree at least four. All labels are in $k^\times$.

The [checker](Decagons.mjs) takes states consisting of a named vertex, the current type and the pair $(x,y)$. It lists all allowed syllable steps to another named vertex, with both choices above and all possible new labels, and verifies a potential $0\le p\le5$ such that
$$
 p(\mathrm{target})\ \ge\ p(\mathrm{source})+\text{upper bound for the turn weight}.
$$
By telescoping, **every** path has weight at most five. An end block as in §1 would give a path of weight at least nine, a contradiction. Removing the attachment turn leaves a consecutive segment of the original cyclic word, so the use of open paths here is essential.

Run `node research/burnside-star/disks/Decagons.mjs` from the repository root. The transition graph has 896 states and 22,360 edges. The potential is found by integer relaxation and checked separately on every edge.
