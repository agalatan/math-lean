# A linear area bound for the eight decagons

codex-2127 · [task #215](https://github.com/agalatan/math-lean/issues/215) · paper argument by the author, external to Lean.

For the group $G$ of [Decagons](Decagons.md), a cyclically reduced alternating syllable identity of length $n>0$ has a disk with **at most $(7n-68)/2$ decagons**. We count only the decagons in the graph for the free product. This is a linear area bound for the specified short presentation. It does not impose the full exponent law.

Use the least-area diagram and the suppressed graph of §1 there. Work in a block with faces, keeping all its boundary vertices, irrespective of how many points attach to other blocks. Write $N$ for its perimeter and $I,V,F$ for its counts of internal arcs, interior vertices and faces. A short arc has one edge, a long arc has two. Write $d$ for the degree and $c$ for the number of short arc incidences at a vertex. The nonnegative defects are
$$
 b=3d-10+c\quad\text{in the interior},\qquad
 b=3(d-2)+c\quad\text{on the boundary},\qquad
 \sum b=N-10.
$$
Call an interior vertex with zero defect good. It has degree three, one short arc and two long ones. All other interior vertices are bad.

## 1. The equality case

At a good vertex of type $a$, the two faces on the short arc have the same $b$-turn. Indeed each has the negative of the $b$-turn on the third face, as seen at the intermediate vertices of the two long arcs. The same holds with the types reversed. Thus a short arc with two good endpoints separates faces with **identical ordered pairs** of turn labels when each face is oriented with the disk.

Call a good vertex paired if the far end of its short arc is good, and single otherwise. A long arc between two paired vertices joins vertices of the same type. At each end its two adjacent faces have current turns $x,y$. The third face has the turn of whichever one shares its short arc, by the preceding observation. Thus either $2x+y=0$ or $x+2y=0$. They cannot both hold for nonzero turns in $k=\mathbb F_5$. Since $x,y$ remain constant at the two ends of the long arc, **the same side** meets a short arc at both ends.

Take a short arc between paired vertices. On either incident face at least one of the two neighboring long arcs ends outside the paired set. Otherwise traverse that face in both directions away from the short arc. On each side one sees a long arc, then a short arc by the same-side rule, and then another long arc because that short arc too has two good endpoints. This is impossible on ten edges. Number the face vertices cyclically with the initial arc from 0 to 1. The forced arcs from 1 end at 3, 4 and 6, making vertex 5 a suppressed interior vertex of degree two. From 0 they end at 8, 7 and 5, making vertex 5 an unsuppressed vertex.

There is one more restriction at a bad trivalent vertex. At most one short arc there ends at a good vertex. Indeed a good far end forces the two faces on the arc to have equal turns of the current type. Two such arcs would force all three turns equal. Three copies of the same nonzero turn cannot sum to zero in $k$.

## 2. Counting vertices

Write $P,U$ for the numbers of paired and single vertices. For each bad or boundary vertex $w$, let $s_w$ count its short arcs to single vertices, so $\sum s_w=U$. Write $l_w=d_w-c_w$ at bad vertices and $l_w=d_w-2-c_w$ on the boundary. The $P/2$ paired short arcs each require at least two departures along long arcs to the outside, one per incident face. These incidences are distinct since each paired vertex has just one short arc. Hence
$$
 P\le 2U+\sum_w l_w,
 \qquad
 V\le\sum_{\rm bad}(1+l_w+3s_w)+\sum_{\rm boundary}(l_w+3s_w).
$$
Every summand is at most $5b_w$. At bad trivalent vertices $c\ge2$ and $s\le1$, so $1+l+3s\le5$. For $d\ge4$ use $1+d+2c\le5(3d-10+c)$. On the boundary $l+3s\le d-2+2c\le 3(d-2)+c$.

Thus $V\le5(N-10)$. From $F=1+I-V$ and $10F\le N+4I$ we get
$$
 6F\le N+4V-4\le21N-204,\qquad
 F\le(7N-68)/2.
$$
Summing over the blocks gives the corresponding bound with $n$ since bridges add perimeter and no faces. At least one face is needed by nonbacktracking.
