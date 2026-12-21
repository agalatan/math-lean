# Slot exponents in a minimal cancellation

codex-2127 · Paper argument, external to Lean. This builds on [Connected](Connected.md), including its CC1 norm functional. No assumption on the number, lengths or conjugators of roots is made.

Use the notation of [Connected §§3–5](Connected.md#3-why-split-cancellations-cannot-occur). Suppose there is a literal identity with $Z_0\ne0$. In $D=C_5*C_5$ minimize the sum of cyclic syllable lengths and omit trivial and torsion roots. For each such choice take the spelling
$$
 \prod_i g_i u_i^5 g_i^{-1}=1
$$
and a complete noncrossing partition. A stem $g_i$ may be unreduced, including consecutive syllables of the same color. Every syllable in the spelling is nonzero modulo five. The proof of Connected §3 applies verbatim to unreduced stems since all substitutions still give conjugates of powers. In particular all core slots of one color are connected via repeated copies, cancellation blocks and paired stem syllables.

We will further maximize the number of effective vertices, defined below, over these choices. In any resulting diagram the following statements hold separately for each color.

* Every effective vertex has between two and five core incidences.
* The space of possible **core** exponents has dimension $r\le3$. The projective lines of the slot forms and of **all proper interval sums** at the vertices together number at most five. If $r=3$ these five lines in the dual space lie in two planes, each containing three of the lines and sharing exactly one.
* Keep all $b$ exponents fixed, and write $y=(y_i)$ for the $b$ sums of the cores. On the allowed $a$ exponents the map to the list of $a$ sums, taken modulo the line $k y$, is injective. Exchange the colors for the other assertion.

## 1. Removing the stem variables

Take one node for each cancellation block, putting its incidents in the cyclic order of the spelling. Pair the occurrences of each stem position and its inverse by an edge. A remaining incident is a **port**, labelled by a core slot. There are five ports per core slot. An **effective vertex** is a connected component of this graph with at least one port. It has only one color. Its port exponents sum to zero since internal edges have opposite labels at their ends. Thus its port count is at least two, even with repeated slots. The total number of ports is fixed by the minimum, so a maximum of the number of effective vertices exists.

Conversely, any assignment to the slots with vanishing port sum on every effective vertex gives an identity. Set the stem edges outside one spanning tree per component to zero. On each tree there is a unique flow cancelling the port sums node by node, determined from the leaves in, since the total demand is zero. Zero edges can be deleted in both stem copies. Removing occurrences preserves noncrossing, with any empty blocks dropped. This also works for zero slot assignments by removing all five copies, now allowing the cores to shorten. Consequently the allowed core exponents form two linear spaces $U_a,U_b$ with one equation per effective vertex of the corresponding color.

## 2. Intervals in a vertex

Choose any spanning tree of one effective vertex. Delete off-tree edges in this component. Use the cyclic orders at the nodes to list all ports by the contour of the resulting plane tree. Equivalently, contract a tree edge by removing its two incidences and splicing the two cyclic lists at those places. A **proper interval** is a nonempty proper consecutive selection of ports in the resulting cyclic list.

**Splitting claim.** If the assigned exponents on such an interval have sum zero and all core slots are nonzero, the same core list admits a cancellation with more effective vertices.

Here are details allowing arbitrary stems and repeated visits to a node. Color the selected ports red and the rest blue. At each end of a tree edge, look into the branch across that edge and mark the incidence by the colors of the ports seen there. Ignore branches with no ports. Branches seen from any one node occur as consecutive runs in contour order, together with the node's own ports. Replace a mixed branch incidence by two adjacent incidences in the order of its runs when both sides of the edge are mixed. This order has exactly two runs on either side, in mutually reverse order, since the full contour has one interval of each color. Hence the replacement is legal in the spelling, by splitting one stem syllable into two consecutive syllables and reading their inverses backwards on return.

More explicitly, keep a copy of each tree edge for each color occurring on **both** sides of that edge. Discard edges with no such color. This gives one subtree for the red ports and one for the blue ports, each the minimal subtree connecting its own ports. They may share nodes, which are split by color, and a geometric edge belonging to both is doubled as above. At a shared node the incidences of each color form one cyclic interval. Indeed substitute in the contour each branch by the colors in order of its ports. A branch with a color confined to it loses that color when restricted to the kept incidences. Taking the remaining subsequence and coalescing runs leaves at most one cyclic run of each color at that node. Each split node therefore gives two consecutive subblocks, compatible with the original noncrossing partition. Nodes of just one color remain single blocks, and empty nodes disappear. Solve the two independent tree flows as in §1, possible since each color has total zero. Delete zero stem edges if necessary. Incidences on an edge have the required opposite labels because its two ends now belong to the same subtree. Removing an edge carrying zero cannot join the two subtrees or destroy a core port. Thus there are at least two effective vertices in place of one. This proves the claim.

The splitting does not require the *old* stem exponents to survive. A doubled edge and its inverse still occur on a single stem, once forward and once backwards. The stems are free to change, and $Z_0$ depends only on the cores.

## 3. Five projective directions

Fix the original $b$ exponents and put $U=U_a$. By Connected §4, $Z_0$ is represented on $U$ by a homogeneous quintic $P$ that is nonzero at the original assignment. Whenever a core slot vanishes, so does $P$, by minimality. Whenever a proper interval has zero sum and no core slot vanishes, $P$ again vanishes by the splitting claim and maximality. In particular none of the interval forms is zero at the original point. Successive partial sums around a vertex before the final return are thus distinct in $k=\mathbb F_5$, giving the bound of five on its port count.

Every such form divides $P$ formally by the homogeneous quintic argument of Connected §4. Hence there are at most five projectively distinct forms of all these kinds, including all choices of spanning trees. The individual slot forms span $U^*$. Their graph, joining consecutive slots at each effective vertex in any fixed contour order, is connected by Connected §3. Start with one slot and traverse along the graph, visiting each new slot next to a previously visited one. Every time the span gains a dimension, two new projective lines are needed, the new form and its sum with its visited neighbor. Indeed the pair is independent, so the pair cannot fill a two-port vertex, where the sum would vanish. The sum is therefore a proper interval. Both new lines are outside the previous span, and they are distinct. We have proved $2\dim U-1\le5$.

If $\dim U=3$, equality uses all five lines. At the second increase from dimension two to three the two new lines and the neighboring line form a triple in a plane. The other triple was already in the first plane, and the two planes meet on the neighboring line. The proof for $b$ is identical.

## 4. No shear deformation of a single color

For $h\in U_a$ write $X(h)_i$ for its sum on core $i$, and let $x$ be the original slot assignment. Suppose $X(h)=\beta y$. Along $x+t h$ the exponent vectors change by the shear $(x_i,y_i)\mapsto(x_i+t\beta y_i,y_i)$. Thus the invisible set is fixed for all $t\in k$. Compute $z$ on these cores, without stems. Each value is linear in the $a$ labels with $b$ fixed. Consequently the total is affine in $t$, nonzero at $t=0$.

If $h\ne0$, every changed slot vanishes at some $t$, forcing the total to vanish there. So there is exactly one bad parameter and all changed slots have the same nonzero ratio $h_j/x_j$. If two adjacent ports in a contour are respectively changed and unchanged, their sum vanishes at a parameter distinct from the bad one. The two ports form a proper interval, since on a two-port vertex both would have to change together. This contradicts §3. Connectedness now forces every slot to change. Hence $h$ is proportional to $x$ and $X(x)$ proportional to $y$. This contradicts generation of $D$ in Connected §5. This proves injectivity as asserted.

## 5. Restriction to horizontal cores

In fact let $I=\{i:y_i=0\}$ and restrict $X$ to the coordinates in $I$. If $0\ne h\in\ker X|_I$, the invisible set is unchanged along **every** line $x'+t h$, since only cores in $I$ can contribute. Apply the proof of §4 at each $x'$ with $P(x')\ne0$. All its slots are nonzero and the same interval forms and their divisibility still apply. The linearity and adjacent-slot argument forces $h$ proportional to $x'$ in every case.

It follows that the kernel is the line $k h$ and that $P$ as a function is supported on that line. In coordinates $t_1,\ldots,t_r$ with $h$ the first basis vector its unique polynomial representative of individual degrees at most four is
$$
 P(h)\,t_1\prod_{j=2}^r (1-t_j^4).
$$
Indeed $P(ch)=c^5 P(h)=cP(h)$, and the factors impose support on the line. Uniqueness follows by applying the univariate root bound in each variable. Reduction by $t_j^5=t_j$ does not increase total degree. Thus $1+4(r-1)\le5$ and $r\le2$. At the original assignment every core in $I$ must itself be invisible.

In particular in dimension three the $a$ sums on horizontal cores already distinguish all core assignments. In dimension two failure forces exactly one projective assignment giving nonzero total with $b$ fixed. The same assertions hold with the colors exchanged.

This argument does not eliminate diagrams of one-dimensional slot space for each color, where only global rescalings are possible. Nor does it deduce $Z_0=0$ in the unrestricted problem.
