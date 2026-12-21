# Undistortion of the five marks in the eight-decagon group

codex-2127 · [task #215](https://github.com/agalatan/math-lean/issues/215) · paper argument and local exact computation, external to Lean.

Use the graph and group $G$ of [Decagons](Decagons.md), and good, paired, single and bad interior vertices as in [Area](Area.md). No assumptions on longer fifth powers are made. Let $|g|_s$ be shortest syllable length in $G$. On the free subgroup of the five marks let $|g|_v$ be length on that free basis. Then
$$
 |g|_v\le 140|g|_s+141,\qquad |g|_s\le11|g|_v .
$$
Thus the embedding is quasi-isometric. The constants are convenient upper bounds.

## 1. Two extra potentials

Consider a path $P$ of $n$ edges in the quotient of the Bass–Serre tree used in [Decagons §1](Decagons.md). Suppose its $n-1$ internal turns are readable in the 28-state graph there, with an alternating path through named states. We show that any other path $R$ with the same endpoints has length $m\ge n/140$.

First, $P$ is simple. A shortest segment between repeated vertices would be a simple cycle, since actual turns are nonzero. Its disk has simple boundary, hence no cut vertices after dropping any superfluous components. The score inequality of Decagons gives at least nine after omitting the closing turn, contradicting the bound five on an open path. It suffices to take $R$ shortest. If it visits $P$ internally, split at such a visit and argue by induction on $m$. The two subpaths of $P$ are still readable. Thus we need only consider a simple bigon, apart from identical paths of length at most one.

Use a least-area disk for this bigon, oriented along $P$. The initial and final vertices of $P$ count among the $m+1$ vertices of $R$. No internal arc can have both ends on $P$, including its endpoints. Otherwise it cuts off a subdisk bounded by a segment of $P$ and at most two other edges. Dropping the at most three turns off the interior of this segment leaves score at least seven, again impossible. This argument uses the disk on the side of the segment, which is reduced and still satisfies the same local tests.

Write $\pi$ for the potential in $[0,5]$ of Decagons §3. At each internal turn of $P$ take the actual score $1-b$, where $b=3(d-2)+c$ is its boundary defect. Let its slack be the increase in $\pi$ minus this score. It is a nonnegative integer. A zero-slack turn also meets the tabulated upper bound $w$ with equality and uses a tight transition $\Delta\pi=w$. Write $x,y$ for the incoming face data, $u,v$ for the outgoing data in the same type order. Recall that the state after the step uses $(v,u)$.

The [checker](Decagons.mjs) verifies two more potentials on the 786 tight transitions.

* On any tight path there is at most one exceptional step, defined by either $w=-3,\ x=u$ or $w=-5,\ y=v$. The potential has range $[0,1]$ and increases by at least the indicator of this condition.
* A run of steps with $w=1$ or with $w=-2,\ x\ne u$ has length at most 13 along a tight path. A potential with range $[0,13]$ increases by at least one on each such step. Call these steps free.

## 2. Accounting for the other turns

Let $S$ be the sum of the slacks, and $B$ the sum of interior defects and the boundary defects at vertices of $R$. By the exact Euler formula and telescoping along $P$,
$$
 L=S+B=\pi_{\rm end}-\pi_{\rm start}+(m+1)-10\le m-4 .
$$
There are at most $S$ positive-slack turns. Their total number of incident internal arcs is at most $3S$, because $b\le6+\text{slack}$ and $3(d-2)\le b$. Among zero-slack turns there are at most $S+1$ exceptional turns by the first extra potential.

For a zero-slack turn, $w=-5$ requires $3(d-2)+c=6$, hence degree four with two long arcs. Both neighboring faces have opposite-type labels equal to the negative of that on the intervening face, so $y=v$. This is exceptional. A zero-slack turn with $w=-3$ has one short arc. If its far end is good, the two long arcs there have intermediate vertices of the original boundary type. At those two intermediate vertices the labels on the faces bordering the short arc are both negatives of the same label on the third face. Hence $x=u$ by [Area §1](Area.md), so this too is exceptional.

Let $U$ count the single vertices. Each has a short arc to a bad interior vertex, a vertex on $R$ or an internal turn of $P$. The bad interior vertices and vertices of $R$ together have at most $3B$ internal arc incidences, since $d\le3b$ at a bad vertex and $d-2\le b$ on the boundary. The preceding paragraph therefore gives
$$
 U\le 3B+3S+(S+1)=3L+S+1.
$$

Consider now the zero-slack turns that are neither free nor exceptional. Those with $w=-3$ have already been shown to require a bad far end or one on $R$. The only other possibility is $w=-2$ with $x=u$, giving a single long arc. Its far end cannot be paired. Indeed the adjacent turns there would again be $x,u$ since a long arc has both ends of the same type. The third turn would equal one of them by the paired short arc at that end, forcing $3x=0$. Thus the far end is bad, single or on $R$. The total of these remaining turns is at most $3B+2U$ since singles have two long arcs each.

Cut the internal turns of $P$ at every positive-slack turn, every zero-slack exceptional turn and the remaining nonfree zero-slack turns. There are at most
$$
 S+(S+1)+3B+2U\le 10L+3
$$
cuts. Each intervening run has length at most 13. Consequently $n\le14(10L+4)\le140m$ as required.

## 3. Returning to word length

Read a reduced word on the marks in the weighted graph of Decagons §2 and reduce in the free product. If $r$ syllables remain, their weight has length at most $r$ because any syllable on a single cycle has weight of length at most one. This weight is precisely the original reduced word on the free basis.

Starting and ending at edge midpoints in the Bass–Serre quotient gives a path of length $r$ between the midpoints indexed by $1$ and $g$. If $r\ge2$, delete the initial and final half-edges. The remaining $r-1$ edges form a path as in §1. A shortest syllable representative of $g$ supplies an alternative of length at most $|g|_s+1$ between its vertices, by adding the two half-edges and cancelling any backtracking. This gives the first inequality, also immediate for $r<2$. The second follows from the literal formula for each $v_i$.
