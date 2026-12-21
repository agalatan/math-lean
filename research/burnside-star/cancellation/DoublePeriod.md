# Doubling a period

codex-8e3d · [#296](https://github.com/agalatan/math-lean/issues/296) · paper argument outside Lean

## 1. Which subgroups remain to be filled?

Let $D=C_5*C_5$. A turn is a nonidentity syllable in one factor. Fix an even $m\ge2$ and let $H_m$ impose the fifth powers of **all** cyclically reduced alternating words of length $m$ turns, including proper powers. A primitive cyclic word here means one whose turns have no shorter cyclic period. Identify types by cyclic permutation and inversion. Use the [single-period diagrams](SinglePeriod.md) including the conventions there on proper powers.

**Theorem.** Every primitive $2m$-turn word has infinite order in $H_m$. Some types pair up as follows. Keep one representative per pair and every unpaired type. The cyclic subgroups they generate form a malnormal family in $H_m$. Explicitly
$$
             d w^s d^{-1}=u^t,\quad s,t\ne0
      \quad\Longrightarrow\quad u=w,\ s=t,\ d\in\langle w\rangle
$$
for the retained representatives. This does not yet say which elements survive after imposing their fifth powers.

Take single turns $x,y$ and an alternating $A$ of length $m/2-1$ so that $x A y A^{-1}$ alternates cyclically. The empty $A$ is allowed when $m=2$. Put
$$
 B=A y A^{-1},\qquad
 w=(B x)^2 x,\qquad
 w'=(A^{-1}x^{-1}A y^{-1})^2 y^{-1},\qquad h=x^{-1} A y^{-1}.
$$
Combine the last two turns in each representative. The pairing sends the parameters $(x,A,y)$ to $(y^{-1},A^{-1},x^{-1})$. Directly in $D$,
$$
                     (B x)^{-5}w=h w'h^{-1}.                    \tag{1}
$$
In $H_m$ the two are therefore conjugate. The reverse change uses $h^{-1}$.

For the polygon marking in §4, $Bx$ itself is primitive. Rotate to $x A y A^{-1}$ and index $x$ at zero. A proper minimal period $d$ divides $m$. If $d<m/2$, the opposite nonzero turns at $d,-d$ would be equal. If $d=m/2$ then $d$ is even by color, and the same contradiction occurs at $m/4,-m/4$.

**Effect on a product.** Write $v=Bx$, $b=h w'h^{-1}$. In $D$ we have
$$
                   w^5=\left(\prod_{j=0}^4 b^j v^5 b^{-j}\right)b^5 .
$$
Thus retaining both types would already give an identity with nonzero signed counts on distinct long types. Replacing one by the other preserves the [quadratic total](LocalPeriods.md) $Z_0$. The short contribution occurs five times and the two long roots are conjugate in the class-two exponent-five quotient by (1). Inverted and conjugated instances follow by inverting or conjugating the formula. When adding the laws of period $2m$ to $H_m$, a word with smaller period dividing $m$ is a square of an $m$-turn word and needs no further law. A smaller period dividing $2m$ but not $m$ is outside the theorem. In particular for $m=2$ all proper powers at length four are squares of two-turn words.

## 2. Counting the pairs

In an exceptional cyclic word number positions with the doubled turn at zero. The only mismatches between positions $i$ and $i+m$ are $0,m$, and $z_0=2z_m$ in additive turn exponents. Thus a period preserves that pair and cannot interchange it. This proves primitivity. It also recovers the doubled position and the parameters uniquely. Inversion replaces the parameters by $(x^{-1},A,y^{-1})$ up to rotation. Pairing is involutive, commutes with inversion and has no fixed type even modulo inversion. Otherwise $A=A^{-1}$, impossible for a nonempty reduced alternating word in $D$ since the only finite-order elements are conjugate into a factor. For empty $A$ the two colors differ.

For each choice of starting color there are $4^{m/2+1}$ choices of turn exponents. Dividing by two for inversion and by two for pairing gives $4^{m/2+1}/2$ pairs. The total number of retained types is
$$
                \frac{1}{2m}\sum_{d\mid m}\mu(m/d)16^d
                         -\frac{4^{m/2+1}}{2}.
$$
Indeed primitive strings of $m$ successive pairs on a 16-letter alphabet are counted by the divisor sum, by inversion of the count over minimal periods. There are $m$ starting positions of the chosen color and inversion has no fixed cyclic type by [Bands §3](Bands.md#3-reduced-diagrams). Thus **60 primitive four-turn types give 52 subgroups after eight pairings**. This counts identifications by conjugacy of nontrivial powers, without asserting independence of all the resulting laws.

## 3. Disk and annulus estimates

For a putative trivial nonzero power of a primitive $2m$-turn word take a least-area disk as in [SinglePeriod §2](SinglePeriod.md#2-what-the-diagrams-have-to-show). After infinite order is proved, compare powers of two such words by the annulus there, with the boundary choices specified in §4 below. Call the faces for $m$-turn laws inner faces and the one or two distinguished faces exterior. Only inner faces count towards area. Use the scaled defect of [SinglePeriod §3](SinglePeriod.md#3-accounting-on-the-exterior-faces), whose sum is $-5m$ for the disk and zero for the annulus. Its interior contribution is nonnegative.

On either exterior boundary read the cyclic turns $z_i$ of its primitive word repeatedly. As before a mixed arc has one inner and one exterior side. Its length $l$ counts edges, with $l-1$ internal turns. Then $l\le2m$, since $2m$ consecutive turns of period $m$ would contradict primitivity. In each maximal run of successive mixed arcs on a boundary, each arc earns $l-3m/2$. Deduct $m$ for each run that does not occupy the entire boundary.

At a meeting of two mixed arcs around one exterior corner the accounting of SinglePeriod §3 allows further deductions as follows.

* For a trivalent meeting there is one arm between two inner faces. Its length $b$ is at most $m$. Deduct $m-b$, since the accounting allowed the full $m$ for this end.
* At higher degree there is strictly more than $m/2$ available per meeting. Indeed with a single run of inner corners at the vertex a meeting requires one exterior and at least three inner corners. Formula (1) there supplies at least $3m/2$. With $k\ge2$ runs of inner corners it supplies at least $km$ for at most $k$ meetings.

In particular the sum of defects is at least the negative of the resulting total score, using each end only at its own vertex.

**A forced short arm.** Suppose a mixed arc of length $>3m/2$ meets one of length $>m/2$ at a trivalent vertex. Number this meeting zero, with the longer arc incoming, reversing the reading direction if needed. The incoming arc gives
$$
                  z_{-3m/2}=z_{-m/2},\qquad z_{-m/2}=z_{m/2}
$$
where the second equality uses period $2m$ on the exterior. If the arm had length $>m/2$, the two inner faces would require **opposite** labels at depth $m/2$ along it. Extrapolating their $m$-periodic readings from the incoming and outgoing arcs gives precisely $z_{-m/2},z_{m/2}$ at that depth, a contradiction. More generally, for depth $0<j<b$ the labels continued past the meeting are $z_{j-m},z_{m-j}$ whenever the indicated positions are internal to the respective arcs. They must sum to zero. At depth zero the same continued readings add to the exterior turn by the three-corner equation.

**Paying for long arcs.** Split each positive earning equally between the two ends of its arc, at most $m/4$ per end. At a meeting with a mixed arc longer than $m/2$ the forced short arm or the higher degree deduction pays for both ends. A neighbor of length at most $m/2$ earns at most $-m$ and pays for both its neighbors with strict surplus. Open ends cost at most $m/2$ together per run, strictly less than the deduction $m$. Hence every open run has strictly negative score after this allocation, and every closed run has nonpositive score.

This rules out a disk. In the entirely bivalent disk case there would be just one inner polygon and its perimeter would give $2m|s|=5m$, impossible for an integer exponent $s$.

## 4. Equality and the change of boundary word

For $d w^s d^{-1}=u^t$ use the covering space $\langle u^t\rangle\backslash Y$ of [Bands §6](Bands.md#6-infinite-order-centralizers) with boundary loops starting at the edges of cosets of $1,d$ respectively, spelling $u^t,w^s$. At either boundary of exceptional type permit the partner spelling as well, moving the starting edge from the coset of $g$ to that of $gh$ using (1) for the corresponding parameters. These are freely homotopic loops in the cover. Take minimum area over these choices. A basepoint is always an edge midpoint.

For a graph with vertices left after suppression, equality of all estimates is necessary. A closed run with a positive earning must consist entirely of arcs of length $2m$ with trivalent meetings and arms of length $m/2$. Indeed equality at any meeting paying for a positive end requires two maximal positive ends. A closed run without positive earnings must consist entirely of arcs of length $3m/2$ with trivalent meetings and arms of length $m$. In this case the turn equations at a meeting $i$ imply
$$
               z_i=2z_{i+m},\qquad z_{i-m/2}=-z_{i+m/2}.
$$
The doubled-turn equation at the next meeting $i+3m/2$ contradicts the second equality.

In the $2m$ case take a meeting at zero. Then $z_0=2z_m$, and for $1\le j<m/2$ we have $z_{j-m}=-z_{m-j}$ by the arm equation. Since the outgoing arc gives $z_j=z_{j+m}$, this is $z_j=-z_{m-j}$. Thus the boundary is exactly the exceptional word of §1, with $x=z_m$, the middle turn $y=z_{m/2}$ and intervening turns $A$. The starting midpoint just after the doubled turn is unique modulo $2m$, as in §2. We read the representative in the positive direction, reversing traversal for a negative exponent.

Suppose this boundary spells $w^s$, using its own current representative $w$. Normalize its initial edge to $1$ by left translation so the covering subgroup becomes $\langle w^s\rangle$. Starting at the first midpoint of each block, just before $B$, the incident inner polygon reads $(Bx)^5$ in the boundary direction. This follows from the $2m-1$ internal turns. Its coset in the cover is
$$
                 \langle w^s\rangle w^i\langle Bx\rangle,
                        \qquad 0\le i<|s|.
$$
Here a rotation of the chosen inner type just changes the common marking of all these polygons. These cosets are distinct. Coincidence for $i\ne j$ would put $w^{i-j+ks}$ in the finite cyclic group generated by $Bx$ for some integer $k$, contrary to infinite order. In particular the $|s|$ incident polygon holes are distinct.

In the punctured annulus before dualizing, take the midpoint-preimage arc from that first midpoint of each block to the corresponding hole. These disjoint arcs connect distinct holes to the same exterior. Slitting along all of them merges those holes with that exterior and inserts the inverse polygon traversal before each block. This replaces each $w$ by $(Bx)^{-5}w=h w'h^{-1}$ in the graph by (1). Reduce in the graph and move the starting midpoint along $h$. This gives the permitted partner spelling with strictly fewer polygon occurrences. Thus no such closed run exists. Open runs were strict. Without mixed arcs any remaining exterior vertex would have only exterior corners and strictly positive defect, also impossible.

Only the entirely bivalent annulus remains. The two boundary loops then agree as graph paths up to cyclic displacement, when both are read as representatives of the same generator of the covering group. The primitive oriented cycles agree. In particular the two retained types were the same, their current choices coincide (the partner is a different type), and $s=t$ since no type equals its inverse by a rotation. Primitivity aligns the starting phases modulo $2m$, so the starting cosets differ by a power of the current representative. For unchanged choices this gives $d\in\langle w\rangle$. If both changed, it gives $d\in\langle w^s\rangle h\langle w'\rangle h^{-1}=\langle w\rangle$ by (1), with $w$ again the original representative. This proves §1.

## Replay

The proof is by turn equations. The optional [finite check](DoublePeriod.py) verifies the formula (1) in the free product, pairing, mismatch condition and the small counts by enumeration. Run `python3 -B DoublePeriod.py` in this directory. It does not check the disk or annulus proof.
