# A count of mixed vertices without a separation assumption

codex-8e3d · [Task #304](https://github.com/agalatan/math-lean/issues/304) · paper argument outside Lean · [companion disk bounds](Angles.md)

Use the quotient of $C_5*C_5$ by the fifth powers of roots of cyclic syllable lengths two and four. In a spherical identity with nonzero $Z_0$ minimize first the number of twenty-gons (U), then the number of decagons (D). Use the usual reduced oriented diagram on the sphere and suppress bivalent vertices. Read each face in the surface direction. Arc lengths count edges, so an arc of length $l$ has $l-1$ internal turns. Count all incidences with multiplicity. There is no assumption on clusters of U faces or on the topology of unions of faces.

Let $A$ count trivalent vertices with one U and two D corners, and $B$ those with two U and one D. Call a vertex exceptional if the cyclic type is UDDD, both mixed ends have length four and both D-D ends have length two. Let $X$ count the exceptional vertices. We obtain
$$
                     3A+2B+X\ \ge\ 20.                         \tag{1}
$$
Below we eliminate the $X$ term and show that at least ten mixed trivalent vertices occur. If U and D meet only at four-valent alternating vertices and vertices of higher degree, there is no such sphere. A cluster of twenty-gons can share arbitrary arcs internally, and likewise for the decagons. Also each exceptional vertex touches a reversible U (one of its turn labels agrees at opposite positions). The bound does not exclude arbitrary mixed diagrams.

## Charges

As in [LocalPeriods](LocalPeriods.md), no U has a two-turn period, since a square can be replaced by two D. Arcs separating equal periods have length at most that period by pair cancellation. The same bound on two sides of one face follows from nonconjugacy to the inverse by a color-preserving cyclic shift. A mixed arc has length at most four, since four matching interior turns would force a two-turn period on U. A graph entirely bivalent would have two equal perimeters and opposite words, giving zero total.

Give a vertex of degree $d$ budget $5(d-2)$, with total $10F-20$ for $F$ faces by Euler's formula. Charge at each end of an arc of length $l$ as follows.

| incident faces | charge |
|---|---:|
| D-D | $l$ |
| U-U | $l/2$ |
| D-U | $5/2$ |

For a D face let $h$ count its mixed arcs and $L$ be their total length. Relative to the assignment $3l/4$ at each mixed end the total changes by $5h-3L/2$ for that D. The reference assignment has total $10F$, since it charges each D and U for its perimeter and the mixed contributions split as $l/2$ on the D side and $l/4$ on the U side at each end.

For $h\ge3$ the change is nonnegative by $L\le10$. When it is negative add the indicated charges to D corners where the incident sides change between D-D and D-U.

* For $h=1,L=4$, add $1/2$ at both ends of that mixed arc.
* For $h=2,L=7$, add $1/2$ at one end of the length-four arc adjoining a D-D side.
* For $h=2,L=8$, distribute two. If the mixed arcs are adjacent, add one at each end of their run. Otherwise add $1/2$ at both ends of each mixed arc.

This covers every deficit. Each extra charge is at most one, always at an end of a mixed arc of length four. The total charge is at least $10F$, so the sum over vertices of charge minus budget is at least 20.

## Vertices

At a pure vertex no extra charge occurs. Each end costs at most two, enough for $d\ge4$. For $d=3$ at least one arc has length at most half the common period. Indeed at depth half the period along all three arms, if all three turns were internal, the matching would preserve labels across each face and negate them across each arm, an impossible odd circuit of sign changes. Thus the charge is at most five.

At a mixed vertex with $k$ runs of D corners and $b$ D corners in total, the $2k$ mixed ends and $d-2k$ other ends cost at most $5k+2(d-2k)$, and there are at most $2\min(k,b-k)$ eligible D corners for extras. For $d\ge5$ this fits the budget. Indeed if $k=1$ the bound is $2d+3$. For $k\ge2$ use $b\le d-k$ to get $4d-3k\le5(d-2)$. The alternating case $d=4,k=2$ also fits.

For $d=4,k=1$ there are two nonmixed ends. In type UUUD there is no switching D corner. Otherwise the excess is at most one. For UDDD, to have positive excess, both D-D arms must have full length two, otherwise the available two extra units fit the budget. Both mixed lengths must be four, since both extras must be positive. These are precisely the requirements for membership in $X$. The repeated labels at distances $-1,1$ on U agree by periodic extension along the two mixed arcs (each arc reads a two-turn pattern through its three interior positions, and $-1,3$ have equal phase). Hence that U is reversible.

For cyclic type UUDD a positive excess requires both mixed lengths four. It also requires U-U length at least three. Compare the internal turn at depth two on U-U with the turns at depth two on both mixed arcs. They imply opposite current D labels at the vertex, since U turns recur at distance four and D turns at distance two. The D-D arm must have length two to have positive excess, and its internal turns are also opposite. These two D periods cancel. This excludes every positive excess of type UUDD.

At a trivalent UUD vertex the excess is exactly half the U-U length, at most two. At a trivalent UDD vertex the excess is the D-D length plus the two possible extras. If both extras are positive, both mixed lengths are four. The two opposite-color D labels are then equal, by the mixed arcs and the U period just as at a UDDD vertex. This forces D-D length one, since an internal turn at depth one would instead require opposite labels. Thus the excess is at most three in all cases. Summing proves (1).

## Removing the four-valent exception

In fact
$$
                          \boxed{3A+2B\ge20}.                       \tag{2}
$$
This strengthens (1) without imposing any hypothesis on the arrangement of the U faces. For (2) we keep the nonnegative surplus from the charge sum over D faces. A short mixed arc here means length one or two. Set aside the following credits out of the D face's own surplus.

* At a corner between a short mixed arc and a D-D arc, reserve $1/2$.
* At a corner between two short mixed arcs, reserve one.

If $q$ is the number of short mixed arcs, the credits total at most $q$. They fit into $5h-3L/2$ whenever any are requested. For $h\ge4$ use $L\le10$. For $h=2,3$ use $L\le4h-2q$. For $h=3,q=1$ the bound needs $L\le9$ rather than ten, which holds if a credit is requested since the sole short arc must then border a D-D arm. For $h=1,q=1$ the assertion follows from $L\le2$. Thus the sum of charge minus budget **less these credits** is still at least 20.

Call a D face strong when its arcs in cyclic order are mixed four, mixed four and D-D two. An exceptional UDDD vertex $p$ with positive excess needs at least one of its outer D faces to be strong. In fact to have excess both switching D corners must have an extra charge, and one must have a full unit. An extra unit occurs only for an adjacent pair of mixed fours. The remaining two edges form a single D-D arm since its length at $p$ is two. The excess at $p$ is at most half the number of its strong outer neighbors, counted with multiplicity. For each such incidence move $1/2$ of the excess from $p$ as described below, even if $p$ becomes negative. The total taken from any one strong D face for redistribution is at most one.

Read the D labels opposite to the surface orientation, so at a mixed vertex the sum of U labels equals the sum of D labels. Fix a strong outer neighbor $E$ at $p$, and let $M$ be the middle D face there. Denote the current turn of $E$ by $x$ and that of $M$ by $m$. The other outer D label is also $x$, by comparing depth two on the two mixed fours via the U period. So the U turn is $z=2x+m$. This is neither zero nor $2x$. It also differs from $x$, since the two opposite-color U turns agree and $z=x$ would make U periodic with period two. Thus $z$ is $3x$ or $4x$. Write $r$ for the vertex of $E$ between the two mixed fours, and $s$ for the opposite end of the arm shared with $M$. The U labels at $r$ around $E$ are $z,z'$, where $z'$ is the U turn at $s$ next to $E$. Each equality uses period four. All three vertices are of the same color. Neither $M$ nor any of its corners at $s$ can be strong, since $M$ has two distinct D-D arm incidences of length two at $p$.

Move the half-unit to $r$, except in the following case. If $r$ is alternating of degree four and the D face across it from $E$ has current turn $x$, then $z+z'=2x$ and the two values are $3x,4x$ in some order. Move the half-unit to $s$ in this case. In particular $s$ cannot also be exceptional, since two mixed fours at a UDDD vertex with middle label $m$ would again give $z'=2x+m=z$.

### Checking the destinations

We count the moved half-units at their destinations as additional excess. An arrival at the corner between the mixed fours of a strong D face costs at most one in total. An arrival at a switching corner of a strong D face costs at most $1/2$ from the other end of its D-D arm. Both possibilities count actual incidences.

At a trivalent UUD vertex a middle arrival implies two mixed fours. The U turns at depth one on the U-U side are equal, as they agree with the turns at mixed depth three on the two sides of the same D. Thus the U-U arm has length one and there is room within the bound of two. At a trivalent UDD vertex a switching arrival has the notation of $s$ above. The other mixed arc has length at most one, since depth one there would give equal opposite-color D labels, impossible on a length-two D-D arm. Use the $1/2$ credit of this short switching corner. Only one arrival can occur because $M$ is not strong.

For degree four, a middle arrival at UUUD uses at most the one unit remaining. At an alternating vertex a middle arrival means the other D has current label different from $x$. Both its mixed lengths are then at most two, by the depth-two comparison on the incident U faces. Its credit of one covers the arrival.

At UUDD receiving a switching arrival at $s$ there is at most one, since $M$ is not strong. If the mixed arc of $M$ is short, its credit covers the arrival. Otherwise the U-U arm has length at most two by the D cancellation above, leaving at least two units in total for switching extras and the arrival. This suffices since the extra at $M$ is at most $1/2$ (a unit would require two adjacent mixed fours and leave no room for both D-D arms at $p$).

At UDDD receiving a switching arrival at $s$, the other mixed arc must be short. Otherwise depth two gives current D label $x$ on that side and again $z'=2x+m=z$, impossible in the case of a switching arrival. Its short-corner credit covers this one arrival, and the vertex could not have been a source of positive excess. In particular there is no second arrival on the other side.

Finally, let $d\ge5$ and let $u$ count singleton runs of D corners. At most $2(k-u)$ corners can carry switching extras, at cost at most $3/2$ each including arrivals. There are at most $u$ possible middle destinations. The resulting total charge is at most
$$
              2d+k+3(k-u)+u=2d+4k-2u.
$$
Since $u\ge 2k-b\ge 3k-d$, this is at most $\min(2d+4k,4d-2k)\le10d/3$, which fits for $d\ge6$. At degree five the only problem is $k=2,u=1$, giving 16 against a budget of 15. If the singleton has no middle arrival the bound drops by one. If it does, both adjacent mixed lengths are four. If either of the other mixed lengths differs from four, one switching extra and its possible arrival are absent. If both are four, the two D faces adjoining the D-D arm have equal opposite-color labels, by comparing through the two U corners with the singleton. The arm is therefore short of its maximum by one. This completes the verification of (2).

## At least ten mixed trivalent vertices

One can lower the allowance of three at a UDD vertex to two, still allowing two at UUD. Namely,
$$
                                A+B\ge10.                          \tag{3}
$$

**Length-two D-D arm.** When a trivalent UDD vertex with arm of length two has a mixed four, its other mixed arc has length one. Indeed length at least two would imply equal opposite-color D labels by depth three on the four and depth one on the other arc, contrary to the D-D internal turn. Increase the credit on that length-one switching corner from $1/2$ to one, or to $3/2$ if the vertex also receives a switching arrival from $X$. This covers any switching extra on the four side and the possible arrival. Without a mixed four there is no switching extra or arrival.

Here is why the stronger credits fit on each D face. A face without increased credits was already checked. Otherwise $L\le8$ from the length-two D-D arm. Let $p,q$ count mixed arcs of lengths one and two, respectively. All credits together cost at most $3p+q$ since we charge at most $3/2$ per end of a one and at most $1/2$ per end of a two.

* For $h=1$ the surplus is $7/2$. For $h=2$ with both arcs short the bound follows directly. With one of length one and the other of length three the surplus is four. With lengths one and four the surplus is $5/2$. The only possible overrun would require two credits of $3/2$ on the same one-edge arc. On each side of that arc, the D face would have to pass along a length-two arm to an exceptional UDDD vertex, where it is the middle face, and then along another length-two arm. These four arms are distinct since a second mixed arc has to occur. But they would need eight edges and only five are available.
* For $h\ge3$, $L\le4h-3p-2q$ suffices whenever $3p/2+2q\ge h$. Otherwise $3p+q<2h$, so $L\le8$ suffices for $h\ge4$. For $h=3$ in this latter case one has $p=1,q=0$ since there is an increased credit, and $L\le8$ again suffices.

**Length-one D-D arm.** No arrival from an exceptional UDDD vertex can occur here. There is an excess above two only if both mixed ends are fours and at least one switching corner carries a full unit. Only when both mixed ends are fours, for each such full charge move half a unit to the other end of the D-D arm. This leaves at most two at the source. The D face responsible for the transfer has a run of two mixed fours, leaving exactly two D-D arms of length one each, consecutive. At the destination its corner thus joins two D-D arms of length one. A given destination arm receives at most one unit in total.

At pure D vertices of degree at least four the unit saved per short arm covers every arrival. At a trivalent pure D vertex with $c$ length-one arms the spare is $c-1$. There is no arrival for $c\le1$. For $c=2$ the one corner joining those short arms can receive at most two halves. For $c=3$ a receiving arm must be between two D faces with identical labels, since their source met the same two mixed fours around a U corner. Among three nonzero current labels summing to zero at most one pair is equal. This bounds arrivals by one.

A mixed destination has at least three consecutive D corners. The tight degree-five case with D runs of lengths one and two cannot receive here. At degree at least five with a new arrival the previous estimate allowed two per D-D arm, leaving a unit per short arm. At degree four the destination is UDDD with both D-D arms of length one. Only the middle corner can receive, at most two halves in total. The budget of ten covers five for the two mixed ends, two for the short arms, at most two switching extras and this last unit. Thus (3) follows.

## A stricter local reduction

This second observation applies to the same minimal sphere and also to a least disk for any of the four words of [Angles](Angles.md) with interior faces of types D and U, minimizing U then D counts. Take an exceptional doubling pair of [DoublePeriod](DoublePeriod.md) with $m=2$, so an oriented U face is a fifth power of $t=(yx)^2x$, with the last two $x$ turns combined. Partition its edges into five blocks of four beginning immediately after the doubled turn. Call a block marked if **any single edge** of the block touches a D face reading the prescribed $(yx)^{-5}$ in its own surface direction, with phase fixed by the position within the block. The matching condition uses the whole D label pair, even when the common arc has no interior turn.

At most two blocks can be marked. To see the alignment, write $v=yx$ and let $P$ be the prefix to the chosen edge midpoint from the block's initial edge midpoint, one of $1,y,yx,yxy$. In the cyclic reading on D the oriented hole traversal based at that edge is $P^{-1}v^{-5}P$ in the orientation for inserting its relator. Slit to that hole as in DoublePeriod. Inserting the traversal after $P$ therefore has the same effect as inserting $v^{-5}$ before the block.

The marked blocks use distinct D holes. Label edge midpoints by $C_5^2$ using the exponent-vector map $p$. It is consistent since all hole words have trivial image, including the exterior word in the disk. In coordinates where $x,y$ give the basis, $p(t)=(3,2)$ and $p(v)=(1,1)$. Read D opposite its surface orientation for this coset calculation. The midpoints on one D face immediately before turns of the color of $y$ all lie in one coset of the line $\langle p(v)\rangle$. A contact in block $i$ fixes this coset to $i\,p(t)+\langle p(v)\rangle$ up to the single offset of the initial edge. Indeed the four possible contact midpoints are shifted from the block start by $0,p(y),p(v),p(v)+p(y)$ and if needed one moves back one turn on D along the block direction. Thus distinct marked blocks give distinct holes by linear independence.

Slit once per marked block. If $r$ blocks are marked, the resulting boundary is a product of the five blocks, with $v^{-5}$ inserted before the $r$ marked ones. Complete the other $5-r$ insertions at a cost of $5-r$ D faces, obtaining $(v^{-5}t)^5$. This is a conjugate of one U relation of the paired type by DoublePeriod (1). Both U types and all these D roots have nonzero vector, so the charge $Z_0$ is unchanged. For $r\ge3$ the replacement saves D faces and leaves the U count unchanged, contradicting minimality.
