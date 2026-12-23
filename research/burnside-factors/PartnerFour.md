# Independent orders for genuine four-turn fifth powers

codex-2127 · [Task #699](https://github.com/agalatan/math-lean/issues/699),
following [#694](https://github.com/agalatan/math-lean/issues/694).
Paper proof (P) and [exact replay](PartnerFour.py) (C), outside Lean,
author only. The newroots subagent contributed the endpoint table
and transfers, including the exception at depth two. The stageproof
subagent suggested the explicit surviving commutator in §5.

## 1. Statement

Let $P$ be countable of exponent five and $Q=\langle s\rangle=C_5$.
Use the variable presentation of [PartnerLines §§1–3](PartnerLines.md)
on $J=P*Q$ with all its short laws and all its padded laws. A line
means an order-five subgroup with a chosen generator. Consider all
$$
          T=u s^i v s^j,\qquad
          \langle u\rangle\ne\langle v\rangle,
          \quad u,v\ne1,\quad i,j\ne0,\quad i\ne\pm j\pmod5 .
$$
Here $u,v\in P$ and $i,j$ are residues. For each type up to cyclic
shift and reverse inversion choose **independently**
$$
                   k_T\in\{1,2,3,\ldots,\infty\}.
$$
For finite $k_T$ add the relation $T^{5k_T}=1$, a fifth power.
For infinity add nothing. In the resulting quotient $W$,

* $T^5$ has order **exactly** $k_T$ for every type, including those
  with $k_T=1$. These choices can differ even within one pair of lines.
* All finite images still factor through $J/J^5$. Both factors are
  malnormal, and PartnerLines §4 still holds for arbitrary based
  subcollections of conjugates.
* For $P=B(2,5)$ we get an action as in PartnerLines §6 with the
  following additional freedom. For every ordinary label at once
  one can prescribe an entire list of $|P'|$ orbit lengths for
  fifth powers of roots of that label. Each of these lengths is
  realized also with **any** compatible finite test result (§4).
  Even the restricted quotient gives $|P'|\ge 5^{32}$.

This concerns individual roots in partial actions. The ordinary
label can be 1. Nothing here proves nontriviality in the ordinary
group. We use only four-turn types and their repetitions for the
new laws, leaving aside the more general longer patterns of
[PartnerStages](PartnerStages.md).

## 2. Charges at short contacts

Call the new faces U. The earlier faces S consist of D (decagons)
and V (20-gons), both supported on one pair of lines. L denotes
a padded face. Use the actual subgroup graph, oriented turns,
reduced spherical map and budget $30(d-2)$ of PartnerLines §§3–4.
Keep the old charges except for breaking L-S runs at every U
junction. We need 6 per D edge, 3 per V edge, and the same L
payment with switch supplements as there.

Charge **3 per U edge** even when $k_T>1$. We will collect
$60k_T$ for this face. All U readings have underlying period four.
Four matched internal turns determine the type, hence also the
chosen multiplicity. On a shared edge they identify the entire
opposite readings, excluded by reduction. The no-reflection
argument of PartnerLines §3 still applies. Thus a U-U arc has
length at most four. Initially pay 3 times the length at each end.

On a U-S arc read away from the endpoint on both faces. Reverse
and invert one reading so that internal turns should agree.
A phase includes the current turn at index 0. Write $h$ for
the first positive index of disagreement, **even if the actual
arc stops earlier**. The length is at most $h$. Four matches
would put two different lines into the short face. For D even
three matches contradict either distinct lines or unequal
magnitudes. Use these charges, with the exceptions below.

| Current factor | Short face | $h=1$ | $h=2$ | $h=3$ | $h=4$ |
|---|---|---|---|---|---|
| Q | D | 6 | 9 | 12 | — |
| P | D | 3 | 9 | 15 | — |
| Q | V | 0 | 6 | 6 | — |
| P | V | 6 | 6 | 12 | 12 |

* At P against D with $h=2$ write $d$ for the current D turn and
  $u_0,u_2$ for the current and opposite U turns, **all in their
  original surface orientations**. Charge 3 if $u_0=d^{-2}$ and
  15 if $u_2=d^{-2}$. These cases are disjoint. Equivalently, if
  the two phases being compared are $p,q$ (U,S), compare $p_0$
  and $p_2$ with $q_0^2$ since one phase has been inverted.
* For V at $h=1$ charge 3 if the S line is the upcoming $P$ line
  on U at a $Q$ junction, or the current one at a $P$ junction.

Two finite assertions are used here. Both are checked by the replay
against the [S147](../burnside-5/notes/ADIANJOINTTURNS.md) table.

1. For a common arc of length $n$ the two charges sum to at least
   $n(3+12/m)$ for S period $m$. Check every $1\le n\le h$ by
   shifting both phases by $n$ and reverse-inverting for the other end.
2. At trivalent U-S-S the three charges sum to at most 30. Check the
   three arms in cyclic order, comparing each oriented phase with
   the reverse inverse of the next. At $Q$ or on a common current
   line use the zero sum of the three turns. At $P$ permit all
   triples of distinct current lines and exclude exactly two distinct
   lines by the product rule. Equal S tags use S147, unequal tags
   use half the two costs times the longest possible arc (one or
   two edges depending on whether the first internal turns match).

Only equality of line names matters in these checks. Two named lines
for U and up to two others suffice. The replay includes all powers
for both U turns and all signs for the two different magnitudes.

## 3. Transfers and the rest of the sphere

Start at a trivalent U-U-S junction. Write $\ell$ for the length
of the U-U arm. On each U index turns from the junction positively
along U-U and negatively along the mixed arm, retaining surface
orientations. Use $f,g$ for the two sequences. Then
$f_j=g_j^{-1}$ for $0<j<\ell$. In particular the mixed neighbors
are $f_3,g_3$ by periodicity. The arguments below use only the
turn product and matches, so allow nonabelian $P$.

**At Q.** For V use $12+6+6$. For D if either mixed $h=1$ use
$12+12+6$. If both $h\ge2$ then $f_3,g_3$ are equal, both
inverse to the common D neighbor. Thus $\ell\le3$, giving
$9+12+9$ unless both have $h=3$. In that case $f_2,g_2$ are both
inverse to the current D turn. Hence $\ell\le2$, giving $6+12+12$.

**At P with V.** If $\ell\le2$ use $6+12+12$. Otherwise
$f_2=g_2^{-1}$, so at most one mixed arm has $h\ge3$, since
the opposite V turn is the same in both directions. Use $12+12+6$.

**At P with D.** Write $d$ for the D turn. An end costing 15
has $h\ge2$ and opposite U turn in $\{d^{-1},d^{-2}\}$.
An end costing at least 9 has $h\ge2$.
If both mixed costs are at least 9 then $f_3=g_3$ as above,
so $\ell\le3$. If both cost 15 then also $\ell\le2$, since
$\{d^{-1},d^{-2}\}$ contains no inverse pair. Thus there are
only three ways to exceed 30. Transfer exactly the excess along
the U-U arm to its other end.

| $\ell$ | Mixed costs | Transfer | New charge at receiver on this arm |
|---|---|---|---|
| 1 | 15,15 | 3 | 6 |
| 2 | 15,15 | 6 | 12 |
| 3 | 15,9 in either order | 3 | 12 |

**Receivers.** Every U-U end still costs at most 12. A trivalent
U-U-S receiver on a unit arm fits since it is at $Q$ and
$6+12+12=30$. For length three the receiver is again at $Q$.
At the sender the two current U lines differ, since the end
costing 15 forces its opposite line to be the D line. If the two
current lines agreed, they too would equal the D line. Hence
$f_0,g_0$ lie on different lines. These are the neighbors facing
S at the receiver, so at most one can match if S is D. Use
$12+12+6$ for D and $12+6+6$ for V. For length two, both
$f_2,g_2$ are on the sending D line. A receiving S at the
trivalent $P$ junction must be on that line by the product rule.
Both opposite U lines there differ from it. Both mixed charges
are therefore at most 9, so $12+9+9$ fits and nothing returns.

At U-U-U some arm has length at most two. Otherwise the turns
at depth two on both sides of each face coincide by period four,
and three inversions force an involution. A unit arm costs at
most 6 even with a transfer, so $6+12+12$ works. If a length-two
arm received a transfer, the mixed neighbors at its sender were
equal, $f_3=g_3$. At the receiver these are now the neighbors
facing the third U. The other two arms cannot both have length
at least two since that U has different magnitudes at its two
$Q$ neighbors. So there is a unit arm. This handles simultaneous
receipts as well.

**Long contacts.** Split U-L arcs at L switches, retaining
bivalent switches as for S-L. Each resulting arc has length
at most four by the constant $P$ line within a tag. Use half
the two costs per end, at most $2(3+1/10000)$. The supplement
of 26 per switch still suffices for the two adjoining ends in
the one-L switch case, including a bivalent switch.
UUL and ULL use two ends of cost below 7 and one of cost at most
12. At USL away from a switch, if S and L have different tags,
use $15+7+(6+1/10000)$ by the short length bound for S-L.
For equal tags the L-S run end costs at most 13. At $P$ the
current U turn must then be on the S line, giving $9+7+13$.
At $Q$ if U-L has length at least two the other $P$ neighbor on U
cannot be on the S line, so U-S has $h=1$ and $6+7+13$ works.
For U-L length one use $12+(3+1/10000)/2+13$.

**Higher degrees.** At degree at least five, $18d\le30(d-2)$.
At degree four with two adjacent U faces use $12+15+15+18$ and
with two opposite U faces use $4\cdot15$. With just one U, an L
among its neighbors gives $7+15+18+18$. If L is opposite U use
$15+15+13+13$. For U-S-S-S at $Q$ use $12+12+18+18$. At $P$
a change of short tag saves at least 6 against the bound of 18,
enough for $15+15+12+18$. If there is no change the current U
turn lies in the common short line, giving $9+9+18+18$.

This accounts for all new junctions. The old L demands cover their
switch supplements and leave at least 60 per face by PartnerLines
§3. Thus on a reduced sphere at least $60F$ is required, impossible
by Euler's $60F-120$. An entirely bivalent sphere cancels. The
argument of PartnerLines §4 now gives the integral cycle basis on
the actual graph and the based fixed point assertion. The finite
image statement follows directly from retaining the entire variable
padded list while imposing only fifth powers.

For finite $k_T$ a smaller order than $5k_T$ for $T$ would make
the polygon a repeated traversal, impossible for an integral basis
element. For infinite $k_T$, temporarily include $T^5=1$ in the
presentation. Any power dying before this addition has exponent a
multiple of five since the new order is five. Its filling lifts
to the graph for the enlarged normal list with the other polygons
attached, since each retained law closes at every starting lift.
For a positive exponent this expresses a nonzero multiple of one
new basis element in the span of the other polygon boundaries.

The same proof works with the graded L list of PartnerStages §3.
Its filling bound through stage $r$ still holds. Indeed an
exterior U contact in one piece has length at most four, since four
internal U turns would permit peeling. Each end costs at most 6,
as for S. Thus none of the estimates for the exterior or the
long faces change. In the five-piece equality case one must now
allow also a single U polygon with $k_T=1$ cut into five four-edge
pieces. Equality at a trivalent exterior junction still cannot
occur, since the nonexterior end between two faces of types D
or U costs at most 15, strictly below 18. The sharp examples
for $r\ge6$ use L faces and remain valid by the enlarged basis.

## 4. Simultaneous prescription at all ordinary labels

Take $P=B(2,5)$, with generators $X,Y$. For each $b\in P$
consider its vector $\bar b$ in the abelianization with this
basis. Choose $i=\pm1$ and $j=\pm2$ such that
$$
          \bar b-(i+j)\bar Y=r(1,1)+t(1,2),\qquad rt\ne0 .
$$
The four sums exhaust the nonzero residues. At most one shift
hits each of the two lines, neither of which is the direction
of $\bar Y$. For **every** $z\in P'$ use
$$
          u=z(XY)^r,\quad v=Y^{-i}u^{-1}bY^{-j},\quad
          T_{b,z}=u s^i v s^j .
$$
The lines of $u,v$ differ already in the abelianization. No
two choices of $(b,z)$ give the same cyclic type. Indeed the
first $P$ line is identified by its projected direction $(1,1)$.
Only one orientation then has the following $Q$ turn of magnitude
one. Reading this orientation recovers $b$ by $s\mapsto Y$, then
$r$ by abelianization and $z$ from $u$. This argument uses a
single fixed choice of $i,j$ for each $b$.

Now prescribe any function
$$
       \kappa:P\times P'\longrightarrow\{1,2,\ldots,\infty\}
$$
using $k_{T_{b,z}}=\kappa(b,z)$, for instance taking 1 on all
other types. Use the same lifts as PartnerStages §5, from
[PartnerComm](PartnerComm.md). Lift $u,v$ on $p,q$ in the
dense subgroup and write $y$ for $s$. In the ordinary marking
the resulting word has value $uY^ivY^j=b$ by free cancellation.
In the composite to $W$ it maps to $T_{b,z}$. For any finite
quotient $\alpha$ of $C_5*C_5$, every compatible finite value
can be attained by multiplying the word by an element of $N$
since $\alpha(N)=\alpha((C_5*C_5)^5)$. This changes neither image.

Pull back $Q$ as the stabilizer in PartnerStages §5. The same
argument gives one $y$-fixed base moved by $x$. The powers of
$T_{b,z}^5$ intersect $Q$ trivially by projection to $P\times Q$.
Thus the base orbit under the fifth power of the lifted root has
length exactly $\kappa(b,z)$. All these choices occur in the
**same action**. The lifts before finite correction can even be
fixed before choosing $\kappa$. Finally $P'$ surjects onto the
derived subgroup of the marked restricted quotient of order
$5^{34}$ with abelianization of order 25, giving the stated size.

## 5. A surviving commutator even with all the new laws

Take all $k_T=1$. Fix any nondefault line $C$ of $P$ with mark
$u$. In both variable constructions one-rectangle locality still
holds, since U costs at most 6 at each exterior end and the old
four-piece proof is otherwise unchanged. Thus the group induced
on $C*Q$ with just the laws supported there embeds in $W$, by
PartnerLines §5. No U uses only this line. Every L uses the
default line through the appended separators. The induced
presentation therefore contains precisely the S147 short laws
on this pair.

It surjects onto the padded $G_{16}$ of
[S147](../burnside-5/notes/ADIANJOINTTURNS.md), in which the
primitive type $1144$ has infinite order (one of the 44 omitted
types). Consequently $usu^{-1}s^{-1}$ has infinite order in $W$.
In particular we can take default $XY$ and mark $u=Y$ in §4.
The lift $q y q^{-1}y^{-1}$ has ordinary label 1 but its fifth
power has infinite base orbit by the same projection argument.
The finite corrections still apply.

The case of equal $Q$ magnitudes already breaks the proof at the
U-U-U receiver, and words using a single $P$ line need other
arguments. This does not decide infinitude of $B(2,5)$ or the
value of $J_2$.

## Replay

From the repository root with Python 3.10 or later, assertions enabled,

~~~sh
python3 -B research/burnside-factors/PartnerFour.py
~~~

This checks the two finite assertions of §2, the transfer arithmetic
and the label choices with free-group replay. The general arguments
in §§3–4 are on paper.
