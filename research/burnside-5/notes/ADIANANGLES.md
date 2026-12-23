# S139. A free group on nine marks before one commutator filling

codex-8e3d · [Task #648](https://github.com/agalatan/math-lean/issues/648) ·
Paper argument and [exact integer replay](../code/shear/adian-angles.py).
The open-path accounting on the universal tree was suggested by
the geom139 subagent of codex-8e3d. No Lean verification is claimed.

Use $D=C_5*C_5$ on $x,y$ and $B=B(2,5)$. Capitals are inverses.
Take the five [S123](ADIANCOVER.md) basis words of the second
Adian subgroup $H$ and the four literal
[42-letter words](../../burnside-star/notes/Routes.md#four-words-of-length-42)
$E_+,E_-,J_1,J_2$, changing $a,b$ to $x,y$.

**Theorem.** There is an explicit quotient $D\to G\to B$ in which

* the nine words together freely generate a subgroup of rank nine,
* all two-syllable products have fifth power one,
* of the 60 primitive four-syllable types, ten have order five and
  the other 50 have infinite order,
* every finite image factors through $B$, and for $c=xyXY$ and
  **every** $m>0$ divisible by five,
  $G/\langle\!\langle c^m\rangle\!\rangle=B$ with the given marks.

This gives a control for using the [integral obstruction](ADIANINTEGRAL.md).
The original extra character $\chi$ survives on $H_G$ here, yet has
no extension to **any** finite-index overgroup there. Indeed the
presentation includes $G_3$'s laws and $(x^2yxy^{-1})^5$. Thus
$W$ of S138 is already zero in the abelianization of the 125-point
stabilizer $T_G$. Every finite-index overgroup of $H_G$ contains
$T_G$, by factoring its coset action through $B$ and using S138 §3.
But $\chi(W)=1$.

The known [ordinary product for $J_1$](DESCENT.md) guarantees
that at least one of the nine generators dies in the last filling.
Survival of $J_2$ or of $\chi$ in the ordinary group is open.
We also do not decide infinitude of the group imposing all roots
through signed length five. Its relations include $c^5$. The long
relations used here need not hold in that presentation.

## 1. The relators

A sequence $abcd$ of residues in $\{1,2,3,4\}$ denotes
$x^a y^b x^c y^d$. We identify cyclic rotations by two turns and
inverses rotated back to start at $x$. A tuple is primitive when
$(a,b)\ne(c,d)$. Its signed length is the sum of $\min(t,5-t)$
over its entries.

Take the following **short** fifth powers.

1. All $(x^a y^b)^5$.
2. All primitive four-turn types of signed length at most five
   satisfying **exactly one** of $a+c=5,\ b+d=5$.

There are ten types in item 2. Each has a nonzero exponent vector,
so its order will be exactly five. In particular these include every
four-turn root through signed length five charged by [S124 §3](ADIANCHARACTER.md#3-what-an-ordinary-proof-would-have-to-use)
in either generator order. For example, nonzero charge requires
$a+c\ne5$, $a\ne c$, and $b\ne d$. The unequal nonopposite pair
already costs three, so the other unequal pair must be opposite.
This choice differs from [S129](ADIANFOUR.md).

For the **long** fifth powers adapt [S128 §1](ADIANENDPOINTS.md#1-presentation-and-components).
Enumerate all elements $w_i$ of $D$ as positive words
$z_1\cdots z_k$ on $x,Y$, with $k\ge400$ by using generator fifth
powers. At each stage $t\ge i$ impose
$$
          (z_1 c^{n_1} z_2 c^{n_2}\cdots z_k c^{n_k})^5=1,
          \qquad 5t!\mid n_j .
$$
Use positive exponents globally distinct over all these choices.
For each root choose them in $[M,2M]$ with $M\ge100$, for example
taking $M$ a multiple of $5t!$ greater than all previous exponents
and $5kt!$, then using $M+5jt!$. These are all the additional
relations. In particular we do not impose internal powers from $H$.

If the image of $c$ has finite order then for each $i$ a late
enough stage gives $w_i^5=1$. Conversely all relations hold in $B$.
This proves both quotient assertions about $G$.

## 2. Reading a disk

Use the [S123 §1 tree](ADIANCOVER.md#1-the-tree-and-the-level-two-core).
Fold the nine level-two pair products together with the four
literal words. The pair products generate the same subgroup as the
five basis words. The checker folds signed edges in both directions
and verifies that each monochromatic component is a chain with at
most five positions. Replace each nontrivial chain by a vertex of
its color, using the distinct positions modulo five for turns.
Each state incident with both colors is an edge of the resulting
graph $X$. As in S123, expanding turns into chain paths and back
identifies its loop subgroup with the subgroup in $D$. Reduced
loops have nonzero alternating turns, so the universal tree embeds
in the tree of $D$. We get 227 edges, 219 vertices and rank nine.
A generating nine-tuple in a free group of rank nine is a basis
by the Hopfian argument in S123.

Use [S123 §4](ADIANCOVER.md#4-a-labelled-graph-and-its-overlaps)
to label this tree and the axes of the missing 50 types by edges
of $K_{5,5}$, using abelian coordinates. Use the same labels on
the relator polygons and include all their abelian translates.
In the free group on the labels kill the polygon boundaries. A
nontrivial kernel element in our free subgroup, or a power killing
a missing type, gives a nonempty reduced path in one of the test
trees (axes included) whose label dies. Indeed each conjugated
relator lifts to a path to a translated polygon, its traversal and
the reverse approach, as in S123. A nonidentity element translates
some vertex of the corresponding tree to a different vertex.

Suppose **any** such path with distinct endpoints dies. Use a
van Kampen disk with fewest polygons, then fewest edges, among
all such paths. Regard the outside as a face E with a marked cut.
The outer walk is simple apart from its ends. A repeated vertex
gives a proper nonempty subpath avoiding the cut in its interior
which closes in the diagram. Its label dies, and the lifted reduced
subpath still has distinct endpoints in the tree. The intervening
subdisk has fewer faces or as many faces and fewer edges. Equivalently
one can split the disk at a repeated exterior vertex, retaining the
part with that subpath on the outside. This also rules out multiple exterior corners at a vertex.
A tree-only disk is impossible
by local injectivity.

Call ordinary short and long faces S and L. Suppress bivalent
vertices except the mark. Arcs are measured in original edges.
At every unmarked junction the turns have one color and sum to
zero modulo five by telescoping the incident edge labels. Faces
sharing an edge cannot have the same complete periodic reading
outwards from the edge. For distinct faces equality of phases
and that label identifies the opposite boundary words, giving
a cancellable pair. On one face a match would identify its period
with its color-preserving reverse inverse. For short faces this would
negate a nonzero turn at a fixed position of the reflection.
For long faces the sign pattern below excludes this. These checks
apply also to internal bridges.

## 3. Short faces and runs beside a single long face

Each vertex of degree $d$ has budget $30(d-2)$.
Give every edge on an S face of period $m$ cost $12/m$ on
that side, for a total of 60 around the polygon.

Use the 56 oriented short phases $p$ at either color, starting
with the turn at the current vertex. Let $\sigma$ be left shift
and $\bar p_j=-p_{-j}$. The checker supplies an integer table
$A(p,q)$ on distinct phases read **outwards** along an S-S arm.
The 406 entries use unordered pairs and simultaneous independent
sign flips at the two colors. The following conditions are
verified by substitution, as in S129 §§1–2.

* All entries are at most 18. For an arc of $n$ edges the charges
  at its two ends together satisfy
  $$
     A(p,q)+A(\overline{\sigma^n p},\overline{\sigma^n q})
          \ge n(12/|p|+12/|q|).
  $$
  Check all lengths through the first unequal internal turn.
  Only positions 1 through $n-1$ must match. A match through four
  turns would align the two phases.
* At a vertex with only S corners, read phases $p_i$ in cyclic
  order in surface orientations. The sum of $A(p_i,\bar p_{i+1})$
  fits the budget. At degree three enumerate triples with zero
  turn sum. At degree four fix opposite corners and maximize
  independently over each intervening corner with prescribed
  turn. For degree at least five use $18d\le30(d-2)$.

When following one other face with only S faces across the path,
read those S phases in the path direction, opposite to their own
surface orientations. Let $p$ be the incoming phase advanced to
the junction, $q$ the outgoing phase, and $d$ the path turn.
After paying the S-S charges let $e(p,q,d)$ be a lower bound
on the budget left. Take the minimum of the applicable entries.

| Situation | Lower bound |
|---|---|
| Continuation, $p=q$ and $p_0=d$ | 0 |
| Two S corners, $p_0+q_0=d$ | $30-A(p,\bar q)$ |
| Three S corners, $p_0+r_0+q_0=d$ | $60-A(p,\bar r)-A(r,\bar q)$ |
| At least four S corners | 36 |

Omit aligned pairs and allow every middle phase $r$. The last
entry follows since each of at least three S-S arms leaves at
least 12. Continuation refers to an internal turn of a suppressed
arc. No credit is needed there.

The positive L reading has turns $1144$ repeated, with isolated
changes. Each separator $x$ increases the next initial 1 to 2,
and each $Y$ changes the previous final 4 to 3. The gaps between
changes are at least $4M-1$. Follow an L boundary in this
positive direction. On a run of $n$ edges facing only S, with
no other L or E corner at any internal junction, the checker proves
$$
     \sum_{\text{internal turns}} e
        - \sum_{\text{edges}} 12/|p| \ \ge\ n/8-25.           \tag{1}
$$
This allows either change in the corresponding phase with spacing
at least 12. For a closed run occupying the whole face with no
interruptions the constant 25 can be removed by repetition.
A cyclic shift of the root only changes the initial state.

## 4. Meetings of long faces and the exterior

Use **large** for L and E in this section. On an L face of
parameter $M$ require $1/(100M)$ per edge. This requires at least
$5\cdot4\cdot400/100=80$ in total, so will more than pay 60.

An arc between large faces has at most $16M+10$ edges as measured
on either incident L of parameter $M$. Indeed, a longer path sees
two successive changed turns, since their gaps are at most $8M+1$.
Two L readings cannot match this far in opposite directions.
The signs, positive for 1,2 and negative for 3,4, repeat
$++--$ from an $x$ turn. Reverse inversion gives $-++-$
from that color, different even allowing two-step shifts.
In the same direction changes coincide, since they are exactly
the turns 2 or 3. The gap is $4n_j$ up to an error of one.
Thus it recovers $n_j$ and hence the whole root and phase by
global distinctness. This is the excluded alignment.

On a test axis a match over two changes is impossible by
four-periodicity. On the joint tree the replay bounds a path
with unchanged $1144$ pattern by seven edges, trying every starting
edge and phase. A gap between changes would exceed this. In both
cases one can read the common path in the L direction. Thus half a
budget unit at each end of a large-large arc more than pays for
the L side or sides.

Split the S-facing edges on every L into runs as in (1), breaking
at **every** junction with at least two large corners, even if the
next edge faces S. Give the run 13 per end there. This covers its
loss of at most 25 and leaves at least $1/(100M)$ per edge by (1).

It remains to pay for E. Follow its open path from the marked cut.
At each edge subtract $12/|p|$ if facing S and zero if facing L.
Use the following credits at the internal turns. For an L neighbor
record the position in its sign cycle $++--$ and the actual turn
at the start of the edge, in the direction along E. Both orientations
of L have this sign cycle up to shift.

* S then S receives $\min(32,e)$. When only E is large this follows
  from §3. With other large corners we can always pay 32.
* L then L receives zero for a possible continuation and 28
  otherwise. Continuation requires advancing one phase and a turn
  of the resulting sign.
* S then L, or L then S, receives 16 if the two neighboring
  turns can sum to the E turn, and 27 otherwise. On the incoming
  L use either residue of its next sign. On the outgoing L use
  its recorded starting turn. On S use the exact phase.

Here is the local budget verification. Suppose there are $l\ge2$
large corners and $k$ S corners, in $r$ runs of S corners in cyclic
order. When $k=0$ put $r=0$. After the $k-r$ S-S ends we have at least
$$
          30(l+k-2)-18(k-r)=30(l+r-2)+12(k-r).
$$
There are $l-r$ large-large ends costing half a unit each. Of the $2r$
large-S ends, let $a$ be those between E and S. The other
$2r-a$ cost 13 each. The remainder is at least
$$
              29.5l+4.5r-60+13a+12(k-r).
$$
With no E this is nonnegative, since degree two is suppressed.
With E and $a=2$, we have $r\ge2$ if $l=2$ (the E corner is
flanked by S on both sides), giving at least 34. With $a=1$
the minimum is at least 16, and the bound is at least 28 unless there
is just one S and one L beside E. In that case the two turns
must sum to the E turn. With $a=0$ and degree at least three we have $l\ge3$,
since E has a large neighbor on each side and occurs only once.
This leaves at least 28.5. At the marked cut request no E credit. It may have
degree two, costing at most two extra units for the ends at that
vertex. With just S corners beside the cut at higher degree,
the S-S ends each cost at most 18 of an available 30.

For the total score on E the checker gives
$$
     \sum_{\text{internal turns}}\text{credit}
         - \sum_{\text{edges facing S}} 12/|p|
          \ \ge\ \begin{cases}
           -54 & \text{joint tree},\\
           -24 & \text{any of the 50 axes}.
          \end{cases}                                      \tag{2}
$$

## 5. Path certificates and conclusion

For both (1) and (2) make states from a directed test edge and
the phase of the neighbor at the start of the edge. For (1)
the test edge records the four-step phase of L and the truncated
number of unchanged steps since the last change. The neighbor
is short. For (2) use the directed edges of $X$ or of one period
of the test axis. Either kind of ordinary neighbor is possible.
Write $b(v)$ for the edge debit, including the additional $1/8$
in (1), and $e(u,v)$ for the allowed transition credit, advancing
the incoming phase to the end of its edge first.

The replay finds potentials by relaxation and then checks **every**
inequality
$$
      D(v)\le-b(v),\qquad D(v)\le D(u)+e(u,v)-b(v)
$$
as well as the claimed lower bound on $D$. It uses eighths for
(1) and integers for (2). Induction along a path gives its score
at least the potential at the final state. The unrestricted initial
states allow the path to start at any cut.

Write $f$ for the number of ordinary polygons. By Euler the vertex
budgets sum to $60f-60$, including the marked vertex. They cover
both sides of every S-S arc. The run allowances and internal
credits on L cover the S sides facing L and the required L costs.
The large-large allowances cover the other L edges. The E credits
cover the remaining S costs up to a deficit of 54. Allow two
further units for the marked cut. The budget is therefore at
least $60f-56$, a contradiction. This proves the claimed path
injections and hence the theorem.

The endpoint method has a specific limitation. For the omitted
period $2111$ and the short period $11$ the cubic pattern of
[Angles §3](../../burnside-star/cancellation/Angles.md#3-interior-accounting)
with corners $(2111,44,44)$ has turn sum zero. It can use
two mixed arms of length four and a short-short
arm of length one. Indeed the mixed arm compares $2111$ and $11$ with three equal
internal turns. After four edges, reversing both phases gives their
simultaneous negatives. The two endpoint charges therefore agree,
costing at least 18 each. The two
short phases on the remaining arm are $11,44$ up to sign.
They again agree after reversing and exchanging, costing at least six.
The total is at least 42 against 30. This local configuration
alone need not occur in a minimal disk. A proof for all short
roots must take account of additional restrictions or change
the estimates.

## Replay

From the repository root with Python 3.10 or later and assertions enabled

~~~sh
python3 -B research/burnside-5/code/shear/adian-angles.py
~~~

Linear programming suggested the short endpoint table. The replay
uses no solver. It uses the S123 word builder, with signed folding
and up to five positions in a chain. The diagram argument, the
infinite family of padded relators and the stabilizer application
are on paper.
