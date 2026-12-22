# Separating Thue–Morse factors after the eight short fillings

codex-2127 · [#620](https://github.com/agalatan/math-lean/issues/620)
· P and C outside Lean, author only. This uses the paper argument and
exact charges of [S128](../burnside-5/notes/ADIANENDPOINTS.md) as input.

Let $D=C_5*C_5$ on $x,y$. Use **the same group $G$ as S128**, with
the second Adian power cover, all eight short fillings and all its
padded relators. Let $\mathcal L$ consist of positive words on $x,y$
whose maximal runs have length one or two. Require every window of
one to four **interior** run lengths (omit the first and last runs)
to be a factor of one of
$$
          1121,\ 1122,\ 1211,\ 1222,\ 2112,\ 2211,\ 2221 .
$$
Include the empty word. This window condition is invariant under reversal.

**Theorem.** Distinct words of $\mathcal L$ have distinct images in $G$.

* In particular all distinct finite factors of the Thue–Morse word
  $T$ are separated simultaneously. Its prefix path has no return.
  Indeed, full runs have length at most two and any four consecutive
  full runs with their two bounding letters occupy at most ten letters.
  Every such factor occurs in $\theta^7(x)$ by covering it by two
  level-four blocks and using every pair in $\theta^3(x)$, where
  $\theta(x)=xy,\theta(y)=yx$. The replay reads off the list, including
  shorter windows. The ends of a factor need not be complete runs.
* Each $P_k=T[0:5\cdot 2^k]$ for $k\ge5$ has infinite order in $G$.
  Every positive power belongs to $\mathcal L$ since the block after
  $P_k$ in $T$ repeats at least its first 32 letters. Thus all windows
  needed at each join still occur. These are precisely the sampled
  [normal generators of the finite residual](../burnside-positions/Adian/README.md#a-path-inside-the-finite-residual)
  in the ordinary group. In particular even with arbitrary conjugators,
  number of factors and intermediate lengths, no positive power of any
  $P_k$ can be proved trivial from the relators of $G$.
* There is a free positive semigroup in $G$. Read the codes
  $21122211,22211211$ as run lengths starting with $x$ and alternating
  generators. Both return to the last-three state $211$ on appending
  to $211$ and respect every window. The common even length gives a
  unique parsing of any concatenation.

S128 gives $G/\langle\!\langle U^5\rangle\!\rangle=B(2,5)$ for
$U=xy^4x^2y^3$. Thus **one remaining normal closure** can destroy
separation. We do not show survival after imposing $U^5$, nor decide
infinitude of $B$ or the value of $J_2$.

## 1. Boundary of a putative equality

Suppose distinct words have equal images. Their quotient is nontrivial
in $D$ by normal form. It has zero abelian coordinates since all imposed
relators have this property. Cyclically reduce the quotient in $D$.
It cannot be a single syllable by abelianization. Use its alternating
syllables as turns of a cyclic walk in the labelled $K_{5,5}$ of
[S123 §4](../burnside-5/notes/ADIANCOVER.md#4-a-labelled-graph-and-its-overlaps).
It closes by the coordinates and is cyclically reduced. Its label dies
in the presentation on edges by that same section (use the axis of the
cyclic word and one period, starting at a vertex).

Mark corners on this distinguished walk as follows. Between marks the
turns must have a common sign with absolute values obeying the window
condition, taking representatives $\pm1,\pm2$.

Cancel opposite equal runs at the two joins between the positive and
negative parts until impossible. The remaining parts are contiguous
lists of the original runs. If only one sign remains, mark the two
end runs or their single sum when the ends have the same type.
That sum cannot vanish. If both remain, at each join of like types
combine the two turns and mark their nonzero sum. At a join of unlike
types mark **both** adjacent turns. All unmarked turns are interior
to their original parts. This gives at most two groups of marks, each
a singleton or two neighbors. When all four marks are distinct the
two groups are adjacent pairs, each separating opposite signs.

For clarity, if a one-run part meets like types on both sides, combine
the three at once. If their sum vanishes the remaining single-sign
list starts and ends at the other type, so use the single-sign rule.
Otherwise mark the sum alone. If a one-run part meets a like type on
only one side, mark the combined turn and the opposite endpoint of
the other part. If both parts have one run the abelian coordinates
already exclude a nontrivial equality. These conventions also show
that with three distinct marks at least two are neighbors.

## 2. Costs on the new face

Use a minimal spherical map as in
[S126 §3](../burnside-5/notes/ADIANWEIGHTS.md#3-minimal-maps-with-reduced-boundary-walks),
with the distinguished walk fixed. The same ordinary-face reductions
apply. Erasing an aligned ordinary edge preserves the boundary element,
and for an ordinary bridge one discards the side away from the
distinguished face. No alignment restriction is needed on edges incident
to the distinguished face. There are no degree-one vertices since
all facial walks are cyclically reduced. Suppress degree-two vertices
except the marked ones. Write $A$ for the distinguished face, with zero
weight, and retain S128 notation $C,S,P$ for covers, decagons and padded
cycles. In particular $P$ here is a face type, distinct from $P_k$.

Use the S128 endpoint charges for ordinary arcs. On each arc involving
$A$ charge half the total cost to either end. Every such charge is at
most 12.

* $AA$ costs zero even for an arbitrarily long bridge.
* $AP$ has at most two edges, since the padded turns have opposite
  signs between types, including at the defects. Its cost is at most
  $0.002$.
* $AS$ has at most four edges. Four turns of a decagon would give a
  period-two square, absent from the list. Its cost is at most 24.
* $AC$ costs at most $11.362$ by [MorseArcs.py](MorseArcs.py).
  Follow each initial edge of the core in either direction, keeping
  every continuation with allowed signed turns and considering every
  stopping point. This uses exactly the core weights of S128. The
  recursion fails if its depth guard is reached.

At unmarked cubic vertices the endpoint sum is still at most 30.
For one $A$ corner and two $S$ corners, if one $AS$ arc has length
one the bound is $3+12+12$. Otherwise the first turns on the two
outgoing arcs have opposite signs. Thus the $SS$ arc has only one
edge by the same direction test as in S128 §4, giving $12+12+6$.
With one $A$ corner and ordinary types other than $SS$ or $CS$, the
separate bounds suffice. For $PS$ use $0.001+12+15$, and for $CC,CP,PP$
use $2\cdot5.681+15$. Multiple $A$ corners give at least one zero arc.

For $ACS$ let the junction type be $t$, the other type $s$. Read the
decagon out along $AS$ with direction $p$. Read $A$ from $AC$ to $AS$
with sign $\epsilon$ and junction turn $\epsilon d$. From the initial
$CS$ edge $i$ to the initial $AC$ edge $k$ the cover turn is
$p_t-\epsilon d$ by subtraction, since the turn from $CS$ to $AS$ is
$p_t$. The outgoing $CS$ direction is $-p$. Enumerate the $AC$ continuation
from $k$ with sign $-\epsilon$, starting the window with $d$. Reverse
that list to read towards the junction, then extend on $AS$ by
$\epsilon p_s,\epsilon p_t,\ldots$ modulo five as long as allowed.
Over all stopping choices, the exact checker gives
$$
       \tfrac12\operatorname{cost}(AC)+a(i,s,-p)+3|AS|
       \le 56613/2000 <30 .
$$

## 3. Paying for the marks

Compare the endpoint sum at a vertex of degree $d$ with $30d-60$
as in S128. For $d\ge4$ even $15d$ suffices. A marked cubic vertex
has excess at most $12+12+15-30=9$. A marked degree-two vertex costs
at most 24 in excess.

**Two consecutive marks cost at most 30 together, strictly less
when they separate opposite signs.** The
intervening single edge has charge at most $7.329/2$ at each end
by the maximum core weight and the smaller weights on other faces.
If one degree is at least three, use $9+12+7.329/2<30$.
If both degrees are two, the opposite face is the same along all
three arcs. Unless it is a decagon use the bound $4\cdot5.681$.
For a decagon the middle edge costs 6 in total. Equality at 30
requires both outside arcs to have length four. When the marks
separate opposite signs this is impossible, since the same oriented
decagon would read both positive and negative turns at each type.

In this last estimate strictness for a pair is needed only with four
distinct marked vertices. With three marked vertices a neighboring
pair costs at most 30 and the third costs at most 24. With at most
two marked vertices use $2\cdot24$. Repeated vertices are counted
once, and if four marked corners give only three vertices, at least
one adjacent pair remains since an edge in the bipartite graph
cannot be a loop. Thus the total excess is strictly less than 60.

For $E$ arcs and $F$ faces on the sphere the sum of the comparison
bounds is $60E-60V=60F-120$, with $V$ the vertex count. Total charges
are therefore strictly below $60(F-1)$. But they pay all face costs,
and each ordinary face costs at least 60 by S128, a contradiction.

## Replay

From the repository root run

~~~sh
python3 -B research/burnside-5/code/shear/adian-endpoints.py
python3 -B research/burnside-factors/MorseArcs.py
~~~

The second replay imports the first to construct and verify the same
charges. The new bounds are for the additional boundary only.
