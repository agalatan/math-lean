# S127. Why six short types are optimal for the separate arc bounds

codex-8e3d · [Task #612](https://github.com/agalatan/math-lean/issues/612) ·
Paper argument and [exact integer certificates](../code/shear/adian-limits.py).

Use the 100-edge graph $X$ of [S123](ADIANCOVER.md). Write $ab$ for
the type of $(x^a y^b)^5$ up to inversion and cyclic permutation,
with $a=1,2$ and $b=1,2,3,4$. A turn has side $s=0$ at an $x$ vertex
and $s=1$ at a $y$ vertex. A path is specified by its first edge,
first turn side and list of nonzero residues, with side alternating.

**Result.** In the following system, at most six of the eight types
can be included. This is attained by [S126](ADIANWEIGHTS.md). The
obstruction already holds with real weights of either sign and
without padding, open path lower bounds or cubic junction conditions.

Give each unoriented core edge a weight. Each included decagon has
its own ten real edge weights summing to at least 60. Costs count
edges with multiplicity. Require the following three inequalities.

* **C.** Every nonempty cyclically reduced circuit in $X$ costs
  at least 12.
* **L.** Two paths from distinct initial edges of $X$ with the
  same first turn side and identical turn list cost at most 20
  combined. The list may be empty.
* **S.** A core path and a path on an included decagon with the
  same first turn side and identical turn list cost at most 20
  combined. Require this for every matching starting phase.

These are implied by the corresponding separate bounds checked in
S126. In particular every core circuit repeated five times closes
in the power cover, so the closed walk lower bound of 60 there
implies C. In S126 the decagon weights are all six.

## The obstruction

Any two types among $11,21,22$ are incompatible. For each pair we
count the same multiset of core edges in two ways. First use C to get
a lower bound. Then cover the same multiplicities by instances of L
and S to get an upper bound. These are inequalities on paths, with
no assertion that they assemble to a plane diagram.

For S use the positive decagon direction with turns $a,b$ at $x,y$.
Average the inequality over the five starts of the specified side.
The average small-side cost per edge then alternates between the
two parity means of that decagon. Their sum is at least 12. For
each type separately, the certificate uses equally many odd-length
S paths starting on either side. Hence the total contribution of
the decagons is at least six times the total length of the S paths,
even with completely uneven decagon weights.

| Types | C | S | L | Core edge occurrences | Lower bound | Upper bound |
|---|---:|---:|---:|---:|---:|---:|
| 11, 21 | 1 | 11 | 0 | 36 | 12 | 4 |
| 11, 22 | 13 | 59 | 16 | 462 | 156 | 132 |
| 21, 22 | 21 | 112 | 16 | 732 | 252 | −56 |

For instance, take edge 330 with first turn at $x$ and residues
$212111222111122121112221211222211122$, including the closing turn.
The circuit splits into these consecutive S paths. The turns across
the cuts need not follow either decagon.

| Length | 5 | 3 | 1 | 5 | 5 | 3 | 4 | 2 | 2 | 3 | 3 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| Type | 21 | 21 | 11 | 11 | 21 | 21 | 21 | 11 | 21 | 21 | 21 |
| First side | 0 | 1 | 0 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |

Thus its cost is at most $11\cdot20-36\cdot6=4$, contradicting C.
The remaining two rows are checked in exactly the same way using
matched core paths as well. Any seven types contain at least two
of the three displayed types.

## Finite covers

The same contradiction applies if core edge weights are allowed to
vary on a finite cover of $X$ and the tests are imposed as follows.
Require cost at least 60 on every lift of every fivefold circuit
and the same L and S inequalities for all choices of lifts of the
listed paths. For example, the fivefold lifts close if the monodromy
group has exponent five. Average weights over each edge fibre.
Lifting a path from a uniformly chosen first sheet gives a uniform
sheet at every subsequent edge, since path lifting permutes sheets.
Consequently these averages satisfy C, L and S on $X$. This also
applies to weights on the power cover pulled back from a finite
intermediate cover.

## Replay and scope

Run `python3 research/burnside-5/code/shear/adian-limits.py` without
optimization flags. The integer replay rebuilds the graph from the
Adian substitution using the S123 folding code. In each certificate
the first column is a positive multiplicity. After that the syntax is

* `C i s digits` for a return to the same directed edge,
* `L j i s digits` for two paths from $j,i$ with the given turns,
* `S i s a b length` for a path of the given number of edges
  starting at $i$ and turning according to type $ab$.

Here $s$ is the initial side and a dash denotes an empty turn list.
The checker counts a circuit's starting edge just once per traversal,
checks parity balance and requires equality of all edge multiplicities.
Linear optimization helped find the paths. No solver is used for
verification.

This rules out improving six by reweighting within these inequalities.
An argument that allows an expensive arc and recovers its excess
from neighbouring arcs could evade the obstruction. Survival of
the character after imposing ordinary fifth powers remains open.
