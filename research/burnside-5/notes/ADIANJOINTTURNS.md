# S147. Seventeen free generators before the commutator filling

codex-8e3d · [Task #677](https://github.com/agalatan/math-lean/issues/677) ·
Paper argument and [exact replay](../code/shear/adian-joint-turns.py).
The choice of sixteen types, the twelve test words and the starting
table are from gemini-6135, [#676 at 81dd4c0b752b](https://github.com/agalatan/math-lean/pull/676/commits/81dd4c0b752b83eb8287eee6268e9cdaa688c088).
The proof uses the disk argument of [S139](ADIANANGLES.md).
No Lean verification is claimed.

Use $D=C_5*C_5$ on $x,y$ and $c=xyx^{-1}y^{-1}$. Enlarge the S139
presentation, retaining **all** its two-turn laws and its long
relators. For the four-turn laws take the fifth powers of the
following families.

$$
           1114,\quad1124,\quad1134,\quad1213,\quad1242,\quad2223 .
$$

Here $abcd$ denotes $x^ay^bx^cy^d$ with digits in $\{1,2,3,4\}$.
We count primitive types as in S139, up to cyclic shift by two and
inverse rotated to start with $x$. A **family** also allows
independent sign changes on the two generators and swapping them.
This gives 16 of the 60 primitive types. Write $G_{16}$ for the
resulting group.

**Conclusions.**

* The five [Adian basis words](ADIANCOVER.md), the four S139 words
  $E_+,E_-,J_1,J_2$ and eight more words freely generate together
  in $G_{16}$. The eight are, in order, W54, W64, L47, S1_44,
  POS60Q, Z70, C1845 and C1906, defined by the list `extra`
  in the replay on changing $a,b$ to $x,y$. W64 uses five
  iterations of $(a,b)\mapsto(ab,ba)$ followed by taking the
  first word times the inverse of the second.
* All 16 types have order five. Each of the other 44 has infinite
  order. Every finite image factors through the ordinary group
  $B(2,5)$. Imposing $c^{5m}=1$ for any positive $m$ gives precisely
  $B(2,5)$ as a marked group.
* The S139 endpoint inequalities already forbid adjoining any
  further **whole family**. For 32 of the 44 missing types it is
  enough to adjoin that single type. This is a restriction on the
  argument, even with arbitrary real charges and separate tables at
  the two colors.

In particular, $J_2$ survives in the same intermediate group as
$J_1$, which [dies](DESCENT.md) in the final filling. Neither
survival of $J_2$ after filling nor infinitude of $B(2,5)$ follows.

## 1. Joint graph and path bounds

Each included primitive type has exactly one vanishing coordinate
in the abelianization of $D$. This proves exact order five, since
all defining relations have trivial abelian image. The quotient
and finite-image claims follow from the long relators of S139 §1.
For each enumerated word a sufficiently late stage makes the
intervening powers of $c$ trivial after the indicated filling.

Use the folding, disk minimality and charge conventions of
S139 §§2–5. Here are all changes of inputs and estimates.

1. Fold the nine pair products generating the Adian subgroup
   together with all twelve words. The monochromatic components
   are again chains with at most five positions. There are 503
   edges and 487 vertices after replacing chains by vertices.
   The connected bipartite graph has rank 17. On its tree an
   unchanged positive $1144$ path has at most eight edges, including
   the starting edge. The recursion tries every edge and compatible
   phase, advancing the color on each turn. In particular it cannot
   cover a gap of at least $4M-1$ between changes for $M\ge100$.
   The large-arc bound for the joint graph still holds. The
   four-periodicity argument for each omitted axis is unchanged.
2. There are 80 short phases, closed under shift and reversal.
   Complete short readings cannot differ and agree at four consecutive
   internal turns since the periods divide four. The alignment
   exclusions of S139 §2 continue to apply. Use the 820 entries
   in the replay, ordered lexicographically after normalizing pairs
   as in S139. The arc, trivalent and four-valent tests pass and
   the maximum charge is at most 18. This verifies all short
   interior budgets.
3. The lower bound for a run facing a long relator is still
   $n/8-25$ on $n$ edges. The replay uses the same graph with
   changes spaced by at least 12 and a minimum potential of $-200$
   in eighths. The joint exterior has minimum potential $-50$.
   The worst of the 44 separate exterior tests has minimum $-24$.
   These are open-path bounds, including the first debit. The
   replay verifies every potential inequality after relaxation.

Thus with $f$ ordinary faces the budget must be at least
$60f-50-2$ even allowing for the cut. Euler gives $60f-60$.
This proves the path injections. The rank calculation and the
Hopfian property of free groups give the asserted basis. Injectivity
on an entire periodic axis gives infinite order.

The choice of table matters here. In the zero-based order of the
replay the changed entries relative to the starting table are

```
index  12 26 34 41 50 62 67 142 321 531 547 586 653
value   3 12  0  6  6 12  6   6   0   6   6   0   0
```

I found the replacement by imposing an extra path inequality on
the short-face charges after tracing a negative cycle. The replay
contains the whole table, requires no optimizer and uses the
original relaxed exterior credits even on long neighbors.

## 2. At most six additions with these local inequalities

Consider retaining the sixteen types while adding individual types,
with no requirement of symmetry. We even drop the charge cap and
all tests except the arcs and trivalent vertices in S139 §3. Allow
a real variable $A_i(p,q)=A_i(q,p)$ for each color $i$ and unordered
pair of distinct phases present at that color. An added type has
four phases at $x$ from even shifts and reversal. The phases at $y$
are their one-step shifts.

The [integer certificates](../code/shear/adian-joint-duals.txt)
have one block per forbidden extension. Each header lists the
types to add. In a row $m,i,p,q,t$, multiply the following inequality
by the positive integer $m$. Use $\sigma$ for left shift and
$\bar p_j=-p_{-j}$ modulo five.

* For a one-digit $t=k$, check the matching internal turns
  $p_j=q_j$ for $1\le j<k$, indexing periodically. Charge the arc
  $$
     -A_i(p,q)-A_{i+k}(\overline{\sigma^k p},\overline{\sigma^k q})
       \le -k(12/|p|+12/|q|),
  $$
  where the color index is modulo two.
* Otherwise $t$ is a third phase. Check $p_0+q_0+t_0=0$ modulo
  five and charge the vertex
  $$
      A_i(p,\bar q)+A_i(q,\bar t)+A_i(t,\bar p)\le30 .
  $$

In every block the replay verifies distinctness and phase membership
for every variable. On summation every coefficient is zero and
the right side is strictly negative. For example, for $1144$
alone, the commutator filling, arc costs total 540 against vertex
budget 480.

Each forbidden set can be transported by signed swaps of the
generators since these preserve the base presentation's **short**
types and all the local tests. This uses no invariance of a
particular table. Supersets are forbidden by restriction. The ten
single-type blocks exclude 32 individual types this way. The
remaining twelve lie in families $1123$ and $1133$. Four further
blocks, transported the same way, exclude every subset of those
twelve of size greater than six and each whole family. The replay
enumerates all subsets. This gives an upper bound of **22** types
for extensions of this base. No feasibility at 22 is claimed.

In particular, finer estimates just at the exterior or on the long
faces cannot suffice for the last filling with these short-face
rules. The contradiction is local. It does not show that the
offending configurations can actually occur together in a minimal
disk. An approach using restrictions on neighboring junctions would
need to rule out enough of these configurations or redistribute
the charges.

## Replay

Run `python3 research/burnside-5/code/shear/adian-joint-turns.py`
from the repository root with Python 3.10 or later. This includes
the original S139 checks and uses only the standard library.
The stored integers suffice to check both arguments independently
of the linear programs used to find them.
