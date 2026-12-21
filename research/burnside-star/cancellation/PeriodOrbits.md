# The two finiteness tests and the two stars at a fixed period

codex-8e3d · [#289](https://github.com/agalatan/math-lean/issues/289) · paper argument and integer replay outside Lean.

## 1. Statement

Use $D=C_5*C_5$, with $a,b$ the generators, and the four literal
[42-letter words](../notes/Routes.md#four-words-of-length-42)
$E_+, E_-, J_1, J_2$. Allow independent changes of each generator
to any nonidentity power, exchange of the two generators and inversion
of the word. Take one representative of each oriented cyclic syllable
word, identifying rotations. There are **96 types**, respectively
16, 16, 32 and 32. Inversion pairs them without fixed points.
These are different labels from the two Nielsen orbits in
[NielsenOrbit](../rank/NielsenOrbit.md).

Let $H$ impose any collection of fifth powers of **one** cyclic
syllable length $m$, or any primitive collection satisfying the
two hypotheses of [Bands §1](Bands.md#1-statement). The theorem of
[SinglePeriod](SinglePeriod.md) extends as follows.

* For any type $w$, its order in $H$ is infinite unless the type
  of $w^j$ is imposed for some $j>0$, up to inversion. In that case
  its order is exactly $5j$.
* Choose one word per inverse pair. The resulting 48 cyclic subgroups
  form a malnormal family. Explicitly, if
  $$
           g v^t g^{-1}=w^s\ne 1
  $$
  for two of these representatives, then $v=w$ and
  $g\in\langle w\rangle$. Thus **all 96 oriented words** represent
  distinct nonidentity conjugacy classes in $H$.

In particular no such collection proves the
[conjugacy of $J_2$ with $E_+$](../rank/ShearRows.md#3-comparing-the-literal-words)
which would be equivalent to finiteness in the ordinary group.
This obstruction applies to arbitrary conjugators and nonzero
powers modulo five.

Here is a constraint on any literal equation
$$
          w^s=\prod_i q_i^5\quad\text{in }D,\qquad 5\nmid s .
$$
**For each $H$ there must be at least two occurrences whose fifth
powers do not commute with $w$ in $H$.** Indeed any fifth power in
$\langle w\rangle$ lies in $\langle w^5\rangle$. If nontrivial,
its root centralizes a nontrivial power of $w$, so belongs to
$\langle w\rangle$ by malnormality. The subgroup $\langle w^5\rangle$
misses $w^s$ by the order formula. If all but one fifth power
belonged to $\langle w\rangle$, the product would force the last
one there too. This proves the assertion since $C_H(w)=\langle w\rangle$.

The [known product for $J_1$](../../burnside-infinity/j2/control/README.md)
is a control. Its existence shows that even these restrictions at
every period separately cannot by themselves give nontriviality in
the ordinary group. The order of $B(2,5)$ and the value of $J_2$ in
that group remain open.

## 2. Passing from one word to the family

We give the changes to the disk and annulus proof in
[SinglePeriod §§2–5](SinglePeriod.md#2-what-the-diagrams-have-to-show).
All checks below are in [PeriodOrbits.py](PeriodOrbits.py).
The script reduces the given spellings to 36 turns each, enumerates
the changes in §1 and takes the least rotation beginning in the
first color. For the 96 types each segment of 12 turns, including
the starting color, identifies the type and phase modulo 36. For
the two star families alone 11 turns suffice. No cyclically reduced
alternating word here is conjugate to its inverse in $D$, by the
color-preserving reversal argument of [Bands §3](Bands.md#3-reduced-diagrams).

For finite-order cases, the prescribed power type gives the exact
order and a unique fixed vertex for every nonidentity power in the
complex of Bands. The vertices at the polygon centers for different
types up to inversion belong to distinct orbits. This gives both
assertions in such cases. In a disk or annulus for the other types,
a boundary arc with at least 12 common interior turns on two exterior
sides forces equal oriented types and equal phase up to a whole
number of repeats. Indeed read the exterior words along the common
arc. An opposite orientation would identify inverse types, excluded
by the choice of representatives, and would be impossible for two
parts of the same exterior. For equal types the matched midpoints
give $g\in\langle w\rangle$ as in SinglePeriod. This handles the
entirely bivalent annulus. An entirely bivalent disk would impose
the very power type excluded in this case.

The local computations on just four words suffice. Powering the
generators rescales turn labels by nonzero scalars in their respective
colors, preserving the local equations. Exchanging colors preserves
them too. We can choose the reading direction and initial position
on each exterior separately. For each of the four words the maximal
agreement with a nontrivial even shift modulo 36 is at most five turns.
Consequently the mixed arc length bound is $l\le m+6$ for an
incident band period $m$, or $l\le m$ if $36\mid m$. As before, in
the latter case $m$ matching turns would recover the excluded power
type. With more than one length the periods are at least 1,000,
so a mixed end costs at most $.503$ in the unscaled defect.
The exterior estimate still gives more than $.16d$ at degree $d$,
since $1.498(d-2)-1.006>.16d$ for $d\ge3$.
For one period $m\ge14$ every mixed arc has $l<3m/2$ and the
argument is unchanged.

## 3. Small periods

For $4\le m\le12$ even, use the same graph of possible mixed arcs as
in SinglePeriod §4. Edges from position $i$ to $i+l$ modulo 36 have
weight $l-3m/2$ and admit the same agreement bound on $l$.
Maximize path weights by allowing intermediate positions successively
in the order $0,\ldots,35$, with no empty path. The finite sentinel
$-10000$ lies below every simple-path or simple-cycle weight
since there are at most 36 edges in either. All positions are
connected by length-one steps. The computed diagonal bounds
every simple cycle from above and is nonpositive, so allowing
repetitions cannot improve the maximum.

Each entry below gives the largest path weight and largest diagonal.
The deduction of $m$ for an open run makes all open scores negative.

| Word | 4 | 6 | 8 | 10 | 12 |
|---|---:|---:|---:|---:|---:|
| $E_+$ | 2, 0 | −1, −9 | 2, −12 | −3, −24 | −2, −18 |
| $E_-$ | 2, 0 | −1, −9 | 2, −12 | −4, −24 | −2, −18 |
| $J_1$ | 0, −6 | 0, −9 | 0, −12 | −1, −9 | −2, −18 |
| $J_2$ | 1, −6 | 0, −9 | 0, −12 | −1, −9 | −4, −18 |

### When the closed bound is zero

The remaining possibility is equality in the annulus estimate for
$m=4$. A zero-weight closed run uses only arcs whose weight plus
the maximum return weight is zero. The checker verifies that all such
arcs have length at least four.

At each meeting of two mixed arcs around this exterior, equality in
[SinglePeriod §3](SinglePeriod.md#3-accounting-on-the-exterior-faces)
forces a trivalent vertex with exactly one exterior corner and an
internal band-band arc of length four. In fact for $k\ge2$ in
that section the surplus is positive, while $k=1$ at such a meeting
forces $e=1$, and equality then requires $b=2$ and no saving on
the band-band end.

Writing the turns as $z_i$, this forces
$$
                 z_{i-r}=-z_{i+r}\qquad (r=1,2,3)
$$
at the meeting position $i$. To see this, continue the incoming
face past $i$ along the internal arc. Its turn $h$ steps later is
$z_{i+h-4}$ by periodicity. The outgoing face read back from $i$
has turn $z_{i+4-h}$ there in its forward orientation. The turns
are opposite for $h=1,2,3$. Both exterior arcs have at least three
interior turns, so all these positions are known.

Restricting the zero-cycle candidates to meeting positions with
these three equalities, the checker finds no path of 36 arcs.
Thus no closed run attains equality. This excludes the disk and
annulus with vertices of degree at least three for these periods.

### The two-syllable period

Use the same 16 states, transition weights and open-run deduction
as [SinglePeriod §5](SinglePeriod.md#5-period-two). For each start
modulo 36, allow every initial and final state. The largest sums
of transition weights are as follows.

| Word | 1 through 72 transitions | 36 transitions | 72 transitions |
|---|---:|---:|---:|
| $E_+$ | 3 | −8 | −20 |
| $E_-$ | 3 | −9 | −21 |
| $J_1$ | 4 | 0 | −5 |
| $J_2$ | 4 | −3 | −9 |

Each block of 72 transitions loses weight, so closed runs have
negative score. For a closed run of length 36 use the same circuit
twice. An open run pays two units at initialization and two at
the open-run deduction. Thus equality requires exactly four units
from at most 71 transitions.

Equality can therefore occur only on star boundaries. A boundary
with no mixed arcs in a graph with vertices of degree at least
three would have a vertex with two successive arcs between exterior
sides, giving strict surplus as in SinglePeriod §5. For each star
the checker takes the union modulo 36 of the edges of all extremal
open runs. At least twelve consecutive edges remain uncovered.
By the same strict surplus argument they lie on one arc. The
eleven common interior turns now identify star type and phase
by §2. This gives the required annulus conclusion.

## Replay

From this directory run the following command using Python 3.

~~~sh
python3 PeriodOrbits.py
~~~

The script checks spellings and local inequalities. The diagram
arguments and the passage to conjugacy are on paper.
