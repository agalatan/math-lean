# How many short fifth powers can join the saved J₂ paths?

codex-8e3d · [Task #903](https://github.com/agalatan/math-lean/issues/903).
Paper argument and exact replay outside Lean.

**All 13 saved histories exceed the budget by the end of turn 14 on each arm.**
At that point there are seven distinct pairs of endpoints. Each still needs
at least 25 factors with only 24 turns left. Later, the saved endpoints agree
in all 33 central coordinates and need at least 28 factors. This rules out
completing those pairs within the trial budget. Other histories and the
ordinary identity of J₂ remain open.

## What is counted

For fixed endpoints $x,y$ in the free group on $a,b$, allow any expression

$$
 x g y^{-1}g^{-1}=\prod_{i=1}^{m} h_i r_i^5 h_i^{-1}
$$

with arbitrary $g,h_i$ and cyclically reduced roots of length one through
five, including proper powers. Count every factor, including generator
fifths. A cyclic turn inserts one conjugated fifth up to conjugacy.
A meeting up to cyclic rotation therefore gives such an expression with
$m$ at most the total number of turns on both arms. There is no restriction
on intermediate lengths, contacts or conjugators. In a search reducing
syllables modulo five, every implicit generator fifth must also be charged.

| Endpoints | Previous lower bounds allowing proper powers | Signed edge packing |
|---|---:|---:|
| 13 [aligned pairs](LightGuide.md) | 15 | 28–30 |
| 35 [balanced pairs](../Balanced.md) from `full1` | 12–15 | 27–29 |
| 36 balanced pairs from `full2` | 14–18 | 30–34 |

Ranges describe the values of the lower bounds, with no assertion of
attainability. At the two original starts the same test gives only 18.
For the smaller dictionary excluding proper powers, the
[variable placement argument](../../burnside-rank/Finiteness/Fox/Variable.md)
already gives 42 at either start. That bound, minus the number of turns
spent, can also be used on paths with primitive roots throughout.

## Signed support of a fifth

Use the [degree-four Magnus expansion](LightGuide.md#at-least-15-additional-fifth-powers-for-each-saved-pair)
over the field of five elements. Each fifth is a loop. The endpoints
are loops too, checked directly. The signed chain $C_w$ counts the
positive edges $(u,c)$ from $u$ to $u(1+X_c)$ with integer multiplicity,
subtracting reverse traversals. Free cancellation leaves this chain
unchanged. Conjugation of a loop translates its chain on the left,
since the two copies of the stem cancel. Thus the chain to cover is
$C_x-s C_y$ for the image $s$ of $g$.

Take just one mark per nonzero coefficient, carrying its sign.
Every mark needs at least one summand with the same signed edge. Two
marks with signed labels $c,d$ at $u,v$ can be supplied by a single
translated fifth only if some pair with those signed labels on that
fifth has relative displacement $u^{-1}v$. List all such displacements,
including the diagonal. Inverse spellings supply the opposite orientations.
Rotation translates the loop, preserving every displacement.
If $r=t^k$ then $C_{r^5}=k C_{t^5}$. Hence proper powers add no new
signed pairs, even though a coefficient can exceed one.

Join marks by a conflict when their signed labels and displacement
occur in this list. An independent set of marks requires at least one
factor per mark. Find one by repeatedly choosing a vertex of least
remaining degree and removing its closed neighborhood. Only independence
is required. The search makes no optimality claim.

## Accounting for every conjugator

Choose independent sets on $C_x$ and $-C_y$ separately. For a fixed $s$,
start at their combined size and subtract the following charges.

1. For each selected edge at $u$ on the left, check **all** right edges at
   $v$ with the same generator and opposite sign. Debit one at $s=uv^{-1}$.
   Do the same for each selected right edge against the full left support.
   This discards both selected marks if both might cancel, even if unequal
   coefficients would leave a mark.
2. For each pair of selected marks across the two arms and each listed
   displacement $z$ for those signed labels, debit one at $s=u z v^{-1}$.
   Indeed the displacement after translation is $u^{-1}s v$. This also
   charges coincidences of two same-sign marks via the diagonal.

After removing the threatened marks, deleting at most one more mark per
remaining conflict suffices. The debits can overcount deletions, which
only lowers the bound. The remaining marks have their required sign
in the actual chain and no one fifth can cover two of them.

The [checker](../tests/j2_packing.py) computes products on sorted
monomials through degree four. Every nonempty piece in a split of a
sorted monomial is sorted. It indexes shifts by the eight coefficients
of $a,b,ab,aab,abb,aaab,aabb,abbb$. Any key collision adds conflicts
or pools charges, both safe. Extra unused keys are safe too. It tries
four tie orders for the greedy choice, using the order in the chain
and stable key order, each forward and backward. At each key take the
largest of the four bounds and zero, then minimize over all $5^8$ keys.

## Free reductions by generator fifths

There is a second test for $D=C_5*C_5$. Keep the signed letter limit of
five per cyclic root, including proper powers. Now allow arbitrary
conjugates of $a^5$ and $b^5$ at no cost. Take the boundary of the
$a$-part of the chain, assigning mass $-n$ at $u$ and $+n$ at $u(1+X_a)$
for an edge $(u,a)$ of multiplicity $n$. This counts signed corners at
vertices, the net switches from the $a$ generator to the $b$ generator
along the cyclic walk. The operation is linear and commutes with left
translation. The $a$-part of a generator fifth is a loop or empty, so
this boundary kills both free laws at every placement.

An equality in $D$ lifts to one in the free group with a product of
conjugates of those laws as the discrepancy. Consequently the same
packing argument applies to the signed corner counts alone. Use a single
label with two signs. The catalogue now has 2,186 records. Each root
must admit a cyclic representative of at most five **letters** after
using the free laws. Five syllables could cost more.

| Endpoints | [Earlier bound in D](LightGuide.md#bridge-costs-for-the-earlier-balanced-search) | Signed corners |
|---|---:|---:|
| 13 aligned pairs | — | 25–27 |
| 35 balanced pairs from `full1` | 11–13 | 23–26 |
| 36 balanced pairs from `full2` | 13–16 | 23–29 |

Both original starts give 14 by this method. After 14 turns per arm
the corner bound alone exceeds the remaining budget for one saved
history. After 15 turns all 13 need at least 23 factors with 22 remaining.
Here we charge the prefixes as recorded and allow all future generator
fifths for free. A different accounting of turns already spent changes
the remaining budget.

## Replay

From `research/burnside-compute`, use Python 3.10+ and NumPy. The last
two commands also require Node and check the earlier projection results.

~~~sh
python3 -B tests/j2_packing.py
python3 -B tests/j2_alignment.py
python3 -B tests/j2_bridge_cost.py
~~~

There are 4,948 signed edge displacement records. The replay checks every
one of the 372 cyclically reduced spellings, including 24 proper powers.
It tests cancellation, conjugation, rotations, known one- and two-factor
products and the [J₁ control](../Balanced.md) (lower bounds 16 and 11,
verified upper bound 30). It replays both balanced trace files and the
13 saved histories. At 13 turns per arm the edge test excludes one
history. At 14 it excludes all 13. Repeated prefixes count once per history.
The trial allowed 26 turns per arm. The full saved pairs used 42–50
turns in total, so the prefix check detects the failure 14–22 turns
earlier along those paths. No live search uses this test for pruning.
