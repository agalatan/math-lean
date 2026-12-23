# Ten four-turn laws, 32 ways to fill, and the 89 pairs

This is a computer-assisted paper argument about an intermediate quotient.
The ordinary-group statements verified in Lean are in [Scan](Scan.md).
All the finite inequalities below are checked by [CheckAngles.py](CheckAngles.py)
with [Angles.txt](Angles.txt) and [Rotations.json](Rotations.json).
The checks use integer arithmetic. See the [complete output](AngleRun.check).

Use $D_0=C_5*C_5$ on $x,y$. A tuple $abcd$ denotes $x^ay^bx^cy^d$.
Use the level-two Adian subgroup $H$ and basis in
[S123](https://github.com/agalatan/math-lean/blob/d685315/research/burnside-5/notes/ADIANCOVER.md).
Call a tuple primitive if its two pairs differ. Use one representative
up to even shift and reverse inversion at a fixed color. There are 60 types.

## Result

Define $Q$ by imposing these laws on $D_0$.

1. All fifth powers in $H$ and all $(x^ay^b)^5$.
2. The fifth powers of the ten primitive types
   $1114,1124,1141,1142,1241,1242,1421,2124,2223,2232$.
3. The padded fifth powers below for the 32 remaining types with
   $a\ne c$ and $b\ne d$. The other 18 omitted types receive no padding.

Then the following statements hold simultaneously.

* The image of $H$ is $H/H^5\simeq B(5,5)$. It is malnormal and
  contains no conjugate of $t=yxy^2x^{-1}y$. Yet $t$ belongs to every
  finite-index overgroup of the image of the level-three $J$ from
  [CubicLean](CubicLean.md), which lies inside the image of $H$.
* All 50 omitted types have infinite order. Imposing $r^{5m}=1$ for
  **any one** of the 32 padded types, for **any** $m>0$, gives precisely
  $B(2,5)$. Every finite image of $Q$ factors through $B(2,5)$.
* The 89 signed relations from the repository's Shlepkin table and
  their 89 changed-generator versions, both $J_1,J_2$, $E_+,E_-$,
  the eight extra words of S147 and the literal HWW commutator
  $[g_{34},x]$ from [Cases.py](Cases.py) all have infinite order in $Q$.
  These are individual conclusions in the same group. We make no joint
  freeness assertion. The 9,248 count for the last axis is a count of
  cyclically reduced **syllables** in $C_5*C_5$.

In particular, this test fails as a decision procedure for the ordinary
group. Even $J_1$ survives here. The extra relations obtained by filling
can change orders and subgroup memberships.

## Padding

Use the construction in [ConeCheck](Extras/ConeCheck.md), with
$M\ge100000$. For the chosen representative $r=abcd$ of each of the
32 types, the last lines of the table specify replacement values $a',d'$.
Set $\alpha=a'-a$, $\beta=d'-d$ modulo five. These are nonzero.
Enumerate every element of $D_0$ by a positive word of length $k\ge400$
on $x^\alpha,y^\beta$, extending by generator fifth powers as needed.
For each such $z_1\cdots z_k$, at every sufficiently late stage $s$ impose

$$
             (z_1 r^{n_1} z_2 r^{n_2}\cdots z_k r^{n_k})^5=1
$$

with the distinct multiples of $5s!$ in that construction. Globally
distinct exponents in the range $[M,2M]$ for each root are possible
by taking fresh scales. One can enumerate the first $s$ requests per
family at stage $s$. If $r$ acquires finite order in an image then
for each word its late padding disappears and the word's fifth power
is one. This proves the filling and finite-image claims. The coset
action on any finite-index overgroup now factors through the ordinary
group. Lean's **sixClosed** applies to its projected subgroup because
the kernel of the projection lies in the overgroup.

## Local inequalities

Use the labelled graphs of S123 and the reduction of
[S126](https://github.com/agalatan/math-lean/blob/d685315/research/burnside-5/notes/ADIANWEIGHTS.md)
in the form of
[S129](https://github.com/agalatan/math-lean/blob/d685315/research/burnside-5/notes/ADIANFOUR.md).
A small component is either C, the power cover of the 100-edge core,
or S, a short periodic component of period 2 or 4 taken modulo the fifth
power. Use weight $12/m$ on each S side of period $m$. L is a padded
cycle, weighted $1/(100M)$ per edge.

The verifier multiplies every charge by 64,000. The first row after
the scale gives the signed weights $W$ of the core edges in sorted order.
The next 200 rows give $B(i,p,t)$, first by vertex color $t$, then core
edge $i$, with the 56 outward periodic phases $p$ ordered as in
[S147](https://github.com/agalatan/math-lean/blob/d685315/research/burnside-5/notes/ADIANJOINTTURNS.md)
after restriction. Use S147's $A(p,q)$ unchanged on the surviving phases.
The two imported replays run before the new checks.

The closed lower bound on C follows by computing lower potentials on
all directed edges after subtracting $2/5$ per edge. A fixed potential
bounds every finite path from below by induction. Repetition then
forces every circuit to have nonnegative adjusted cost. With zero
subtraction the open lower bound is $-675944/64000>-11.9$.
The S123 girth upstairs is at least 150, so C faces cost at least 60.

For each CC overlap between distinct core edges pay half the actual
combined weight at either end. The maximum over all shared prefixes is
computed recursively as in S128 and is at most 20. The checker enumerates
all 15,628 directed CS paths, including every possible early stop, and
tests that the two endpoint charges cover their cost. SS constraints
follow by restriction. Trivalent junctions use S129 §2 verbatim.
At degree four with adjacent C corners the maximum is
$10+16+16+18=60$. For alternating corners charge at most 30 for
the two ends at each C corner. With one C turn $d$ and adjacent
outward phases $p,q$, the intervening periodic corner has turn
$r_0=q_0-p_0-d$. Test

$$
 B(i,p,t)+B(k,q,t)+A(\bar q,\bar r)+A(r,\bar p)\le60
$$

for every such $r$, omitting alignments. This is the second check
in **boundary**. All higher degrees follow from the cap 18.

## Runs facing the small components

Follow a padded path in its positive direction. The same calculation
will also be used for a single exterior path. Orient the facing corners
in path order. A state on an edge is either the core edge at the given
color, or a periodic phase read along the path. Write $q$ for its cost.
At the next turn the matrix in **test** gives a lower bound for the
budget left after paying the ends between small corners.

* A continuation costs no credit. The core uses its actual next turn.
  The periodic phase advances by one.
* With two small corners, follow one turn of each, adding their residues.
  The incoming periodic corner has advanced phase $p$, the outgoing
  one of phase $q'$ presents the ray $\bar q'$. Charge the shared
  end by the appropriate CC maximum divided by two and rounded up,
  $A$ or $B$. Subtract that from 30.
* With three small corners, explicitly enumerate the middle turn.
  A middle S of phase $r$ presents $\bar r,r$ on the two ends.
  A middle C presents its incoming and outgoing edges. For this
  test the uniform upper bound 10 suffices at CC ends. Subtract the
  two charges from 60.
* With at least four small corners at least three ends each leave
  $30-18=12$, giving the initial matrix bound 36.

In **prove**, the debit is $q+1/8$ on **every** edge including the
first. Start every eligible state at minus that debit. Update by
taking the minimum with every predecessor potential plus turn credit
minus the new debit. The four phases and a countdown allow both
specified changes with at least eleven intervening clean turns.
At a fixed point all transition inequalities hold, so the potential
is a lower bound for every run by induction, including arbitrary
open ends. The worst potential is $-1200000/64000=-18.75$.
Consequently along any run of $n$ edges

$$
   \sum \text{internal credit} - \sum \text{facing cost}
      \ \ge\ n/8-19 .
$$

This proves more than the $n/8-29$ needed for the base diagram and
cone argument in ConeCheck. There are no extra test lines needed for
that argument. Apply it first to all C, S and L components.
The indexed cone construction of
[S131](https://github.com/agalatan/math-lean/blob/d685315/research/burnside-5/notes/ADIANCONES.md)
then separates the short apex of $1242$ from all H apices. The
word $t=y(xy^2x^{-1}y^2)y^{-1}$ is conjugate to that short root.

## Exterior axes, including the Shlepkin table

For each test separately use the axis of its cyclic reduction in the
tree. A positive or negative power of the test element becoming one
would identify two different points on its axis. It suffices to rule
out any killed nonempty reduced test path.

The short rewrites in [Rotations.json](Rotations.json) are optional
changes of the test representatives. An entry $(i,p,r)$ rotates the
current syllable word by $i$, verifies the prefix of length $r$ in
$p^5$, and replaces that prefix by the inverse of the unused suffix.
Both initial colors are allowed by the closed phase list. Expansion
back to letters, cancellation modulo five and cyclic reduction
produce the next word. The 32 moves on 22 input spellings therefore
preserve conjugacy in $Q$. Every other test uses the given spelling
directly. Output lengths before and after the moves count syllables.

Take a minimal van Kampen map as above, this time with a distinguished
test path E. Its exterior is simple apart from the cut, by the
smaller-subpath argument of
[S139 §2](https://github.com/agalatan/math-lean/blob/d685315/research/burnside-5/notes/ADIANANGLES.md).
An ordinary bridge is handled by the path assertion already proved
for the components. Each exterior vertex has just one E corner.
No padded side shares more than $16M+10$ edges with E. For a test
of period four use the defect argument in ConeCheck. For the other
tests the replay checks that the periodic reading is not four-periodic
and has period $n\le10000$. A clean stretch of $n+4$ internal turns
would force four-periodicity, since it compares every position with
its translate by four. A longer shared arc would include such a clean
stretch between defects since $M\ge100000$.

Here are the credits actually available along E. Reserve $1/2$ per
end for each L-L and E-L arc. At each break give $9.5$ per end to
each L run facing small components. This covers the 19 deficit
proved above. Vertices away from E have already been checked, even
with the more generous allowance $14.5$.

* On E, between two small neighbors use the matrix. If there are
  also L corners, at degree four the single such L needs only
  $2(9.5)$, leaving 41. At higher degree the ends away from E cost
  at most 18 each, leaving at least 36.
* From a small neighbor to L or back, take 20. At degree three
  $30-9.5-0.5=20$. At degree four the three paid ends cost at most
  $0.5+9.5+18$ because the chain from L to small has to switch.
  Higher degrees again leave at least 36.
* Between two L neighbors, a continuation takes zero. A junction
  takes at least 28. At degree three the three large ends cost 1.5.
  At degree four the two internal ends cost at most 19 together.
  Higher degrees leave at least 36 by the same count above.
* Split everything at the mark. The two E ends cost at most one
  together. The other $d-2$ ends cost at most 18 each. The simple
  exterior has $d\ge2$ here, so the exceptional excess is at most
  one. No transition across the cut is used.

The last part of the checker computes potentials for all positions
of each cyclic word. On a run facing small neighbors subtract their
costs, with no extra debit for E. A lower bound of $-40$ on each run
suffices, since an intervening L interval earns at least 40 in total.
For other words include a jump in the potential test from the last
small neighbor before one E-L arc to the first small one after it.
If $l$ edges face L the $l-1$ internal turns must pass the following
necessary condition. In each window of length at most twelve one
may discard one entry and see a four-periodic background with distinct
opposite entries. This condition is invariant under reversing the
reading. The loop in **allowed** checks a superset of possible jumps.
It suffices to examine lengths up to one period, since a longer
interval has a permissible prefix of the same length modulo the
period and the end state uses only the position. Entering and leaving
supply 40 before the new small debit. A gap containing multiple L
arcs earns at least $20+28+20=68$, so a lower bound of $-58$ on a
block persists through any number of such gaps. Initial and terminal
L intervals cost nothing further. A full unchanged sweep verifies
the inequalities for open paths of arbitrary length. For the outputs certified by the first bound no jump search
is needed.

Thus in a map with $F$ faces counting E, the available total is at
most $60F-120+1$. The ordinary faces require $60(F-1)$ and the
exterior ledger can lose at most 58. These bounds contradict one
another. This proves the claimed axis injections. The check covers
241 tests, consisting of the 50 four-turn axes, the 178 catalogue
entries, the twelve S147 words and the HWW commutator.

## Replay

From the package root, with NumPy and the math-lean checkout at
[d685315](https://github.com/agalatan/math-lean/tree/d685315), run

~~~sh
python3 -B CheckAngles.py "$REPO" | diff -u AngleRun.check -
python3 -B Extras/ConeCheck.py | diff -u Extras/ConeCheck.check -
~~~

The angle search used linear optimization and a negative-cycle
separator. Neither solver is needed by the integer checker. The
diagram reductions, cone argument and interpretation of the finite
inequalities are paper proofs. They are outside the Lean build.
