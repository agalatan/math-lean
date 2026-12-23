# Locating the extra signed occurrences

The counts refer to the 31 mixed relators of the 33-law presentation in
[the input table](../Law/Basis.check). These bounds are specific to those
relations. They do not bound the number of arbitrary fifth powers needed
to express a fifth power.

Write $D=C_5*C_5$, $I=D^5$, $R=R(2,5)$. In $I/[I,I]I^5$ express a given
four-syllable candidate fifth as a sum of signed conjugates of the listed
fifths, if possible. Each summand costs one. Conjugators have unrestricted
length. For the 16 first losses in [Collapse](../Fold/Collapse.md), exactly
six suffice by [Prices](../Prices/Six.md). **Each of the other 140 costs
at least 14**. These are paper deductions from finite calculations using
the HWW table. There is no upper bound here on the remaining costs.

## 1. Signed totals

[Counts](Counts.py) inverts the 31 rows in the central relation space of
the restricted group after imposing the two factor laws. The justification
of these rows is the overlap calculation in [Prices §2](../Prices/Six.md).
In every proposed expression the sum of coefficients modulo five for each
type is forced. The output in [cost.check](cost.check) is in the order of the
listed laws. If the forced totals are $a_i$, at least
$\sum_i\min(a_i,5-a_i)$ signed occurrences are necessary. A further type
used despite total zero costs at least two more. Rotation and inversion of
a target preserve the cost, by conjugating the whole proposed expression or
changing all signs. Thus the 39 representatives suffice.

## 2. A second test at index 125

[ind.cpp](ind.cpp) uses the quotient $Q$ given by retaining HWW digits
1 through 3. Let $L$ be the subgroup of $R$ with those digits zero. Take
a central lift of $L$ by a group of order five, allowing errors on every
triangular power and crossing on digits 4 through 34. Unlike the lift of
the whole group, no defining choices are needed. Check all 5,456 overlapping
positive rewrites on these digits. As in the original central calculation
the triangular collection terminates, the central digit commutes and the
resolved overlaps give unique normal forms.

On the directed $x,y$ edges of the right Cayley graph of $Q$, let $r_a$
be the ordered representative of $a\in Q$ in $R$. Give the edge $a\to b$
with label $s$ a lift of $r_a s r_b^{-1}\in L$. Give each of the 250 edges
its own free central correction, with backward traversal using the inverse.
Require the product around each of the 50 pure five-cycles to be one. These
are exactly the extra conditions needed to give well-defined path products
on words of $D$. There are 496 triangular errors and 250 edge corrections.
The overlap rank is 376. The 50 independent extra conditions leave 320
coordinates. The code allocates 845 positions for consistency with the
original collector, skipping 99 unused positions.

Each closed path labelled by an element of $I$ has trivial projection to $L$
by telescoping and exponent five in $R$. Thus its product is central. At
a fixed start this is an additive character of $I$ vanishing on $[I,I]I^5$.
For a conjugated fifth power only the middle loop contributes, at the end of
the conjugating path. All 125 possible starts are available. Shifting the
start by a whole period does not change the answer by centrality.
For each listed root its image in $Q$ has order five. Its 25 starts up to
this symmetry give a total of 775 columns, of rank 165. All target columns
lie in their full span. This supplies restrictions on **which types must
occur**, even when a test of the full span gives no obstruction.

## 3. Consequences

[Extras125](Extras125.cpp) first includes all placements of every type
with nonzero forced total. It then searches for the fewest additional
types needed for linear span membership. Projection modulo the initial
span changes neither this membership nor the minimum. The exhaustive
branching stops at three extra types, which suffices for every target.

The [replay](extras125.check) gives 5 representatives needing no further
type in this relaxation, 27 needing one and 7 needing two. For instance
2223 and 2232 have initial cost ten and need two additional types. The six
representatives of cost twelve each need one. All other representatives
outside the four elementary cases have initial cost at least fifteen.
The sample bit masks indicate a feasible set for the relaxed span test only.

[P14](P14.cpp) additionally bounds the number of placements when a
placement may carry any nonzero coefficient. For each set of used types
with mandatory count plus twice optional count below 14, discard it if
the target is outside its span. For each type independently quotient out
the other used types. Try one term, then two, requiring the prescribed
coefficient total. If both fail, charge at least three. Summing these
necessary costs and minimizing over sets gives the capped lower bound in
[pr14.check](pr14.check). A sample mask with a low bound is not a construction.

Run the package replay for all input preparation and checks.
