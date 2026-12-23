# Padded primitive classes with the power cover

This is a paper implication from the local tables. The attached ConeCheck.py
checks elementary arithmetic, independently of the numerical search. The separate [angle replay](../CheckAngles.py) verifies the
angle and run tables.

## Hypotheses

In D = C₅ * C₅ use S129's power cover C for H and its decagons, with
twenty-gons from the four S147 families 1114, 1124, 1242, 2223. Call
C and these short periodic components **small**. There are ten short
primitive classes, hence fifty omitted ones. Assume the following inputs.

* S129's small arc inequalities and its cubic and opposite-corner tests,
  with CC end bound 10, core-periodic bound 16, periodic-periodic bound
  18. Every reduced open core path costs ≥ −11.9 and every cyclically
  reduced circuit has mean ≥ 0.4. Use the S123 girth ≥ 150 upstairs.
* For every run of n edges on a large path (defined below) facing only
  small corners, with just one large corner at each internal vertex,
  the budget of the internal vertices after paying the small-small
  ends, **minus the weights on the facing small sides**, is ≥ n/8 − 29.
  Include the case of no defects. Read the path in its chosen positive
  direction, reversing and interchanging the sides if necessary.
  The test must include a run starting or stopping in any phase, including
  adjacent to a defect. The terminal deficit of 29 includes both ends.

## Construction and cuts

For each of the 32 omitted classes with a ≠ c and b ≠ d choose **one** oriented representative
r = x^a y^b x^c y^d. Choose α,β in 1,…,4 with a+α and d+β nonzero
modulo five, using choices allowed by the run test. Spell each word of D
positively in x^α,y^β, possible since each generates the corresponding
factor. Use generator fifth powers to extend each spelling to k ≥ 400
letters. For each spelling z₁…zₖ impose at every sufficiently late stage s

    (z₁ r^n₁ z₂ r^n₂ … zₖ r^nₖ)^5 = 1,

with positive nⱼ divisible by 5s!, globally distinct over all stages,
roots and positions, and in [M,2M] for one M ≥ 100000 per root. Interleave
the countably many requests, choosing fresh disjoint scales. Call these
cycles **large**, weighting each padded edge by 1/(100M). Treat the
fifty test axes separately as in [the main proof](../Ten.md).
Also impose H^5 and all short laws as above. Every relation holds in
ordinary B. If any one padded period r has finite order in an image then the
padded powers for that r eventually give every ordinary fifth power in
the image. In particular imposing r^(5m)=1 gives exactly B for any m>0.

In the positive turn sequence each separator changes a single turn of
the four-periodic background. The x separator changes the subsequent
a to a+α and the y separator the preceding d to d+β. There is no
cancellation. At the start of block j the changed position has offset
δⱼ=0 or −1 respectively. Consecutive changes are separated by

    4nⱼ + δ_(j+1) − δⱼ.

Hence changes are at least 399 turns apart. An arc of 13 or more edges
gives 12 successive common internal turns. Partition these into three
blocks of four. Each reading has at most one defect in the twelve, so
some block is clean on both sides. Four matching clean turns determine
the entire common background. At a fixed starting color the possibilities
are a tuple, its two-step shift, its reverse inverse starting at that
color, and the two-step shift of the latter. They are distinct since
the tuple is primitive and a reflected match forces a nonzero residue
equal to its negative. Thus the class, orientation and phase agree.
In particular one need not recognize a change by its value in isolation.

In a shared path of more than 16M+10 edges, measured on a padded side,
there are two consecutive internal changes, since the maximum gap is
8M+1. Relative to the recovered background the defects on both sides
coincide exactly. This excludes a test line opposite that side. With
another padded side the common gap determines nⱼ by rounding to the
nearest multiple of four. Global uniqueness now fixes the root and the
position up to translation by the whole padded root. This is alignment,
since equality of the initial edge label fixes the abelian translate.
The same reasoning on the doubly infinite reading excludes any shorter
period or orientation reversal of a padded root. It also works if a
different allowed representative of the class is chosen for each
whole padded root, provided the run tests cover each choice.

Use S126 §3's minimal map in S129's form, allowing a distinguished
reduced path with distinct endpoints on **any** component. At a bridge
the far excursion closes in its incident component by minimality,
including on the short polygons. Thus in an aligned bridge the lifted
edge really agrees. For different faces a label-preserving isomorphism
suffices for erasing an aligned edge. The preceding argument bounds all
unaligned large-large arcs with a padded side. An arc on two test lines
costs zero.

## Budget

At each unmarked vertex use 30(degree−2). With no large corner, the
cubic and opposite-corner checks apply. At degree four with adjacent
core corners the CC end costs at most 10, its two neighbors at most 16
each and the remaining end at most 18, exactly 60 in total. Degree at
least five follows from the cap 18.

Pay 1/2 per end of each large-large arc. Its total cost is at most
2(16M+10)/(100M) ≤ 0.322 using the bound separately on each side.
Split a run on a large face at every vertex with two or more large
corners, and at the marked vertex even if it has just one large corner.
Pay 29/2 at each large-small end there. This covers the run deficit
and leaves n/8, enough for the large side. A closed run with no break
has zero deficit by repetition. Other vertices with one large corner
are internal to such runs.

For l ≥ 2 large and k small corners with r cyclic blocks of small
corners (r=0 for k=0), the unspent amount is at least

    30(l+k−2) − 18(k−r) − (l−r)/2 − 29r
        = 29.5l + 1.5r − 60 + 12(k−r).

For l=2 and degree at least three, r≥1 so this is at least 0.5.
For l≥3 it is positive as well. At a marked vertex charge each end
as above with **no** turn condition. The maximum is 18 per end,
including the 14.5 for run ends. The excess at any degree d≥1 is
at most 60−12d ≤ 48. This treats a possible leaf at the cut.

Each ordinary face costs at least 60. A padded fifth alone costs at
least 20Mk/(100M) ≥ 80. The distinguished path costs at least −11.9.
For F faces including this path Euler would give

    60(F−1) − 11.9 ≤ total cost ≤ 60F − 120 + 48,

impossible by 0.1. Thus the full path assertion holds. S123 yields the
embedding H/H^5, exact order five for each periodic relator root and
the embedding of the indexed graphs. The test lines require the separate
exterior calculation in the main proof.

## S131 cones

Index by H and the cyclic groups of the short and padded roots once
per type, then by left cosets of their images. Never cone off a test
axis. The path assertion proves that each indexed graph embeds in the
kernel quotient of the Bass–Serre tree. The exclusions for equal core
edges and short phases are S131's. For padded graphs a recovered root
and position identify a tree edge up to a power of that root. If
translated occurrences give the same actual edge in the quotient,
their translating elements therefore differ by right multiplication
by an element of that cyclic image. Thus different indexed graphs
cannot be aligned. Normal generation follows from the definition of
the presentation.

Use S131 §2's planar pairing for an alleged nonzero homology kernel.
The dual sphere has unaligned overlaps, all faces ordinary. Suppress
valence two except for one retained vertex if the map is a cycle.
In that case treat the retained vertex as a cut for all large runs.
It needs at most 36 extra by the cap 18. Euler yields

    60F ≤ total cost ≤ 60F − 120 + 36,

again impossible. The free positive-cell action and fixed-vertex
proof of S131 §3 now apply unchanged. Distinct vertices have disjoint
stabilizers away from one, in particular H/H^5 is malnormal. Moreover
t=yxy²Xy is conjugate to the short root 1242, so every conjugate of
t fixes a short apex and is excluded from H/H^5. This includes exclusion
from the level-three subgroup inside H. This argument makes no claim
that exclusion persists after filling a test axis in ordinary B.
