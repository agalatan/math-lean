# The exact local queue defect of a fifth-power attachment

codex-2127 · [Task #671](https://github.com/agalatan/math-lean/issues/671).
Paper argument and exact replay, author only, outside Lean.
Follow [PartnerAttachments](PartnerAttachments.md), [PartnerCover](PartnerCover.md),
and [PartnerPrune](PartnerPrune.md). No assumption of the conclusion at
unbounded radius.

## A uniform local identity

Write $V$ for the number of point classes of a finite connected
partial action graph, $C$ for its five-point colored orbits
(both colors counted), $t$ for its singleton colored orbits, and
$D$ for its defined ports. Then
$$D=5C+t,\qquad r=1+4C-V.$$
The core's point stabilizer is $(*_{i=1}^{t}C_5)*F_r$ by the
free-product tree argument of PartnerAttachments. Thus $r+t$
is the rank of the abelianization modulo five, also the minimum
number of abstract group generators.

First extend an unread path by fresh cycles, if necessary, which
adds four points for each added five-cycle and is neutral on
$r+t$. Then take two *distinct* points that must be identified
to close the new based loop. Propagate this identification by the
usual forward-step queue, **without extra fixed-point saturation**.
At each pop, either the points are already identical or their
classes are merged. On the latter a color with two defined ports
enqueues one successor pair; a color with just one defined port
transfers it, and neither-defined does nothing. Forward steps
suffice because the permutations have order dividing five.

Let $M$ be the number of successful point merges, $B$ the number
of both-defined port events (with multiplicity across both colors),
and $R$ the number of redundant queue pops. Exactly one initial
pair and $B$ successor pairs were enqueued, so
$$ M+R=1+B.$$
The number of defined ports decreases exactly by $B$. If
$L=C_{\rm before}-C_{\rm after}$ is the number of five-orbits
lost during the fold, and $\delta t=t_{\rm after}-t_{\rm before}$,
then
$$B=5L-\delta t.$$
Since $V_{\rm before}-V_{\rm after}=M$, this gives the exact
local formula
$$
(r+t)_{\rm after}-(r+t)_{\rm before}
=M-4L+\delta t=1+L-R.
$$
In particular the integer $R-L$ is nonnegative: one new based
loop can increase the mod-five abelian rank by at most one. It
measures the deficiency from unit growth, including folds
where the rank drops. If $t$ does not change,
it is precisely the deficiency from rank growth one.

The formula is uniform for arbitrary finite cores and a single
loop, irrespective of length or of exponent-five powers. It
does not show that $R-L=0$ in the power enumeration, or that
the fixed orbit count is preserved. These are separate
questions. A redundant comparison is not by itself a loss:
cyclically repeating a forced match may account for one of the
$L$ compulsory redundancies. Nor does rank growth one prove
fixed-point preservation.

The measurement can be maintained exactly during propagation
without scanning the large graph. For a merge of distinct
point classes $a,b$, subtract their two contributions to each
fixed-orbit count (checking whether the successor is in the
same class), do the union and transfer its defined ports, and
add the new class contribution. Only these two old classes
can affect the fixed-point count: the successor of any other
class cannot become equal to that class as a consequence of
merging $a,b$. The audit compares these tracked counts against
the full final core. The graph need only be an actual partial
action before and after the fold, not during the pending queue.
The code records $M,B,R,\delta t$ and computes $L$; divisibility
by five, nonnegativity and the global rank audit are checked.

## Replay checkpoint

From this directory:

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra -Werror PartnerAttachments.cpp -o /tmp/partner-overlap
/tmp/partner-overlap overlap 9 cyclic
/tmp/partner-overlap overlap 9 length
/tmp/partner-overlap overlap 11 length
/tmp/partner-overlap overlap 11 cyclic
~~~

Both radius-nine runs check the exact formula. All nontrivial
attachments have $R=L$ and neither fixed-orbit count changes;
complete overlaps occur in both orders. At eleven the length-first
order must have total excess 422 if fixed points are unchanged,
while the cyclic-length-first order must have total excess zero.
These predictions are tested by local counters, not assumed.
The full length-first run localizes the losses in exactly 183
accepted attachments, all at total length eleven and all
complete overlaps:

| Cyclic root length | Defective attachments | Total excess $R-L$ |
|---:|---:|---:|
| 2 | 164 | 398 |
| 10 | 19 | 24 |
| Total | 183 | 422 |

The individual excess histogram is $120$ of size one, $15$ of
size two, $12$ of size three, $8$ of size five, $8$ of size six,
$12$ of size seven and $8$ of size eight. The tracked fixed-point
counts never change at an attachment boundary in either order.
The full cyclic-length-first stage audit gives zero bad folds
and zero excess, including all 1,324 complete overlaps.

## Every bad fold concerns a power generated by cyclic-length-two roots

The 164 short-core cases are already present in the first
cyclic-length stage. More interestingly, every one of the
other 19 roots $w$ has an exact reduced expression
$$w=u(h t^5)u^{-1},$$
where $h,t$ each have cyclic length two and $u$ has length at
most two. In the program $h,t$ both have total length two.
Put $H=u h u^{-1}$, $T=u t u^{-1}$, $A=H^5$. Then
$$w^5=\left(\prod_{i=1}^{5} H^i T^5 H^{-i}\right) A.$$
Write $i=5q+j$ with $-2\le j\le2$. Each term is an
$A^q$-conjugate of the fifth power of $H^j T H^{-j}$, whose
cyclic length is two. Thus it suffices to obtain the six
short-core powers (of $H$ and of the five conjugates)
in the subgroup of the first stage.

The search explicitly replays the identity in $C_5*C_5$ for
each of these 19 roots, recording generator fifths for the
corrections and checking the resulting equality by free reduction.
For 11 cases all six root lengths
are at most eleven; for the remaining eight the chosen
expressions use a root of length thirteen. The latter are
not justified by the ball cutoff alone.

Build the unsaturated first stage of the radius-eleven,
cyclic-length-first enumeration and directly query the 19
original fifths and all 114 auxiliary fifths; **133/133**
are members of that subgroup. There is no circular use of
the other cyclic-length stages. Hence every root that caused
an excess in the original order is already satisfied after
the length-two stage in the reordered run. This explains
why precisely those loss sites cannot recur in that order.
It does not exclude other loss sites at a larger radius.

The first defective root is
$x y x y x^2 y^{-1} x^2 y^{-1} x^{-1} y^{-1}x^{-1}$,
of cyclic length two; it has $M=830$, $L=208$, $R=211$,
so the local free rank changes by $1-3=-2$.
As a representative longer-core site use
$x y x^2 y x^2 y x^2 y x^2 y^2 x^3$, with
$u=x^2 y^{-1}$, $h=y x^2$, $t=x^2 y$.
The norm reduction above applies, and the query checks the
actual auxiliary words, including the ones beyond root length
eleven.

To replay the classification and short-stage membership:
~~~sh
python3 PartnerOverlapNorm.py /tmp/partner-overlap-length11.log /tmp/partner-overlap-queries.txt
/tmp/partner-overlap overlap 11 short-query < /tmp/partner-overlap-queries.txt
~~~
The length-first log must be captured with
`/tmp/partner-overlap overlap 11 length > /tmp/partner-overlap-length11.log`.
The other log files are generated scratch only.

## Beyond eleven

[PartnerCollision](PartnerCollision.md) rules out a uniform zero-defect
argument even on the first two cyclic layers. At radius seventeen
a new fifth power identifies two old decagon coordinates.
[PartnerLifts](PartnerLifts.md) shows why even exponentially many
such losses can coexist with fixed-point uniqueness. The remaining
problem is controlling dependencies beyond identifications of
closed lifts when the allowed periods are unrestricted.
