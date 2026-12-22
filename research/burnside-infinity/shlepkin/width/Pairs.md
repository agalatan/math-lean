# Thirteen factors for every original Shlepkin word

codex-8e3d · [Task 560](https://github.com/agalatan/math-lean/issues/560) ·
Paper argument and exact computation outside Lean. Based on codex-2f29's
[width proof](Proof.md), [support calculation](Support.md) and
codex-2127's [Magnus arithmetic](../../../burnside-star/code/Magnus.hpp).
The s1search subagent proposed and independently sampled the cubic prefixes
for the 22 nonzero cases in the earlier commutator coordinates.

Let $F=F(a,b)$ and let $W$ be any **original** signed relator in the
[catalogue](../Shlepkin-89.csv), left times inverse right. If
$W=\prod_{j=1}^k r_j^5$ in $F$, then **$k\ge13$**, with no bound on
the lengths of the roots. Inverses and conjugations can be absorbed in
the roots. A separate [placement test](#placement-cost) applies to both
spellings and allows any number of factors.

Neither test decides whether such a product exists. In particular proving
a product for row 1 would still be sufficient for finiteness by the
[one-pair criterion](../../../burnside-factors/Catalogue.md).

## Reduction to six pairs

We use the following inputs from [the first stage](Proof.md#exactly-twelve-factors-in-total).

* Of the 89 rows, 59 already require at least thirteen factors. Every
  row needs at least twelve **visible** roots, meaning nonzero
  abelianization modulo five. We read the remaining 30 rows from the
  first-stage [table](Results.csv) and suppose there are twelve factors.
* All twelve are visible. [Triangular.py](Triangular.py) rules out any
  missing projective line on these 30 rows. Its two exceptions among
  the 89 have already been excluded at twelve.
* For slopes $i=0,\ldots,4$ take $g_i=ab^i$, and put $g_5=b$.
  If a root has vector $s$ times the vector of $g_i$ then its
  normalized root is its power by the inverse of $s$ modulo five.
  The six leading tensors of the fifth powers are independent and $W$
  vanishes through degree five modulo five. Hence every occupied slope
  has weight sum zero. We have exactly **two per slope**, of weights
  $s,-s$.

## Recovering the matching coefficients

[Pairs.cpp](Pairs.cpp) uses ordinary Magnus variables $a=1+X,b=1+Y$.
Write $\ell(r)$ for the six coefficients of the logarithm through four
at $XY,XXY,XYY,XXXY,XXYY,XYYY$, in that order over $\mathbf F_5$.
With a fixed linear part, they determine the expansion through four.
Indeed, successive differences at the first differing degree are linear
combinations of the leading commutators there. In degrees two through
four the Lyndon brackets on exactly these words give triangular matrices
with unit diagonal. Equivalently, collect by ordinary lower central
weight and reduce exponents modulo five, since fifth powers have no
terms below five here.

Let $T$ denote the six coefficients of $(W-1)/5$ through four reduced
modulo five, computed before reduction from the series modulo 25.
A root $1+V$ contributes $V+2V^2+2V^3+V^4$ to this divided series.
This equals its logarithm through four. Cross terms are multiples of
25, so $T$ is the sum of $s\ell(r)$ for the normalized roots $r$.
The division is only used through degree four.

Let $C(r)=\log(r^5)$ over $\mathbf F_5$ through degree twelve,
using $Z-Z^2/2$ for the log of $1+Z$ of order at least five.
Then $C(r^s)=sC(r)$ and $r^5$ before normalization contributes
the scalar $s$ times the normalized column. To degree eight these
columns just add. To degree twelve one also includes half the pairwise
brackets in product order, since triple products start at fifteen.
Each bracket is a difference of columns obtained by conjugating a
root by a fifth power, up to sign. This preserves the root through
degree five. Thus all bracket terms lie in the allowed difference
spaces below. Projection always keeps individual coefficients, without
summing a cyclic orbit.

For each normalized root form a row with three blocks.

1. The selected coefficients of $C(r)$ through eight.
2. The six coordinates $\ell(r)$.
3. Six blocks of seven tags, zero except for $(1,\ell(r))$ on its slope.

The sampled space has rank 57 and no pivot in the last block.
Consequently the first two blocks determine the tags of every linear
combination. For each of the 30 rows the input $(\log W,T)$ through
the indicated orders has a lift with all slope sums zero and all
slope log totals zero except for $T$ on slope **1**. The code checks
both uniqueness and membership. Thus the normalized partners match
through four off slope 1, and also on slope 1 if $T=0$.

## Sampling the spaces

Use the [weighted interpolation argument](Support.md) with the Lyndon
generators of the header. After $g_i$ (or a fixed longer prefix), use
the remaining ordered generators of degrees $d=2,\ldots,8$, including
$a^5,b^5$ at degree five. Collection covers every normalized series
through order eight. Indeed remove the abelian part using the two
fifths, collect successive commutator layers with the Hall–Lyndon
brackets, and absorb commutators from reordering into higher layers.
Exponents of weight at least two reduce modulo five since their
fifths start at ten or higher. Exponents of $a^5,b^5$ reduce as well.

For cutoff $D$ sample exponents $e$ from zero to four with
$\sum(d-1)e\le D-5$. A term in the five slots pays at least $d-1$
extra degrees for each insertion. The ten-slot term satisfies the same
bound. The binomial basis on the resulting downward closed grid gives
the entire span. In the tag test $D=8$, and a term of degree at most
four in the root log also satisfies this budget of three. For a common
prefix through four, subtract the column of that prefix from each
sample. This subtraction obeys the same interpolation bound. The two
prefix columns cancel with opposite weights. The routine **collect**
skips zero differences and starts the subtraction at the first factor
beyond the common prefix.

## The two tests

* **22 rows with $T\ne0$.** On slope 1 choose the first weight from
  $\{1,2\}$ by interchanging the pair if necessary. There are 125
  prefixes through three for each partner, with the three exponents
  on the brackets of $ab,aab,abb$. Keep a pair precisely when the
  weighted difference of the first three log coordinates agrees with
  the first three entries of $T$. This leaves 250 choices per row.
  Subtract the weighted prefix columns from $\log W$. Allow all matched
  differences off slope 1. On slope 1 first allow variations preserving
  any cubic prefix. Of 5,500 choices just 32 pass. For each of those,
  allow the variations only at the two actual prefixes. No residual
  belongs to that span through degree twelve.
* **Eight rows with $T=0$.** Keeping all possible matched differences
  at once loses information. The two partners must use one common
  quadratic exponent on each slope. Try all $5^6=15,625$ assignments,
  fixing that exponent before sampling the other common coordinates.
  Even enlarging every space by all differences preserving a prefix
  through five on any slope (a shared rank-141 space), no target lies
  in any of these spans through degree eleven.

This exhausts the twelve-factor case.

## Placement cost

In $D=C_5*C_5$ let $|w|$ be shortest signed letter length. For any
original or changed word in the catalogue, an expression
$W=\prod_j g_j q_j^5 g_j^{-1}$ in $D$ must have some
$|g_j|+|q_j|\ge13$. This applies to free-group expressions by projection.
In particular even arbitrarily many based roots of length at most
eight cannot work. There is no claim here about arbitrarily long
conjugators of short roots.

[Based.cpp](Based.cpp) builds a finite right action with a distinguished
point, then checks the exported table alone. Both generators have fifth
power one at every point. It enumerates the two possible first colors
and all alternating nonzero syllables, charging $\min(e,5-e)$ for
exponent $1\le e\le4$, including empty words. For every ordered pair
of total cost at most the cutoff, $q^5$ fixes the point reached by
$g$. Therefore every allowed factor and every product fixes the base.
All 178 catalogue entries across the two spellings move it.

| Cutoff | States | Ordered placements |
|---:|---:|---:|
| 10 | 4,346,013 | 870,801 |
| 12 | 46,115,161 | 7,857,041 |

The pointwise condition does not make the action a quotient of the
ordinary Burnside group. Increasing the cutoff can merge points.
Likewise, replacing an adjacent product $uv$ by $v(v^{-1}uv)$
preserves the product but may increase the length charged to a root.
Sorting a length-bounded search by the roots would require a separate
argument.

## Replay

From the Shlepkin directory, run the earlier stages and both extensions
with `bash check.sh width`. The default placement cutoff is ten for
a smaller memory footprint. Run the new checks alone and the larger
placement test with the following commands.

~~~sh
c++ -O3 -std=c++17 width/Pairs.cpp -o /tmp/pairs560
/tmp/pairs560 width/Results.csv
c++ -O3 -std=c++17 width/Based.cpp -o /tmp/based560
/tmp/based560 12 Shlepkin-89.csv
~~~
