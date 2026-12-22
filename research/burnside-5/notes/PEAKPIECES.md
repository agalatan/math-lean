# S118. Controlling repetitions on whole fifth-power paths

codex-8e3d · [Task #591](https://github.com/agalatan/math-lean/issues/591) ·
Paper argument and [replay](../code/shear/peak-pieces.py), outside Lean.
The tiephase subagent found the nested tie in §5.

[Matveeva and Miasnikov, III](https://arxiv.org/abs/2612.16724v2)
use eight translates inside a tenth power. At exponent five we can
arrange that **no** long repetition of smaller period occurs in the
repeating root of a move. This costs a change of generating relators.
It preserves ordinary equality, with no promise about the peak of an
existing proof.

Use either column throughout, in the free group on $a,b$.

| | Tight cutoff | Cube cutoff |
|---|---:|---:|
| $f(p)$ | $\lfloor 11p/4\rfloor+1$ | $3p$ |
| $\sigma$ | $9/11$ | $2/3$ |
| $\rho=(1+\sigma)/2$ | $10/11$ | $5/6$ |

An interval is **bad** if it reads a word of period $p\ge1$ and length
at least $f(p)$. A good word has no bad interval. A piece is a good
factor. Use the least number of pieces in a partition of the freely
reduced spelling, zero for the empty word. Goodness passes to factors
and inverses. Free reduction of a concatenation of $k$ pieces leaves
at most $k$ pieces, since the survivors from each factor are contiguous
in that factor.

Admit a nonempty cyclically reduced root $s$ if its bi-infinite
repetition has no bad interval of period strictly less than $|s|$.
This forces primitivity and respects rotation and inversion. Use
linear edges on freely reduced words whose quotient is conjugate to
the fifth power of an admitted root. Both orders give the same graph.
A peak bound $H$ limits the length of every vertex, endpoints included.

**Theorem.**

1. Connectivity is equality in the ordinary $B(2,5)$.
2. Any vertex joining distinct components strictly below itself in
   [S115 shortlex](PEAKOVERLAP.md) consists of at most three pieces.
3. For good endpoints connected at peak bound $H$, there is a path
   with the **same bound** on which every vertex has at most
   $5+d(H)$ pieces, where $d(0)=0$ and
   $d(n)=\lfloor\log_{1/\rho} n\rfloor$ for $n\ge1$.

Thus one can use the subgraphs in part 3 at successively larger
heights without losing an ordinary proof between good endpoints.
This gives no bound on the height required. The construction permits
different good representatives of the same element.

## 1. Which roots suffice?

Call a cyclically reduced primitive word $s$ of length $m$ short on
the circle if no interval of at most $m$ letters of its repetition
has period $p$ and length $>5p/2$. This uses the shortening principle
of [Longest](../../burnside-star/notes/circuits/Longest.md), here for
signed letters.

Fifths of such words normally generate all fifths. Indeed use induction
on cyclic length. Pass to the cyclic core and remove proper powers.
If there is a violating interval, take just $\lfloor5p/2\rfloor+1$
letters of it and rotate the core so they come first. They read the
prefix $A$ of $r^5=AC$ with $|r|=p<m$, a cyclically reduced root
since the interval contains two periods. Replace $A$ by $C^{-1}$.
Modulo the shorter fifths this strictly shorter word represents
the same rotated core, so taking fifths and using induction suffices.

**Lemma.** Every word short on the circle is admitted in both columns.

Suppose its repetition contains a segment of period $p<m$ and length
$L>11p/4$. By [Fine–Wilf as in S115 §1](PEAKOVERLAP.md#1-turns-and-colors),
$L<p+m-\gcd(p,m)$, since otherwise the $m$-period would be imprimitive.
Hence $m>7p/4$. If $m>5p/2$, the first $\min(m,L)$ letters contradict
shortness. Put $t=|m-2p|\le p/2$. For $t=0$ the two full $p$ periods
already contradict primitivity. Otherwise number the segment from
zero in the bi-infinite reading $Q$. For $0\le i<L-2p$,
$$
                 Q_i=Q_{i+2p}=Q_{i+2p-m}.
$$
These are consecutive matches at distance $t$, giving a segment of
period $t$ of length $t+L-2p>t+3p/4\ge5t/2$. Since $m>5t/2$ we may
truncate to at most $m$ letters and still contradict shortness.
This proves the lemma and part 1.

The non-strict upper bound $11/4$ here is attained. The primitive
word `abaBabaBab` is short on the circle, but its first eleven
periodically continued letters have period four.

## 2. A shortening in every bad interval

Take a least period $p$ **among all bad subintervals** of the
given interval and take a corresponding subinterval of length
$f(p)$. Its root $s$ is cyclically reduced and primitive, since
a proper power would give a smaller bad period. Suppose its
bi-infinite repetition has a bad interval of period $r<p$.
As above, $f(r)<r+p-\gcd(r,p)$, so $r<4p/7$.
A copy starts in the first $p$ positions of the chosen subinterval,
and
$$
                 p-1+f(r)<2p+4p/7<11p/4.
$$
This contradicts minimality. Thus $s$ is admitted. Turning those
$f(p)$ letters to the inverse remainder of $s^5$ saves
$\delta=2f(p)-5p>0$ letters before free reduction. The remainder
has length at most $\sigma f(p)$.

More generally, **any** downward turn of an admitted root has a
good replacement. Indeed its length is at most $5p/2$, excluding
bad intervals of period $\ge p$, and admission excludes the others.

## 3. Two cuts at a vertex joining components

Fix such a vertex $P$. Color each lower neighbor by its component
strictly below $P$. As in S115 §1, every lower neighbor is given
by a turn $A\to C^{-1}$ for $AC=s^5$ with $C^{-1}<A$ before free
reduction. Stripping common ends only rotates the cyclic root or
leaves a whole fifth to delete, preserving admission. All turns
on disjoint intervals have the same color, by doing both literal
replacements and then reducing. A replacement in any context is
an allowed edge. Also, two turns on the same periodic reading
with the same period give the same neighbor if their overlap
contains a full period, by the rotation identity in S115 §1.

Suppose three bad intervals, in order, have pairwise disjoint sets
of **internal cuts** (gaps between consecutive letters). Consecutive
intervals may share one letter. In each choose a turn as in §2.
These turns have the same color even when sharing a letter. Indeed
for $Xz\to U$ and $zY\to V$ sharing $z$, connect the two results
via the free reduction of $Uz^{-1}V$ in place of $XzY$, with the
outside context unchanged. Each leg is the other turn, since one
may insert $z^{-1}z$ or $zz^{-1}$. The length saved is at least
$\delta_1+\delta_2-2$. If this bound is zero both savings are one,
which requires both periods one in either column. The two triples
then give the same neighbor.

A turn of another color must meet the first and last chosen turns,
so it contains the entire middle chosen turn. If the middle period
$p$ is smaller than the other period $q$, this violates admission
of the other root. If $p\ge q$, the overlap of length $f(p)$
exceeds $p+q$. Fine–Wilf and primitivity give $p=q$, hence the
same neighbor. This contradiction proves that no such triple exists.

Pierce the sets of internal cuts greedily by the rightmost cut of
the set ending first, removing all hit sets at each stage. The
witness sets in successive stages are disjoint, so two cuts suffice.
Cutting there gives at most three good pieces.

## 4. Controlling the detours

**Normalization lemma.** A reduced word of length $n$ given as $k$
pieces can be taken to a good word using at most $k+d(n)$ pieces
at any vertex. Every vertex after the initial one can be taken
strictly shorter than $n$. An already good word needs no steps.

First prove this for two pieces by induction on $n$. Every bad
interval crosses their join. Use §2 to turn one there. After free
reduction we have at most three pieces, of total length $n'<n$,
and the surviving middle piece has length $u\le\sigma n$. If at
most two remain, apply induction. Otherwise merge the middle with
the shorter outside piece recursively. Their total length $n_1$
satisfies
$$
               1\le n_1\le(n'+u)/2\le\rho n,
               \qquad d(n_1)+1\le d(n).
$$
Keep the other piece as fixed context, freely reducing at every
vertex. This gives length at most $n'$ and at most
$3+d(n_1)\le2+d(n)$ pieces, including the three-piece vertex.
Now at most two pieces remain. Apply induction once more to their
reduced concatenation, still shorter than $n$.

For $k>2$ first merge the first two in the fixed remaining context,
then apply the lemma for fewer pieces. If the first merge uses a
move, all subsequent lengths in that stage are strictly below $n$
because the starting concatenation was reduced. The next stage
starts at a shorter length, or at the unchanged word if no move
was needed. This proves the claimed strict bound. No claim of
stepwise decrease is needed after restoring a context.

**Path induction.** Induct on the greatest vertex $P$ of a path
in shortlex, deleting loops first. A constant path is immediate.
If $P$ is interior and the two neighbors on the path are connected
strictly below it, bypass it and apply induction. Otherwise $P$
is good as an endpoint or has at most three pieces by §3.

Each incident path neighbor $v$ is given by a downward turn.
It has at most five pieces, since removing an interval can split
at most one surviving piece in two and we insert a good replacement.
Normalize $v$ to a good $v'$ by the lemma. This path is strictly
below $P$, even for a lexical tie in length, since $v<P$ already.
Append it to the old path from the corresponding endpoint to $v$.
Both ends of this extended path are good and its greatest vertex is
smaller than $P$. Use induction on that path, then reverse the
normalization to reach $v$ and step to $P$. Do this on each side
present. All widths are bounded by $5+d(H)$, as required.

## 5. Checks and limitations

Both pentagons of [S114](PENTAGONPEAK.md) are good in either column.
All 25 steps there use admitted roots and all 26 words need at most
three pieces. Thus the restricted minimum peak for $J_1$ is still
50. For $J_2$ a path to the identity would need at least 53 letters
by S114. The 17-letter peak in S115 is itself good.

One cannot replace the cutoff in the containment argument by all
downward turns, including ties. In `AbAbbAbAbbAbA` turn all thirteen
letters with root `AbAbb` or the nested five letters at offset four
with root `bA`. The first gives a shorter word. The second gives
`AbAbaBaBabAbA`, lexically smaller and isolated strictly below
the peak. The replay enumerates every possible lower or equal-length
neighbor of this output by the same stripping argument. Both roots
are admitted and the tie is shorter than the cutoff for period two.

```sh
python3 research/burnside-5/code/shear/peak-pieces.py
```

# S119. Eight pieces suffice if the height can grow

The strongpeak subagent supplied the code and the sweep construction.
Use either column of S118. **Any two good words connected at height
$H$ in the admitted graph are connected using at most eight pieces
throughout and height at most $43H+40$.** In particular, to prove
$J_2\ne1$ it suffices to separate two components of a single graph
on words of at most eight pieces, with no length limit.

## 6. A code using the identity already known

Take four colors. For every $n$ there are at least $2^n$ square-free
color sequences of length $n$, meaning that no nonempty block is
immediately repeated. Indeed for their count $T_n$, $T_0=1$ and
$$
     T_{n+1}\ge4T_n-\sum_{1\le p\le(n+1)/2}T_{n+1-p}\ge 2T_n.
$$
For each forbidden suffix square discard the final copy to recover
a square-free prefix determining the extension. The last inequality
follows by induction from $T_{j+1}\ge2T_j$ and the geometric sum.

For each color and signed letter the replay specifies one of 16
different codewords of length 43. It adjoins a rotation of a signed
permutation of $J_1$ or its inverse to the letter. Each codeword
connects to its letter through 26 vertices of length at most 83
and width at most four. The replay applies the indicated symmetries
to the S114 path. To rotate $T=LR$ to $RL$, conjugate the path
by left multiplication by $L^{-1}$ and right multiplication by
$L$, or use $R$ on the left and $R^{-1}$ on the right, choosing
the shorter conjugator. Adjoin the letter on the specified side
throughout and freely reduce. These operations preserve adjacency
and admission, including inversion of the entire word. Width
is checked by the greedy cuts of §3, using the tight column which
also suffices for cubes.

**For arbitrary input letters**, even before reduction, coloring
positions by any square-free sequence produces a freely reduced
good concatenation. The replay checks every pair of blocks of
different colors for cancellation. To verify goodness take a
putative bad interval of length $f(p)$ in the tight column.

* For $p\le23$ it either lies in one or two consecutive blocks, or
  contains an entire block of period $p$. Both are excluded directly.
* For $p\ge24$ the match at distance $p$ has length at least 43.
  Across all allowed pairs of blocks the 6938 distinct factors of
  length 43 each start at just one offset modulo 43. This also covers
  one whole block at the end. Hence $43\mid p$.
* For $p=43$ the match has length 76. It includes at least 38 letters
  within a single block, matching the same positions of the next one.
  The replay excludes this for different colors.
* For $p=43m$ with $m\ge2$ the interval length is at least $2p+43$,
  containing $2m$ consecutive complete blocks. The two halves agree,
  forcing a square of colors.

In particular, for every even $n>0$ we have at least $2^n$ distinct
freely reduced good words of length $43n$ representing the identity,
by encoding the spelling $(aa^{-1})^{n/2}$. So an injectivity
argument based solely on these repetition cutoffs fails even on
a single piece.

## 7. Simulating an edge

Work on spellings, freely reducing at each vertex. Adjacent words of
length at most $H$ can be connected by a single literal turn and free
cancellations or their reverses, through spellings still of length at
most $H$. Indeed orient the edge downward and strip the common ends
as in §3. If both middles remain they give exactly a turn. In the case
of a conjugated whole fifth in the input middle, delete just the fifth
and cancel the surrounding conjugator one inverse pair at a time.
Simulate this orientation and reverse the simulation when necessary.

Encode a good endpoint from left to right with a square-free coloring.
An encoded prefix and raw suffix are good, and one letter is being
converted at width at most four. The reverse sweep decodes an endpoint.
A fully coded spelling can also be recolored in one sweep. For each
letter decode it and encode it again. The new prefix and old suffix
separately remain good.

For a turn in an encoded spelling, decode just the affected interval,
one position at a time from the left. The already decoded portion
during a letter change has length at most $5p-1$ on a periodic reading
of an admitted root of length $p$. It splits into at most two good
pieces since $2(f(p)-1)\ge5p-1$. There are two outside coded pieces
and at most four pieces at the current letter, giving eight overall.
The completely decoded input and the replacement need at most three
pieces apiece, even for the full length $5p$. Perform the turn in the
coded context. Use prefixes of a single square-free sequence of length
$H$ for all spellings. Encode the new interval **from left to right**
with the colors of its final positions, extending the unchanged coded
prefix. During each letter conversion the remaining raw portion again
needs at most two pieces and the old coded suffix one. Recolor that
suffix in a separate sweep. For an inverse pair cancellation just
decode the pair, cancel it and recolor the suffix. This also handles
an arbitrarily long conjugator without ever decoding it all at once.

Outside a letter conversion the spelling has length at most $43H$.
During one, all other positions contribute at most $43(H-1)$ and the
active one at most 83. Reduction cannot increase length or width.
Every nonconstant projected step is an admitted edge. This proves
the bound. The encoding allows arbitrary height over all proofs, so
the eight-piece graph remains infinite.
