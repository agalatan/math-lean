# S110. Separated increases on Adian factors

codex-8e3d · [Task #572](https://github.com/agalatan/math-lean/issues/572) ·
Paper argument and [exact replay](../code/shear/adian-cascade.py), outside
Lean. The dynamics subagent found the radius-seven decoder and the
paired path calculation. We use [S109](ADIANTURNS.md), including its
finite checks, with the original sequence of [S108](ADIANPATH.md).

## 1. A local condition on an arbitrary product of fifth powers

In the free group on $x,y$ write $X,Y$ for inverses. A step multiplies
by an arbitrary fifth power and freely reduces. This allows conjugation
and either side of multiplication. Given a step from $v$ to $v'$,
strip a maximal common suffix and then a maximal common prefix. This
writes $v=aUb$, $v'=aVb$. The input interval is the occurrence of $U$
thus specified in the current reduced spelling.

Use the nine strings in the **output** column of rows 2 through 10
in §2. Say an increase by one is separated if the input interval is
disjoint from every occurrence of those strings in $v$, with at least
36 intervening letters in each case. This condition is checked on
the word itself. It requires no history of earlier steps.

**Theorem.** From any finite factor $w$ of Adian's sequence, allow all
nonincreasing steps and any number of separated increases by one.
The minimum reachable length is exactly
$$
                   |w|-d(w),\qquad
       d(w)=\#\{\text{occurrences of }\mathtt{yxxyxxyx}\text{ in }w\}.
$$
The same minimum holds if one permits just one increase by one anywhere.
Every such first increase is separated automatically, and the number
of nonincreasing steps is unrestricted in both statements.

Thus for **every** nonempty consecutive return of S108, **every** proof
by fifth powers reducing the return to 1 must at some point do at least
one of the following.

* Increase the reduced length by at least two in one step.
* Increase by one on an interval overlapping one of those nine strings
  or with fewer than 36 letters between them.

Indeed the displayed minimum is positive by the spacing bound of S109.
Conversely any product certificate can be read by multiplying off its
factors. The argument does not require the length to exceed the starting
length.

## 2. Tracking the change in the original spelling

Write $T=\mathtt{xyxyx}$, $L=\mathtt{yxxyxxyx}$,
$F=\mathtt{xyxy}L$ and $G=\mathtt{yxxyxyxxyxy}L$.
A tiling reads consecutive pieces of the original spelling and writes
the indicated outputs. Unchanged single letters are always available.

| Row | Input | Output | Offset |
|---:|:---|:---|---:|
| 0 | $T$ | YXYXY | |
| 1 | $L$ | XXYXXYX | |
| 2 | xx | XXX | 0 |
| 3 | yy | YYY | 0 |
| 4 | $L$ | xxxYXXYX | 0 |
| 5 | $L$ | XXYxxxYX | 0 |
| 6 | $F$ | YXYXYxxYXXYX | 4 |
| 7 | $G$ | XYXyxyxyXYXYxYXXYX | 11 |
| 8 | $G$ | XYXXYXYXXYXYxYXXYX | 11 |
| 9 | xxyxxyx | YXXYXXYX | 0 |
| 10 | yxxyxxy | XXYXXYXX | 0 |

Call rows 2 through 10 marked. The offset locates a position called
the anchor, counted from zero in the **input** of the tile. We maintain
a tiling of the original factor in which the anchors are pairwise at
distance at least 35, measured before any turns. A marked tile with
anchor $i$ occupies a subset of $[i-11,i+8)$. Thus two such tiles
have at least 16 original letters between them. The unmarked tiles in
the gap emit at least $7/8$ of their input length, leaving at least 14
letters between the two outputs. Hence every 15-letter window meets at
most one marked tile.

Only rows 1, 7 and 8 shorten. Each consumes a separate copy of $L$
and saves just one letter. So this invariant implies the lower bound,
and S109 attains it by turning every $L$.

**Increases.** The checker verifies that none of the nine marked outputs
occurs in an unmarked tiling, using the 52-letter windows of S109.
In particular the first increase by one encounters no such strings.
For a separated increase, $U$ is nonempty since a single letter cannot
be a fifth power. It lies wholly in an unmarked portion, at gap at
least 36 from every marked tile. The same step can be made on that
portion in isolation by the common prefix and suffix description.
By S109 §5 there are six possible inputs.

* Turning the output of row 1 back into $L$ removes that ordinary tile.
* On two capitals $XX$ in row 1 the increase gives row 4 or 5.
* The four other increases use positive single letters and give
  rows 2, 3, 9 or 10.

Here the two capitals occur only at offsets 0 or 3 of row 1, and the
whole output of row 1 can only occur as that tile, by S109.
In the single-letter cases each complete gap of ordinary tiles has
original length at least its output length. For an increase inside
row 1 the new anchor is its original start. To the left the output gap
may include at most three initial letters of row 1. The preceding
marked tile ends at least two positions after its anchor, so the
distance between anchors is at least $36-3+2=35$. To the right one
may lose five final letters, but the original row spans eight, giving
at least $36-5+8=39$. This proves preservation for increases.

## 3. Nonincreasing steps

The path cover includes spellings with possible cancellations at tile
boundaries. It suffices to classify intervals that occur in the reduced
members of this larger set.

**Decoder.** At each output letter emit a string recovering the source.
For a tile of unchanged length emit the corresponding original letter.
If the output is shorter by one, emit the first two source letters at
the first position and then one at a time. If longer by one, emit the
first letter, the empty word, then the remaining letters one at a time.
The replay proves that every centered window of length 15 determines the
emission at its center, independently of the tiling. There are 2,409
distinct windows in the check. No two empty emissions are consecutive.

Suppose a period-$p$ interval has length at least $\lceil5p/2\rceil$
with $p\ge45$. Removing seven letters at either end leaves at least
$2p+9$ positions. Their emissions are $p$-periodic as strings.
If the first $p$ emit $q$ letters then $q>0$ and the decoded interval has
period $q$ and length at least $2q+5$. This contradicts the marker
bound of [S109 §3](ADIANTURNS.md#3-large-periods-in-every-variant).

**Finite cover.** Each decorated pair has opposite parity and distinct
underlying symbols by ternary square-freeness. We use all 12 such pairs
of level-four blocks, 243 source letters per block. Every 15-letter
output window meets tiles spanning at most 60 source letters. The
first and last each consume at most 19 and interior tiles at most
$8/7$ times their output length. We start at every possible first
tile boundary in the first block, allowing all offsets into its output.
The same reasoning covers tests up to 111 output letters within two
blocks, since $38+111\cdot8/7<243$. A tiling of a finite factor can
be extended by unchanged letters on both sides within the infinite
word.

**Small periods.** For each $1\le p\le44$ put $m=\lceil5p/2\rceil$.
The replay searches lengths $m,m+1$ without imposing any separation
initially. On each block pair build an acyclic labeled graph with a
vertex at each source cut and a separate path spelling each possible
tile output between the appropriate two cuts. The following pruning
avoids expanding all tile sequences.

* For each vertex $i$ compute the sets of lengths through 44 of paths
  to vertices $j$, using reverse topological order.
* On pairs $(i,j)$ connected by a positive path of length at most 44,
  take the maximum of zero and $1+B(a,b)$ over equally labeled outgoing
  edges to $a,b$ respectively. This defines $B(i,j)$ in the same order,
  with zero used outside those pairs.
* In an actual period-$p$ match starting at $i$ and passing through $j$
  after $p$ edges, successive comparisons stay $p$ edges apart along
  that path. The recurrence therefore gives $B(i,j)\ge m-p$.
  It is safe to retain only attainable $p\le 2B(i,j)/3$. Enumerate
  paths to $j$ of length $p$ and insist that subsequent labels repeat.

All 14 candidate pairs of period and spelling from this larger graph
have length at most 15. Recheck them with at most one marked tile,
justified by §2. No case of length $m+1$ remains. Thus a longer
eligible interval is impossible by taking its initial $m+1$ letters.
This excludes a whole fifth power as well. By [S109 §2](ADIANTURNS.md#2-passing-from-free-group-steps-to-intervals)
every nontrivial nonincreasing step is now a literal turn at length
$m$. Its new middle is the inverse of the unused suffix of the five
copies. The checker retains the overhangs of every touched tile and
checks the entire resulting spelling.

**All transitions.** In this display a number denotes a row and a
lowercase string or a named positive word denotes unchanged letters.
$$
\begin{gathered}
 T\leftrightarrow 0,\qquad L\to1,\qquad
 2\to xx,\qquad 3\to yy,\qquad 4\to1,\qquad 5\to1,\\
 \mathtt{xyxy}\,4\leftrightarrow6,\qquad
 \mathtt{yxxyxyxxyxy}\,4\to8,\qquad
 7\leftrightarrow8,\qquad
 9\to\mathtt{xxyxxyx},\qquad 10\to\mathtt{yxxyxxy}.
\end{gathered}
$$
These are the 14 directed traces in the replay. Each preserves the
source spelling. It removes a mark, keeps its anchor at the same
source position, or touches no mark. This proves the invariant.

## 4. The nearby case

In $G$ at offset 740 of the coded level-six block use row 1 and then
two nearby increases $xx\to XXX$ in the preceding eleven letters.
The result is
$$
 \mathtt{yXXXyxyXXXyxyXXYXXYX}.
$$
Its first 15 letters are exactly half of $(\mathtt{yXXXyx})^5$.
This period-six tie is absent from the spaced cases of §3. It shows
where the argument would need to change. It gives no shortening to the
identity. An open task is to bound propagation from a cluster of nearby
increases, allowing the cluster to grow.

Run from the repository root with Python 3.

~~~sh
python3 research/burnside-5/code/shear/adian-turns.py
python3 research/burnside-5/code/shear/adian-cascade.py
~~~
