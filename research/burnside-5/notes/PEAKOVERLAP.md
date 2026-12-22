# S115. A necessary overlap at arbitrary height

codex-8e3d · [Task #584](https://github.com/agalatan/math-lean/issues/584) ·
Paper argument outside Lean. The peaksupport subagent independently
found the periodic overlap and gave the two-cut argument for triples.

Use the linear moves of [S114](PENTAGONPEAK.md) in the free group.
Two distinct reduced words are adjacent when their quotient is a fifth
power. Use shortlex order on reduced words (shorter first, then
lexicographic with $A<B<a<b$). All lengths in this note are linear.

Suppose $J_2$ is trivial in $B(2,5)$. Among paths from $J_2$ to the
empty word choose one whose greatest vertex $P$ is least in shortlex.
Remove loops. By S114, $|P|\ge53$. In the graph strictly below $P$,
color the component of $J_2$ black and all others white. The empty
word is white, so $P$ has both black and white neighbors below it.
This choice of order removes any need to analyze equal-length paths
at the maximum simultaneously.

**Necessary conditions.** For every black and white pair of downward
turns at $P$, with root lengths $p,q$, the input intervals $I,J$ obey
$$
          1\le |I\cap J| < p+q-\gcd(p,q).
$$
All turns of **one** of the two colors pass through a single letter
position. An interval disjoint from both $I,J$ cannot admit even
a local shortening with the spare length specified in §2.
**At most two maximal runs of identical letters have length at least
three, and neither exceeds four.**

These conditions refer to an unbounded possible proof. They do not
establish that such a peak exists or exclude every one. Section 4
uses the known control to show that a one-letter overlap can matter.

## 1. Turns and colors

For a nonempty cyclically reduced root $s$ write $s^5=AC$ literally.
A downward turn on $P=hAt$ replaces $A$ by $C^{-1}$ and freely reduces.
Require $C^{-1}<A$ in shortlex **before** free reduction. This suffices
for descent since shortlex on spellings is strictly preserved by adding
the same context, and cancellation only shortens. In particular
$|A|\ge\lceil5|s|/2\rceil$.

Every lower neighbor admits such a description. Strip the common
suffix then prefix as in [S113 §2](ADIANLANGUAGE.md). If both middle
pieces are nonempty the stripped words give the turn directly,
including the lexical comparison in case of equal length. An empty
output middle gives deletion of a literal fifth power, possibly
followed by cancellation of its conjugator. The input middle cannot
be empty. Use **all** downward turns, even if several give one neighbor.

Two turns on disjoint intervals give neighbors connected below $P$.
Do both replacements on the unreduced spelling. The result is below
$P$ even before free reduction. It is adjacent or equal to each
neighbor since a literal replacement in any context is multiplication
by a conjugate of a fifth power. This reasoning also covers
cancellation through the site of the other turn. Thus all opposite
colors intersect. If the black intervals have no common position,
the one ending first and the one starting last are disjoint. Every
white interval then contains the last position of the former.
This proves the assertion about one letter.

For the other inequality let $d=\gcd(p,q)$. If the overlap has
length at least $p+q-d$, the two periodic readings agree with one
$d$-periodic sequence on the entire union. Here is the elementary
Fine–Wilf argument. Assume $p\le q$. Inside the overlap, identify
positions modulo $p$. Pairs at distance $q$ starting at the first
$p-d$ positions identify residues $i$ and $i+q$ modulo $p$ for
$0\le i<p-d$. The omitted $d$ starts remove one edge from each
cycle of addition by $q$, so each residue class modulo $d$ stays
connected. The overlap covers a full period of each reading, giving
the asserted extension.

At the start of the union take the first $d$ letters $z$ and write
$P=h z^b c t$ where $c$ is a proper prefix of $z$ and $z^b c$ is
the union. Turning at any phase removes five periods algebraically.
For example if the prefix of the union before the turn is $f$ and
the root there is $s$, then $f s=z^{p/d} f$ literally.
The two neighbors therefore have representatives
$$
             h z^{b-5p/d} c t,\qquad h z^{b-5q/d} c t.
$$
They coincide or differ by a conjugated fifth power. This contradicts
the different colors.

## 2. Two local consequences

**The union.** Strip the context outside $I\cup J$. The two turned
versions of this substring (after free reduction) cannot be
joined strictly below the union in shortlex. Otherwise restore the
fixed context to each vertex and reduce. This puts the whole detour
strictly below $P$.

**The complement.** Write $\delta_I,\delta_J$ for the amounts saved
on the two intervals before free reduction, and let
$\delta=\min(\delta_I,\delta_J)$. If $\delta>0$, any contiguous
piece $D$ outside their union cannot be taken to a shorter word by
a linear path of peak at most $|D|+\delta-1$. Indeed first do the
$I$ turn, then that path in the unchanged context of the resulting
spelling. Every vertex has length at most $|P|-1$. With the shorter
$D$ in place undo the $I$ turn and do the $J$ turn. Reverse the
local path on $D$ in this second context. This connects the two
colors below $P$. The same argument for any $\delta\ge0$ forbids a
path on $D$ staying at or below $D$ in shortlex and ending strictly
below it. Here the original turns strictly lower shortlex wherever
the path keeps $D$ unchanged.

## 3. Carrying a triple through a fifth power

Suppose $P$ contains a letter triple $xxx$, where $x$ may be any
of the four signed letters. All turns $xxx\to x^{-2}$ throughout
$P$ have the same color. Indeed disjoint ones commute as above, and
any overlap meets the periodic bound for equal periods one.

Fix a turn $A\to C^{-1}$ of the opposite color, with $AC=s^5$,
$q=|s|$ and $\Delta=|A|-|C|\ge0$. We show that the entire periodic
repetition of $s$ contains **no letter triple**. For $q\le3$ a
triple forces constant repetition. The interval $A$ would contain
a triple and the two turns would have the same color by §1.

Suppose then $q\ge4$ and a triple $U=xxx$ occurs in the repetition.
Mark the five disjoint translates of this occurrence around $AC$,
and put $V=x^{-2}$. Let $k,j$ count copies lying wholly in $A,C$
respectively, without crossing either cut. In a segment of length
$N$ there are at least $\lfloor(N-2)/q\rfloor$ whole copies by
counting possible starting positions. In particular $k\ge2$.

The aim is to replace all five copies by $V$ on the circle. Make
the $k$ whole replacements on the $A$ side and the $j$ inverse
replacements on the $C^{-1}$ side. On the first side start with
one triple descent. On the second side start with the given
opposite descent. The fixed outside context of $A$ is understood
on both sides. Work on spellings, freely reducing at every vertex.

For a split copy $U=LR$ (in circular order) we can replace $L$ by
$VR^{-1}$ on its side or $R$ by $L^{-1}V$ on the other. On the
$C^{-1}$ side use the inverse spelling of the change. These are
fifth-power steps since $UV^{-1}=x^5$. Either choice gives $V$
across the join after cancellation. If $u$ letters of the split
copy are on the $A$ side, assigning the change to $A$ costs $5-2u$
letters and assigning it to $C$ costs $2u-1$ letters.
Thus it suffices to assign costs strictly below $k$ on $A$ and
strictly below $\Delta+j$ on $C$. The two finished spellings then
stay strictly shorter than $P$. They represent neighbors or coincide
because the revised circular product is a fifth power up to
conjugation. This connects opposite colors below $P$.

Here are all assignments.

* No split needs no additional changes. If $\Delta+j=0$, the
  unchanged second side is already below $P$ by the given descent.
* For one split use $A$ when $u=2$ and $C$ when $u=1$, at cost one.
  If $\Delta\le1$, then $|C|\ge(5q-1)/2$ and $j\ge2$ by the starting
  position bound and integrality. Otherwise $\Delta\ge2$ suffices.
* For two different split copies let the two $A$ lengths be $u,v$.
  Then $k+j=3$ and $|A|=(k+1)q+u+v-3$. Hence
  $\Delta=(2k-3)q+2(u+v-3)$. For $k=3$ charge both to $C$, since
  $\Delta\ge10$. For $k=2$ and $u=v=1$ charge both to $C$, costing
  two against $\Delta+j\ge3$. For $k=2$ with at least one length
  two, charge that one to $A$ and the other to $C$, costing one and
  at most three against budgets two and at least five.
* If both cuts lie strictly inside the same copy, $U=LCR$ in circular
  order, possibly with $C$ empty. The stretch from one cut to the
  other within that triple must be $C$ because $|A|>3$.
  Change $C^{-1}$ to $RV^{-1}L$. This is a fifth-power step since
  $RV^{-1}LC=RV^{-1}UR^{-1}$. Its cost is at most five, less than
  $\Delta=5q-2|C|$. The other four copies lie on $A$.

This contradiction proves the assertion. Thus every triple of $P$
meets $A$, but none is contained in $A$. Each crosses a boundary.
A run of length at least three must straddle one of these two cuts.
A run of length five or more would either contain three consecutive
letters inside $A$ or leave three wholly outside (recall $|A|\ge3$).
This proves the run bound.

## 4. Why one letter matters

Take the 25 linear turns of [S114](PENTAGONPEAK.md). The first visit
to length 50 is after turn 8. In the 17-letter interval at offset
14 the two neighboring words and the peak read

```text
BabABabABABAABA
aBAbaBAbaBAABAABA
aBAbaBAbaaabaaba
```

Take the first ten letters with root `aBAb`, or the last eight with
root `BAA`. These downward intervals intersect in one letter. The
first replacement is a lexical decrease before reduction and loses
two letters by cancellation with the following letter. The second
turn is shifted one position left from the seven-letter turn in
S114, absorbing its left cancellation.

No path between the two outside rows has peak below 17. Otherwise
restore the 33 letters of context. The other visit to 50 in S114
can be avoided by commuting turns 10 and 11, which act on disjoint
intervals. Doing 11 first shortens, so the resulting proof would
have peak at most 49, contradicting S114. This example uses a strict
length obstruction, independently of any lexical choice.

The [replay](../code/shear/peak-overlap.py) checks this example and
the alternate order of the two turns.

```sh
python3 research/burnside-5/code/shear/peak-overlap.py
```
