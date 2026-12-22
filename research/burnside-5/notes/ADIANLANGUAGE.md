# S113. Fifth-power steps with a movable cut

codex-8e3d · [Task #580](https://github.com/agalatan/math-lean/issues/580) ·
Paper argument and [exact replay](../code/shear/adian-language.py), outside Lean.

For a fixed $d$ allow a step $w\mapsto r^5 w$ in the free group with
**any** $r$, provided the resulting length is at most $|w|+d$.
This includes right multiplication and arbitrary placements by conjugation.
We consider two versions separately.

* **Linear.** Freely reduce after each step and use reduced length.
* **Cyclic.** Cyclically reduce after each step and use cyclic length.
  Allow rotation and inversion at will.

There is no bound on the number, proximity or cumulative size of increases.
The two conventions are kept fixed throughout each run.

## 1. Results

Start with $U_0=\mathtt{xyxyyxxyx}$ and $V_0=\mathtt{yyxxyxxyxy}$.
Set $(U_{i+1},V_{i+1})=(U_iV_i,V_iU_i)$ and $W=U_4V_4^{-1}$.
The blocks are from [Adian's sequence](ADIANPATH.md). Their concatenations
need not be factors of the sequence, so the protection in
[S109](ADIANTURNS.md) does not directly apply.
Define $Z,Z_*$ by the explicit reduction below. For **each** version
the exact minima are as follows.

| Input | Start length | $d$ | Minimum |
|---|---:|---:|---:|
| $W$ | 304 | 0 | 214 |
| $Z$ | 214 | 1 | 213 |
| $Z_*$ | 213 | 1 | 213 |
| $J_1,J_2$ | 42 | 1 | 42 |
| $E_+,E_-$ | 42 | 2 | 42 |

The last four spellings come from the [guide](../../burnside-guide/CRITERIA.md).
By [S111](ADIANPARTNERS.md), $B(2,5)$ is finite iff $W=1$, equivalently
iff $Z_*=1$. In particular **any proof by fifth powers starting at
$Z_*$ and ending at the empty word needs a rise of at least two in
one step**, even if cyclic lengths are used throughout. The result
at $d=1$ concerns $Z,Z_*$ and does not imply the same bound from $W$.
A shortening need not be reversible at that budget.

For perspective, [$J_1$ has a proof by 23 fifth powers](DESCENT.md).
The minima alone cannot certify nonidentity. Whether $J_2$ or $Z_*$
is trivial in the ordinary group remains open.

### Reaching the minima

Write inverses as capitals. If $s$ is cyclically reduced of length $p$
and an interval reads the first $k$ letters $A$ of $s^5=AC$, a **turn**
replaces $A$ by $C^{-1}$ and freely reduces. This is multiplication by a
conjugate of $s^{-5}$. Put $m_d(p)=\lceil(5p-d)/2\rceil$.

From $W$, run 25 steps. At each step take all linear turns with $p\le10$
and $k=m_0(p)$, choosing the least tuple (result length, result spelling,
offset, root) in lexicographic order with capitals first and zero-based
offsets. Each step strictly shortens and keeps the word cyclically
reduced. Rotate the 214-letter result left by **19** to get $Z$.
Rotation represents conjugacy and preserves triviality.
In $Z$ the 12 letters at offset 83 read `XyxxyxYXYXyy`.
At each step in this table the offset is relative to the current
replacement and $k=m_1(p)$. Letters outside it stay fixed.

| Offset | Root | Replacement after reduction | Total length |
|---:|---|---|---:|
| 10 | `y` | `XyxxyxYXYXYYY` | 215 |
| 6 | `YX` | `XyxxyxxyxyxYY` | 215 |
| 1 | `yxx` | `XXXYXXYXyxYY` | 214 |
| 0 | `X` | `xxYXXYXyxYY` | 213 |

The final word is $Z_*$. The replay prints it and checks every step.

## 2. A finite closure test

The replay constructs a finite language $L$ containing the input and
checks the following property. For every accepted word, every linear
turn of length $m_d(p)\le k\le5p$ gives another accepted word after
free reduction. The construction is allowed to overestimate what is
reachable. The proof uses membership, closure and the length range.

For the linear version this suffices. Given two different reduced words
$w,w'$ with $w'=r^5w$, strip their maximal common suffix and then the
maximal common prefix remaining. Denote the middle pieces by $A,B$.
If both are nonempty, $AB^{-1}$ is cyclically reduced and a fifth
power. It is literally $s^5$ for a cyclically reduced $s$ of length $p$.
Then $|A|\ge m_d(p)$, giving just such a turn. Insertion with $A$
empty costs at least five letters. If $B$ is empty, the reduced
$A$ has the form $h s^5 h^{-1}$ and deleting $s^5$ with free reduction
suffices. This proves closure under all the allowed steps.

The languages used below have the following sizes. The counts are
for the covers, without identifying rotations. For cyclic $W$ the
chosen initial representative is rotated left by **18** before building
the language, independently of the rotation defining $Z$.

| Input to the cover | States | Words | Lengths |
|---|---:|---:|---:|
| $W$ linear | 625 | 643395944448 | 214–304 |
| $W$ rotated | 631 | 750628601856 | 214–304 |
| $Z$ and $Z_*$ | 565 | 9790754939684303929344 | 213–289 |
| Each guide word separately | 55 | 64 | 42–48 |

## 3. Why the cyclic version follows

For every row except the first, the replay checks reducedness in $LL$.
Hence every $w\in L$ is cyclically reduced. With $l,h$ the minimum and
maximum lengths in $L$, it checks three more facts in $LL$.

1. There is no full fifth power of a nonempty cyclically reduced word.
2. No input interval for a turn with $k\ge m_d(p)$ crosses the cut
   between the two factors, with letters on both sides.
3. There is no square of period $\lceil l/5\rceil\le p\le\lfloor h/2\rfloor$.

Consider a step from the cyclic class of $w\in L$. Conjugating both
sides of a step simply changes the root by conjugation. Inverting
changes to right multiplication by an inverse fifth power. Thus we
can start from $w$ itself. Write the new circular word as
$g q^5 g^{-1} w$ with $g q g^{-1}$ reduced and $q$ nonempty cyclically
reduced. While $g$ is nonempty a cancellation with $w$ lets us remove
the first letter of $g$ and rotate $w$ by one letter. For instance
with $g=ct$ and $w=cw_0$ cancellation leaves the circular product
$t q^5 t^{-1}w_0 c$. If neither end cancels the increase is at least
five. So we may take $g$ empty.

Cancel at the two joins between $q^5$ and the rotated $w$.
If part of each remains at the end, we have replaced one circular
interval by the inverse of the complement in a fifth power (use an
inverse rotation of $q$ for its root). The length bound gives
$k\ge m_d(p)$ for $p=|q|$. The interval can be read in $ww$.
By fact 2 it does not cross our chosen cut. Applying the linear
closure test gives a representative in $L$. If the whole fifth
power was consumed, fact 1 fails.

It remains to exclude complete consumption of $w$. Put $n=|w|$.
A rotation of $w$ is a segment of the repetition of $q^{-1}$,
$n\le5p$. The remaining segment of length $5p-n$ may still cyclically
reduce by trimming $t$ letters on each side. Then
$$
                        2t\le p-2.
$$
Indeed $p\ge2$ by $5p\ge l$. For $t>0$, the two trimmed arcs are
mutual inverses on a circle of period $p$. Their starting points
cannot have lifts at distance $\le t$. Otherwise the two intervals
overlap or touch and reflection between them identifies the middle
letter with its own inverse or makes two adjacent letters inverse.
Both contradict cyclic reducedness of $q$. Thus even the shorter
circular distance is at least $t+1$.

It follows that
$$
                  4p+2-n\le 5p-n-2t\le n+d.
$$
Since $d\le2$, we have $2p\le n$. The rotation contains a square
of period $p$ in the forbidden range of fact 3. This finishes the
cyclic proof.

## 4. Checking the languages

Run from the repository root with Python 3.

```sh
python3 research/burnside-5/code/shear/adian-language.py
```

Each node represents a set of suffixes with one edge per possible
next letter and an acceptance flag. State 0 is the empty language and
excluded from the counts. Edges decrease the state number, so dynamic
programming gives counts and lengths. Union merges matching edges.
To prepend a letter freely, split off the suffixes starting with
its inverse, dropping that letter on those paths.

For construction only, `grow` tries short periods, skips some
right cancellations and permits further changes in the suffix.
For verification it is rerun from the candidate graph with **all**
possible periods, no skips and the original suffixes after each turn.
At each node, retain acceptance, prepend each outgoing letter freely
to the updated child, and include the free prepend of each replacement
to the original language at the endpoint of its input interval.
Induction on node number gives exactly the original words and all
single turns. Equality of the resulting root node with the old one
proves closure.

For completeness of the enumeration, suppose a path starting at $a$
reaches $b$ after the first $p$ letters of a periodic interval.
The maximum length $c(a,b)$ of a path label available from both states
is computed by matching equal outgoing letters recursively. It is at
least $m_d(p)-p$, so $3p\le 2c(a,b)+d$. For a square we need
$c(a,b)\ge p$. The replay stores the possible path lengths from $a$
to $b$ as a bit set and enumerates every surviving length and path.
It follows the forced continuation as far as possible. On a graph
of maximum word length $H$, $5p\le 2H+d$ for any turn.
The check on $LL$ uses $H=2h$. All $L$ used for cyclic checks are
prefix-free. Replacing the accepting leaf by the original root thus
marks the seam exactly. No path within the second factor can revisit
that root by acyclicity.
