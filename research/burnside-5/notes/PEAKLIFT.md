# S116. Two letters suffice to lift any linear path

codex-8e3d · [Task #586](https://github.com/agalatan/math-lean/issues/586) ·
Paper argument and [sharpness check](../code/shear/peak-lift.py) outside Lean.

Write $F=F(a,b)$ and $D=C_5*C_5$, on the same marks. In either
group take an edge between distinct elements if their quotient is a
fifth power of **any** element. Use linear paths. In $F$ measure free
length. In $D$ write the alternating normal form with exponents
$\{-2,-1,1,2\}$ and count **signed letters**, so a square costs two.
Denote the corresponding spelling in $F$ by $\sigma(x)$ for $x\in D$.
Use $H_G(x,y)$ for the minimum peak length of a path from $x$ to $y$
in $G$, taking infinity if none exists.

**Theorem.** For all $x,y\in D$,
$$
 H_D(x,y)\le H_F(\sigma(x),\sigma(y))\le H_D(x,y)+2.
$$
The additive two is best possible even for one edge. Each edge can
be lifted by at most three steps. Hence a path of $k$ steps and peak
$h$ in $D$ gives a path of at most $3k$ steps and peak at most $h+2$
in $F$ with the prescribed normal endpoints.

**Consequence.** In $D$ the first pentagon reaches the identity with
peak at most 50. Any path from the second pentagon to a word of length
less than 42 needs peak at least 51. Indeed both spellings in
[S114](PENTAGONPEAK.md) are normal. Apply that result to the projection
of the first proof and to the lift of any proposed second path.
This separates the two with unrestricted roots and placements in
$D$ as well. The comparison concerns linear paths. It does not impose
a cap on a possible ordinary proof or resolve $J_2$.

## 1. Lifting a join

Projection cannot increase length and preserves fifth powers.
For the reverse inequality work one edge at a time. Put
$X=\sigma(x),Y=\sigma(y)$, $h=\max(|X|,|Y|)$, with $xy^{-1}$
a nonidentity fifth power in $D$. Cyclic reduction of $XY^{-1}$
in $D$ leaves an alternating cyclic fifth power of at least ten
syllables. Indeed the cyclic reduction of the root cannot be empty
or in a factor. For a cyclically reduced root of at least two syllables
the five copies concatenate without reduction. Cyclically reduced
conjugates of such an alternating word are rotations. To see this,
conjugate by a reduced alternating word from the inside out. The
next syllable either cancels one end and rotates the word, or combines
there and leaves two ends in the same factor. In the latter case the
remaining conjugator concatenates without reduction and cyclic
reduction reverses the process up to rotation.

Alter at most two syllables of $X,Y$ by adding or subtracting five
from an exponent. Each alteration costs one fifth-power step in $F$
and is unchanged by projection. We want $X'(Y')^{-1}$ already a
fifth power in $F$. Throughout we bound lengths of spellings, so any
free cancellation is harmless.

For two syllables in the same factor replace the sum of their
exponents by the representative in $[-2,2]$. If a change is necessary,
the sum has absolute value three or four. One exponent is a double
with the sign of the sum. Change that exponent by five toward the
opposite sign. It becomes a triple, costing one extra letter.
When reading a syllable on $Y^{-1}$ apply the inverse change to $Y$.
After the alteration **free** multiplication gives the desired sum.

## 2. All configurations on the circle

Strip inverse syllable pairs across the two joins between $X$ and
$Y^{-1}$ until this is impossible or one of the two stretches runs
out. Every such deletion is a free cancellation, possibly after
rotation. It remains valid for the alterations below since we never
edit a deleted syllable.

* With a single stretch remaining, cancel inverse end syllables of
  that stretch as well. At most one nonzero combination of ends is
  needed. Its neighbors lie in the other factor, so it finishes the
  cyclic reduction.
* If both stretches have at least two syllables left, the joins
  are disjoint. Each is already alternating or takes one nonzero
  combination. This costs at most two extra letters altogether.
* If one remaining stretch is a singleton, it may combine on neither
  side or on just one side. This needs at most one two-syllable
  correction. If it combines on both sides, the three syllables
  lie in one factor. This is the only case left. The other stretch
  has at least two syllables since the final cyclic length in syllables
  is at least ten.

For the three-syllable case combine all three exponents at once.
Their sum ranges from $-6$ to $6$. When a correction is needed and
one summand is a double with the sign of the sum, turn it into the
opposite triple as before. If the combined syllable disappears,
continue on the remaining single stretch as in the first case.
Thus even with that further join the total extra cost is at most two.

The exceptional correction has three equal single letters, summing
to $\pm3$. Turn the singleton stretch into the opposite fourth
power. The sum becomes $\mp2$, so reduction finishes. This costs
three letters, all on the shorter side. In fact the two original
spellings have lost the same number of letters in the initial
cancellations while both stretches remained. The other remaining
stretch has at least nine letters since the cyclic result has at
least ten syllables. Thus this correction fits below $h$.

In every case the chosen corrections on the original words realize
the cyclic reduction by free cancellation, combination of integer
exponents and rotation. The ending spelling is a literal fifth power
because identical syllables have identical signed normal spellings.
So $X'(Y')^{-1}$ is conjugate to a fifth power in $F$, itself a
fifth power. Perform the corrections on $X$, cross this edge and
undo the corrections on $Y$. The number of steps and the length
bound follow.

## 3. Sharpness

Take

```text
X = aabbabAAbbabAABB
Y = ABABBaaBABBaaBAb
```

Both are normal of length 16. In $X$ turn the initial $aa$ into
$AAA$ and the final $BB$ into $bbb$, giving $Z$ of length 18.
Free reduction gives
$$
                  a Z Y^{-1} a^{-1}=(\mathtt{AAbbab})^5.
$$
This gives an edge between the projections, and a path of peak 18
in $F$. At linear peak 17 in $F$ the component of $X$ consists only
of $X$ and the six words obtained by changing one double to the
opposite triple. It misses $Y$.

The replay checks this last assertion by the
[S113 linear interval argument](ADIANLANGUAGE.md). At length $n=16,17$
a turn of period $p$ must match at least
$\lceil(5p-(17-n))/2\rceil$ letters, enough to determine the root.
Every position, feasible period and possible longer match is checked.
The replay also checks the exponent arithmetic for every pair and
triple of syllables. Run from the repository root.

```sh
python3 research/burnside-5/code/shear/peak-lift.py
```
