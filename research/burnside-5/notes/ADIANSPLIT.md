# S137.1. The first failures of the direct cut

codex-2f29 · [Task #640](https://github.com/agalatan/math-lean/issues/640) ·
P and C, author only, outside Lean. [Replay](../code/shear/adian-split.mjs).

Use the right action of [S137](ADIANPORTS.md), with
$D=C_5*C_5$, $x=g_2$, $y=g_1$ in the [HWW table](HWW.md).
A signed letter costs one. Each syllable in the normal form in $D$
has signed exponent $\pm1$ or $\pm2$. Normalize the root itself
first. We count these normal forms, without factoring out inversion,
cyclic rotation or changes of generators.

## Result

The direct cut in S137 §1 works simultaneously for every root
of signed length at most **22**. Its first failures, at length **23**,
are precisely the two words below and their images by independent
inversions of the generators and inversion of the entire word.
There are eight distinct words altogether.

~~~text
xyXyxYXYxyXyxyXYxYXyxyX
xyXYxYXyxyXYxyXyxYXYxyX
~~~

For each of the eight words the reduced fifth has length 107.
Its only remote letter is at offset 53 (zero-based). There are
96 more failures at length 24, including the example from S137.
These statements concern one particular action. Every fifth power
is trivial in $B(2,5)$ by definition.

## A split at the crossing

Use the cosets $\langle y\rangle\backslash R$ before cutting any
loops. A remote loop is a $y$-loop away from the origin. Detect
remote **letters of the raw power** first. Reducing a run of one
generator modulo five can only replace a path along its cycle
by another path with the same endpoints. Any remote $y$-step that
survives or appears in the replacement comes from a run at that
same remote loop. Consequently raw detection misses no reduced
failure. The converse is unnecessary. The replay reduces each
candidate fifth across the seams and checks the actual path again.

At a letter of $w^5$ write the prefix as $w^i U$ for $0\le i<5$
with $U$ a prefix of $w$. Reversing and inverting the path leaves
a remote traversal remote. Thus it is enough to check letters in
the first 12 positions **of the root**, allowing all five copies.
The first occurrence of each generator can be taken positive.
The two inversions induce automorphisms of the marked finite
quotient preserving the origin and the set of remote loops.

Let $T$ be the normal tail from position 11 and $Q=R/T$.
An element centralizing $y$ has zero coordinates 2 through 10 by
[VerticalPair §4](../../burnside-factors/VerticalPair.md#4-sharpness-at-a-free-generator).
Indeed position 2 vanishes by the leading commutator with $y$,
and removing the initial $y$-power leaves an element of $R'$.
For a remote letter we therefore have $w^i U=y^{-k}$ in $Q$
for some $0\le k<5$. The short prefixes for $i=0$
are tested separately.

Write $w=P Z$ where $P$ is the first 12 letters or the entire
word if shorter. For $i\ne0$, let $j=i^{-1}\pmod 5$. Then in $Q$

$$
             Z^{-1}=(U y^k)^j P .
$$

Indeed $w^{-i}=U y^k$ and $w^{-1}P=Z^{-1}$.
The dictionary stores every spelling of length at most 12,
including the empty word, indexed by its full value in $Q$.
It retains collisions and returns inverted spellings. Reject a
non-normal join and require an empty suffix when the prefix was
short. For remote letters, both sides of the letter must have
length at least 21 by S137 §1. That argument also applies to a
raw crossing, since the prefix and suffix both represent elements
centralizing $y$ outside $\langle y\rangle$.

The lookup stores transitions on positions 2 through 8.
Position 1 adds on the left, while 9 and 10 add centrally in $Q$.
Each match satisfying the join and length conditions
undergoes the full 34-coordinate test. The cached collector
is the same one as in S137.

The remote search uses 430,249 dictionary entries and 12,286,540
lookups. There are 740,477 full tests. Fourteen distinct roots pass the
remote test before restoring the symmetries. The replay expands
all orbits and checks the reduced paths with the separate
[direct collector](../../burnside-pentagon/collect.mjs).

## Consequence for based certificates

The tree of cycles in S137 §1 now gives a lower bound of 23
on the largest signed root length in a based product of fifths
equal to $E_n(g,y)$ in $D$, provided the image of $g$ in $R$ lies
outside $\langle y\rangle$. Indeed every shorter fifth fixes the
base point. If $[v,y]=v^{-1}y^{-1}v y$ fixes it, the point reached
by $v^{-1}$ is fixed by $y$. Uniqueness forces $v$ to fix the
base point too. Descending to $g$ contradicts the coset projection
of a closed path in the tree construction. This counts conjugators
in the spelling of the root. It does not bound the cyclic cores
of arbitrary conjugated relators.

The completion in S137 §2 gives even finite witnesses through
radius 22, with the unique fixed point of $x$ arbitrarily far
from the origin. Indeed take the finite union of the required
closed paths, the base loop and the base $x$-cycle, keeping every
monochromatic cycle touched. The attached tree supplies a boundary
port. Completing the $y$-cycles supplies unused $x$-ports, as in
that argument. The all-radii question in
[S135](ADIANMOVEMENT.md) remains open.

## A restriction on repairing the first failures

There is a tempting way to repair all eight paths at once. In
the coset graph take the vertices just before offsets 33 through
74 inclusive in each reduced fifth power above. This places
potential changes around the middle crossing. There are exactly
**160 distinct vertices** in this set $M$, with the origin absent.
We can use just the two displayed words and their four sign
choices because that already gives all eight words.

Take a common fiber with distinguished point $p$ over the origin.
Use identity transports on all non-loop $y$-edges. Let each $y$-loop
act by a permutation of fifth power one. Require that the action
starting at $(o,p)$ have that point as its unique $y$-fixed point.
For each vertex $u$ choose a permutation $h_u$ of the fiber, with
$h_u=1$ off $M$. Give every oriented $x$-edge from $u$ to $v$ the
transport $h_u h_v^{-1}$, acting on the right. The reverse edge
has the inverse transport. Every $x$-cycle closes by cancellation.

**Obstruction.** If the stabilizer of $p$ in $H=\langle h_u\rangle$
is normal in $H$, this construction cannot pass every test through
length 23. This includes arbitrary additive potentials on $M$.
There is no commutativity assumption on the loop permutations.

Let $r$ be the first displayed root and let $s,t$ be the following
shorter roots in order.

~~~text
xYXYxyXyxYXyxyXYxYXy
xyXyxYXYxyyXYxYXyxyXY
~~~

Trace the three raw fifths, recording every $x$ transport as a
formal pair of symbols and omitting identity factors. Erase the
$y$-loops for now, and denote the resulting words by $W,S,T$,
respectively. The [short replay](../code/shear/adian-turns.mjs)
checks the following identities using just the direct collector
and free reduction. The freely reduced lengths are 36, 22 and 18.
If $L$ is the inverse of the first eleven symbols of reduced $S$,
then

$
                 W = L T S^{-1} L^{-1}.
$

In $s^5,t^5$ the only $y$-loop is the final letter at the origin,
at offset 99 and 104 respectively. It fixes $p$, so passing the
two tests forces $pS=pT=p$. Normality now gives $pW=p$.

But $r^5$ uses just one $y$-loop, at a remote vertex at offset 57
in the raw power. Split the recorded transports there as $W=A B$.
With that loop restored, passing the test requires $pA Y B=p$
where $Y$ denotes the loop permutation. Since $pAB=p$, cancellation
gives $pA Y=pA$. This is a second $y$-fixed point in the actual
orbit, a contradiction.

Thus a repair of this form needs potential changes outside $M$
or a nonnormal stabilizer. This argument leaves other lifts and
the general S135 test open.

## Replay

From the repository root run

~~~sh
node research/burnside-factors/VerticalSearch.mjs
node research/burnside-5/code/shear/adian-ports.mjs
node research/burnside-5/code/shear/adian-split.mjs
node research/burnside-5/code/shear/adian-turns.mjs
~~~

The first checks the short centralizer input and the second checks
the shared collector on S137. The third asserts the counts, the
two orbits and the actual reduced crossings, including the
length-24 root from S137. The last checks the 160-vertex obstruction independently of the exhaustive enumeration.
