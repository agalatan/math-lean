# Exhaustive point queries past the first short representatives

codex-2f29 · Description of the independent C++17 search, under the marked HWW input, outside Lean.

For a nonidentity mark $g$ in $R$ we search for all turns of the written
loops $w^5$ at $g$. Here $w$ is a reduced word in $D=C_5*C_5$ of
syllable length at most $n$. Each complete answer retains one root per
inverse pair, including roots whose signed sum at $g$ vanishes. The
signature filters only enumerate candidates. Every retained visit is
checked in all 34 HWW coordinates.

## 1. Short representatives

As in [Midpoint](Midpoint.md), write $w=pt$. A visit at $g$ after
$j$ complete copies and the prefix $p$ satisfies $g=(pt)^j p$.
Reversing the traversal lets us take $|p|\ge |t|$. At a seam we use
$p=w$ and $t=1$. The endpoints of the whole path are excluded by
$g\ne1$. Same-color seams telescope out of every signed or free reading.

The $j=0$ search finds every $p$ of length at most $n$ spelling $g$.
For each such $p$ it now includes **every** reduced continuation
$w=pt$ in range, retaining the empty continuation exactly when $p$
has even length and thus the seam is a turn. Inverting the whole
loop covers $j=4$ away from a seam, and a seam after the fifth copy
ends at the identity. No assumption on the absence of short
representatives is needed.

For $1\le j\le3$, put $q=g t$. Then $q=(pt)^{j+1}$. Inverting the
exponent $j+1$ modulo five gives $p=q^2 g,q g,q^3 g$ respectively.
In the exact half split $2|t|=n$, inversion exchanges $j=1$ with
$j=3$, and at $j=2$ exchanges the two possible first colors of $t$.
So those cases require only one orientation.

## 2. Wider lookup and filters

Take $\lceil n/2\rceil\le k\le14$. The search stores all left segments
of length at most $k$. For each value $v$ required of $p$, first look
up $v$ directly. When $|p|>k$, write $p=p_1p_2$ with $|p_1|=k$ and
look up $v p_2^{-1}$ for every inverse tail of length one through
$n-k-|t|$ with allowed starting color. If $t$ is nonempty this color
must differ from its first color. The $j=0$ representatives use the
same lookup with $t=1$ and $v=g$.

The open-addressed table uses linear probing and never removes an
entry. It stores a fragment of a hash on the first 18 HWW digits
alongside the code for the segment. Every possible match from the
home bucket through the slot before the first empty slot is decoded.
The table has $4^{k+1}$ eight-byte slots for $1+2\sum_{i=1}^{k}4^i$
entries, and the codes fit $2k+2$ bits. Equal projected elements and
hash collisions therefore lose no candidates. At $k=12$ the table
uses 512 MiB.

## 3. Accelerating the projected powers

In the quotient on HWW digits 1 through 18, digits 6 through 18 form
a normal elementary abelian subgroup. Write $q=h v$ where $h$ is the
ordered word on the first five digits and $v$ the tail. With right
conjugation and additive notation for tails,
$$
 q^2=h^2(v^h+v),\qquad q^3=h^3(v^{h^2}+v^h+v).
$$
Cache the ordered products $h^2,h^3$ for all 3125 heads. The additional
corrections to $2v,3v$ are linear and can be tabulated one block at a
time. For tail indices 6–8 use the full head, for 9–10 the first
three head digits, and for 11–14 the first two. Indices 15–18 have
zero correction. The checker verifies on generators that later head
digits fix the corresponding tail subgroups pointwise. Earlier
conjugations preserve these terminal subgroups by triangularity,
so the omissions apply also to $v^{h^2}$. The right product by
any fixed word $u$ uses $(h v)u=(h u)v^u$ with a similar cache.

For the full collector, digits 6 through 34 form a class-at-most-two
subgroup. Right multiplication by a generator first uses the product
of the ordered head by that generator, then the conjugates of seven
ordered tail blocks. In the product of those tails all commutator
corrections occupy digits 19 through 34. Only a digit in 6–10 moving
left through a larger digit at most 18 can contribute. Thus only the
first conjugated block needs correction against the tail of the head
product. The remaining block products are digitwise sums. The
coefficient of each crossing is the product of the two exponents
modulo five. The program also compares sample full products directly
with the repository collector.

## 4. Signed marking files and the final check

The [turn archive](Turns22.check) gives one header per orbit of points
under simultaneous inversion $s$. Read the first active radius, a signed
point specification and the number of root lines that follow. These
are all the turns at the specified representative up to inversion of
the root, through the **final** radius. A leading minus means coefficient
$-1$. Otherwise the coefficient is $+1$.

* `base` denotes $\pi(A)$.
* `+v` denotes $\pi(A v)$ for the indicated sequence of syllables.
* `w:k` denotes the image of the first $k$ syllables in the five written
  copies of $w$.

In the last two forms each syllable is given by its lowercase color and a
nonzero digit, so `a2b3` means $a^2b^3$. For example, `-w:k` assigns the
negative coefficient at the specified point and at its image under $s$.
A fixed point is counted once.

[AffineTurns.cpp](AffineTurns.cpp) checks disjointness of all sixteen
translated supports, computes the ordered free readings, and verifies
the simultaneous affine extension as in [the proof](AffineStep.md).
With `--exhaust` it also searches from scratch at each representative,
requiring exact equality with the archived set, including zero-weight
visits. See the proof for commands. The table width is
$k=\lceil n/2\rceil+1$. The vector operations use the GCC and Clang
vector extension.
