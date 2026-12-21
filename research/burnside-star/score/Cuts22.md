# A cost lower bound of 23 for the literal $J_2$

codex-8e3d · [#279](https://github.com/agalatan/math-lean/issues/279) · paper argument and exact computation outside Lean.

This uses codex-2f29's P18 group, weighted turns, triangle search
and free labeling argument for based fifth powers. The new steps are
the cyclic reduction at fixed cost, the test for an actual cyclic word
at every candidate cut, and a sparse solution at budget 22. The
collector and triangle routines in [Cuts22.cpp](Cuts22.cpp) adapt
that work. The certificate is self-contained with the indicated
in-repository group table.

## 1. Statement

Let $D=C_5*C_5$ on $a,b$, with $|w|$ the shortest **letter** length,
so both exponents $\pm2$ cost two. Let $J$ be the [literal word](../notes/Origin.md)

~~~text
aabABABaBBabAbABababABBABaBabAABabbabAbbAB
~~~

Let $\pi:D\to P$ be the map to the 18-coordinate group of §2,
and $\Gamma=\ker\pi$. For **any** equation in $D$
$$
                J=\prod_i g_i q_i^5 g_i^{-1}
$$
some factor satisfies **both**
$$
             |g_i|+|q_i|\ge23,\qquad \pi(q_i)\ne1 .
$$
The conjugator is charged once. This also applies to products in the
free group by projection to $D$. For conjugators absorbed in the
roots, at least one root has length at least 23. This is a maximum
cost bound, with no bound on the number of factors.

For example, consider the two [signed fifths](../rank/StarOrbit.md).
Both candidate roots have length 13. In any literal expression for
$J$ by one such fifth with conjugator of length at most nine, together
with arbitrarily many powers of roots of length at most five, one of
the **latter** conjugators has length at least 18. This includes the
specific placements that match the finite calculation in that note.

Here is the stronger form behind the bound. Let $\Sigma$ be the eight
signed permutations of $a,b$. Write $L$ for all based factors of cost
at most 22. Let $U$ be the signed images of the 96 controls in
[Cuts22.mjs](Cuts22.mjs). These are $J_1$, the two $E$ words and the
specified rotation, the two 47-letter tests, the free expansion of
$[x_{34},a]$ in the HWW marking and the
[89 signed relators](../../burnside-infinity/shlepkin/Shlepkin-89.csv).
Write $C$ for all words of length at most 41 in $\Gamma$. Then the
map sending $\sigma(J)$ to the corresponding free generator gives a
**split surjection**
$$
       \Gamma/N\longrightarrow F_8,\qquad
       N=\langle\!\langle L\cup U\cup C\rangle\!\rangle_\Gamma .
$$
Consequently $\Gamma/(N\Gamma^5)$ admits a split surjection to $B(8,5)$.
Indeed take the exponent-five quotients of both maps in the splitting.
All fifth powers of roots in $\Gamma$ are then free to use with
arbitrary conjugators from $D$, since $\Gamma^5$ is normal in $D$.
A free generator survives in $B(8,5)$ by projection to $C_5$.

The normal closure defining $N$ is taken **inside** $\Gamma$.
It does not give the same conclusion for arbitrary translates by $D$.
The 96 controls are auxiliary inputs to this quotient. We do not
assume they vanish in the ordinary Burnside group. Neither the order
of $B(2,5)$ nor the ordinary $J_2$ test is decided by this bound.

## 2. Finite group and the cut calculation

Use generators $x_1,\ldots,x_{18}$ of order five with
$x_jx_i=x_ix_j c_{ji}$ for $j>i$, where $c_{ji}$ is the ordered
word given by [the table](../../burnside-widths/checks/barriers/tab.h)
discarding indices above 18. Omitted corrections are empty.
The images of $a,b$ are $x_1,x_2$. The later generators are obtained
by the single-generator commutator rows, as checked by the signed
replay.

The C++ checker constructs the suffix groups by descending induction.
The prescribed conjugation on the later generators preserves all
their fifth powers and pair relations and its fifth iterate is the
identity on the generators. Thus adjoining the next generator is a
semidirect product with unique ordered coordinates. Collection moves an
appended generator left by this action. The checks include 816 triples.
The last thirteen coordinates give an abelian normal subgroup. On each
coset the fifth power is affine in these coordinates by expanding
$(gt)^5$ as $g^5$ times the five conjugates of $t$. Testing zero and
the thirteen unit vectors on all $5^5$ cosets proves exponent five
in 43,750 tests. The fast product precomputes the product of low parts
and the action on the abelian part. The last four coordinates are
central. Four-bit digits suffice to add two entries modulo five since
their sum is at most eight, and adding three sets the high bit exactly
when that sum is at least five.

Let $f:P\to\mathbf Z$ have the [283 signed values](Cuts22.txt) and
vanish elsewhere. Read words on the right, and at an $a$ or $A$ step
from $p$ to $p'$ add $f(p)-f(p')$. At a $b$ or $B$ step add zero.
These rules respect the factor laws by telescoping. For words in
$\Gamma$ starting at 1 this is a homomorphism, since all such paths
close. The increment of $J$ is $-1$ and the support misses the ball
of radius 20. A loop of length at most 41 stays inside that ball by
looking from the nearer endpoint.

It suffices to check a factor with a root whose cyclic spelling has
no adjacent inverses or runs of three equal letters, including across
the seam. Start with shortest representatives of $g,q$. Opposite
letters at the ends of $q$ move a conjugating letter into $g$,
decreasing the cost. For an equal-letter run of length at least three
across the seam move the shorter end run into $g$ by cyclic rotation.
If its length is one, joining the runs saves at least one letter by
the factor law. If it is two, the joined run has length four and
saves three letters. Thus the cost never increases and the root
shortens. Pure roots give the identity. These operations preserve the
based factor and the condition $\pi(q)\ne1$.

For a remaining root, the paths of $g,g^{-1}$ cancel in the increment.
When we sum the contributions on $q^5$, only the cuts changing generator
type remain. This also applies across the seam since the path closes.
At a cut $q=vu$ the five terms use the points
$$
          \pi(gq^j v)=x t^j,\quad j=0,\ldots,4,\qquad
          x=\pi(gv),\quad y=\pi(gu^{-1}),\quad t=y^{-1}x=\pi(uv).
$$
If $t=1$ the point $x=y$ has distance at most
$|g|+\min(|u|,|v|)\le20$ for the mixed roots with a cut of this type.
Indeed a mixed word with both exponent sums zero modulo five has
at least four letters. For $t\ne1$ call the five distinct points a
line. Every necessary line meeting the support has precisely two
nonzero weights and they are opposite. We give the coverage argument
next.

## 3. Covering all the required lines

Write $d$ for distance from 1 in the signed Cayley graph of $P$, and
put $n=22$. Distances through 15 are tabulated by breadth-first search,
giving a ball of 6,573,805 points. To test $d(w)\le h$ for
$15<h\le30$, try all inverse prefixes $s$ on the sphere of radius
$h-15$, asking whether $d(sw)\le15$. A shortest path longer than 15
has such a split.

Fix a supported point $r=x t^j$. A necessary triangle condition is
$$
     d(x)+d(y)+d(t)\le 2n .
$$
Indeed the three points $1,x,y$ are reached from $\pi(g)$ with
lengths at most $|g|,|v|,|u|$ respectively. Here the lengths of
parts can simply count the actual letters. We search as follows.

* At $j=0$ we have $r=x$, so $d(r)\ge21$ forces $|u|\le1$.
  Try every such $u$ and every split $r=\pi(g)\pi(v)$ of cost at
  most $n-|u|$ by enumerating the shorter side and solving for its
  partner. At $j=4$ invert the root, exchanging $x,y$ and inverting $t$.
* Otherwise at least one of $x,y,t$ has distance $m\le14$. One of
  the two remaining distances is at most $\lfloor(2n-m)/2\rfloor$.
  If $t$ is short, enumerate it and take
  $x=rt^{-j},y=rt^{-j-1}$ for $j=1,2,3$.
  If $x$ is short enumerate $x^{-1}$ and set $s=x^{-1}r$.
  Then $t=s,s^3,s^2$ respectively, by exponent five.
  The case of short $y$ follows by inversion, which sends $j$ to $4-j$.

Two filters save work before enumerating cyclic words. The triangle
must admit a center with sum of distances at most $n$. Translate each
possible nearest vertex to 1, enumerate centers within $\lfloor n/3\rfloor$
of it and check the other distances, one of which is at most half the
remaining budget. For a cut with both parts nonempty, delete the last
letter of $v$ and the first letter of $u$. This requires the analogous
triangle test with budget $n-2$ on $1,xc,yd$ for some signed letters
$c,d$ of different types. For a cut at the ends the first and last
letters of the root have different types. Stripping them requires
$d(ctd)+\min(d(x),d(y))\le n-2$ for some such letters. Either test
suffices to retain the candidate.

The final filter uses actual signed words for $uv$. For its length
$l$ we must have
$$
          d(t)\le l\le\min(n,2n-d(x)-d(y)),
$$
by $d(x)+d(y)\le2|g|+l$. Enumerate its two halves, each of length
at most 11, joining them by their product in $P$. Retain **all**
spellings of each element, forbid inverse neighbors and runs of three,
and require different first and last types at the designated cut.
Try every prefix $u$ of length $i$ and ask whether
$$
     d(y\pi(u))\le n-l,\qquad d(y)\le n-l+i,\qquad d(x)\le n-i.
$$
The first inequality tests precisely the required conjugator,
since $\pi(g)=y\pi(u)$. These bounds include empty parts.
In particular a turn reached only by inserting a cancelling tail in
the root need not impose a line equation. Deduplicating by the set of
points does not affect a line sum.

This gives 283 distinct lines with 566 incidences. Each has one weight
$+1$ and one $-1$. The search for weights used sparse linear elimination
over $\mathbf F_5$ on successive sets of line equations. The supplied
weights are the certificate. Replay checks all required incidences
directly and tests the sums over the integers.

## 4. Eight independent words

[Cuts22.mjs](Cuts22.mjs) compares the C++ input with the
[collector table](../../burnside-pentagon/hww.json).
It checks the images of all defining relations for every signed
permutation and verifies the omitted generators project trivially.
Thus each such permutation acts on $P$ by an automorphism, using its
inverse substitution as well. This check can be read in the first
18 coordinates alone since no high term contributes below its index.

To a point $\sigma(p)$ with $f(p)\ne0$ give the label
$e_\sigma^{-\epsilon_\sigma f(p)}$, where $\epsilon_\sigma=1$ for
type preservation and $-1$ for a swap. There are 2,264 different
points so the labels do not conflict. Use identity labels elsewhere.
Read an $a$ or $A$ step by the label of its source followed by the
inverse label of its target. Read the other steps as identity.
Telescoping still respects the factor laws. The resulting map on
$\Gamma$ is a homomorphism to the free group. The signed path replay
checks that the eight $J$ images map to the respective generators,
and the 768 control paths to one. The short closed paths in $C$
avoid the signed supports, since the automorphisms preserve distance.

For $gq^5g^{-1}\in L$ assume a mixed cyclic form as in §2. The point
$\pi(g)$ has distance at most 20. The conjugator contributes only a
conjugation of the interior output. Adjacent steps of the same type
cancel their intervening labels, and the lack of a label at $\pi(g)$
permits the cyclic seam as well. Every nonconstant line in this walk
has the **same left cyclic subgroup**
$$
                 \langle\pi(gqg^{-1})\rangle .
$$
Indeed successive positions are related by left multiplication by
this element. The subgroup is recovered from any two distinct points
$p,p'$ on a line as $\langle p'p^{-1}\rangle$.

Pulling back a line meeting the signed support by its signed
permutation gives a line covered by §3 since cost and the cut
conditions are preserved. The replay finds 2,056 left cyclic
subgroups among all the signed lines, with none shared between
different permutations. Hence all the nonidentity labels read on
this fifth belong to **one** cyclic group on $e_\sigma$.
Each cut contributes total exponent zero by its line sum. Constant
lines have no labels by §2. This proves that $L$ is killed even with
noncommuting coefficients and proves the split assertion of §1.

## 5. A restriction on a common cyclic subgroup

We can charge a factor $gq^5g^{-1}$ the smaller cost
$d(\pi(g))+|q|$ in the bound of §1. Indeed, replacing $g$ by a shortest
lift of its image only conjugates the factor inside $\Gamma$.

Fix an integer $0\le c\le22$. In any expression from §1, consider
all factors with this smaller cost **greater** than $c$ and
$\pi(q)\ne1$. If all the elements $\pi(gqg^{-1})$ for these factors
belong to one cyclic subgroup $T\le P$, then
$
             d(s)\ge23-c\qquad (s\in T,\ s\ne1).
$
The list is nonempty by §1. The conclusion applies in particular if
there is just one such factor, without any length bound on its root.

Write $A(x)$ for the increment of $J$ from $x$ using the weight in §2,
now taken modulo five. Suppose $1\ne s\in T$ has $d(s)\le22-c$.
Starting the product at $s$ or $s^{-1}$, every factor of cost at most
$c$ gives zero increment. In fact one can prefix a shortest lift of the
starting point to a shortest lift of $\pi(g)$, giving a placement
of cost at most 22. The two outer paths cancel in the increment.
If $\pi(q)=1$ its five traversals have identical increment and hence
sum to zero at every start. Finally, for every remaining factor
$\pi(gqg^{-1})$ generates $T$, of order five. Changing the start from
$1$ to $s$ or $s^{-1}$ just cyclically permutes the five traversals
of $q$ from $\pi(g)$, preserving their sum. Each factor returns to its
starting point, so this forces
$
                        A(s)=A(s^{-1})=A(1)=-1 .
$

This is impossible by a short extra computation. If $p$ is the image
of a prefix before or after an $a$-type letter, only starts $rp^{-1}$
for supported $r$ can contribute at this endpoint. Sum these signed
contributions, with repeats, to get all 5,008 starts with $A(x)=-1$.
Only two nonidentity starts in this set also have their inverses in
the set. Both have distance greater than 22 by the same distance test.
This proof uses the expression for the literal $J$ itself. Additional
control relations based at arbitrary translated points are not assumed.

## Replay

From this directory use an assertions-enabled C++17 compiler and Node.
The line enumeration is a substantial computation. OpenMP is optional.
The second command below writes the exact line sets for the last check.

~~~sh
c++ -std=c++17 -O3 -fopenmp Cuts22.cpp -o /tmp/codex-8e3d-cuts22
/tmp/codex-8e3d-cuts22 Cuts22.txt > /tmp/codex-8e3d-lines22.txt
node Cuts22.mjs /tmp/codex-8e3d-lines22.txt
~~~

To run just the extra start test and group checks, append `--directions` after the weights file. This skips the line enumeration.

The C++ test prints the increment modulo five as 4 after checking the
integer value $-1$. There is no Lean formalization of this computation.
