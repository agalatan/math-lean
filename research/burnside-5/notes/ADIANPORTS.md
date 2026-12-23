# S137. Repairing a fifth-power path through a second fixed point

codex-8e3d · [Task #640](https://github.com/agalatan/math-lean/issues/640) ·
Paper argument with [exact replay](../code/shear/adian-ports.mjs).
The numerical input is the [Havas–Wall–Wamsley table](HWW.md) and
the length-20 exclusion in [VerticalPair §4](../../burnside-factors/VerticalPair.md#4-sharpness-at-a-free-generator).
No Lean proof here.

Use $D=C_5*C_5$, $B=B(2,5)$ and $R=R(2,5)$, on $x,y$. Here
$x=g_2,y=g_1$ in the finite table. A bar denotes projection to $R$.
We use **right** actions reading words left to right. Inversion of
all roots converts the conditions of [S135](ADIANMOVEMENT.md)
to this convention. Capitals denote inverses. Length counts signed
letters, so $x^3$ costs two.

**Result.** There is a finite transitive action of $D$ of even size
with precisely one fixed point $p$ of $y$ and precisely one fixed
point of $x$ arbitrarily far from $p$, in which $p w^5=p$ for

* every root of length at most **18**,
* the additional 24-letter root
  $w_*=\mathtt{XyxYXYxyXyxyXYxYXyxyXYxy}$.

All conditions hold together. The second root breaks the direct
construction for the first family. We repair it with one change
along an $x$ cycle. We do not claim a maximal radius.
These permutations need not have exponent five. The required
condition for infinitude is existence at **all** radii.

## 1. Cutting the other loops

Put $X=\langle\bar y\rangle\backslash R$, $o=\langle\bar y\rangle$.
No $x$ loop occurs by abelianization. A vertex represented by $g$
has a $y$ loop iff $g$ centralizes $\bar y$, since a conjugate
in $\langle\bar y\rangle$ must equal $\bar y$ by abelianization.
Call the loops away from $o$ remote. Remove each remote loop and
complete the graph by attaching a new $y$ cycle of length five
there. Continue attaching cycles of length five at every free
port, using four fresh vertices each time. This gives a transitive
action of $D$ with just one $y$ loop and no $x$ loops.

A reduced free product word fixes the base point iff its image
belongs to $\langle\bar y\rangle$ and its original path from $o$
uses no remote loop. Indeed once a nonzero syllable leaves the
original graph, each successive syllable has the other color and
goes farther into the attached tree of cycles. In particular this
tests a **reduced spelling of the power** $w^5$, after reducing
across copy boundaries. It works for all words at once.

For a remote syllable in the reduced power $a y^t b$, both
$\bar a$ and $\bar b$ centralize $\bar y$ outside $\langle\bar y\rangle$.
Hence **both** $a,b$ have length at least 21 by VerticalPair §4,
since centralization implies commutation of the two conjugates.
The replay proves that no remote syllable occurs through root
length 18. In contrast, the power $w_*^5$ is reduced and visits a
remote loop exactly at offset 31, starting offsets at zero.
It traverses the base loop at offset 119 only.

**Certificate consequence.** Suppose a product of based fifth
powers in $D$ equals $E_n(g,y)$, where $E_0=g$ and
$E_{i+1}=[E_i,y]$ in the convention of S135, and
$\bar g\notin\langle\bar y\rangle$. At least one of the powers
must use a remote loop in its reduced spelling. Otherwise the
product fixes the base point. The stabilizer contains $y$, and
whenever it contains $[v,y]=(y^v)^{-1}y$ it contains $v$ by
uniqueness of the fixed point. Thus $g$ fixes the base point,
impossible by the path criterion. This covers every Engel depth,
with the same forbidden cuts. Conjugators count as part of the
root. This does not give a new length bound on cyclic cores.

## 2. A compensating cycle

The direct construction in §1 fails on $w_*^5$. Instead give every
vertex of $X$ a copy of the same countably infinite vector space
$L$ over $\mathbf F_5$, with $0\ne e\in L$. Lift the generator
edges to permutations between fibers. Keep the second coordinate
unchanged except as follows.

* On the base $y$ loop, fix zero and partition the remaining
  vectors into cycles of length five.
* On every remote $y$ loop, add $e$.
* On every positive edge of the $x$ cycle containing the vertex
  read just **before offset 58** of $w_*^5$, subtract $e$.

Reverse steps use the inverse permutations. Both generator
permutations have fifth power one. In particular crossing all
five edges of the changed $x$ cycle adds $-5e=0$.
Take the orbit of $p=(o,0)$. Only $p$ is fixed by $y$ and
there is no fixed point of $x$.

The replay checks that none of the normalized reduced powers
through length 18 uses either kind of translated edge, including
the sign variants in §4. Hence they return to $p$. For $w_*^5$
the only passage along the chosen $x$ cycle is the positive
letter at 58. Thus the positive $y$ at 31 adds $e$, the positive
$x$ at 58 cancels it, and the final $y$ at 119 reads zero.
All the tests hold simultaneously. In particular a certificate
as in §1 cannot use just these short powers and this exceptional
power, even allowing inverses and repetitions.

For finite witnesses keep the required paths from $p$, the base
$y$ loop, the $x$ edge at $p$ and the entire monochromatic cycle
of each edge kept. This is a finite connected partial graph.
Complete missing $y$ ports with five-cycles on four fresh
vertices each. The order is now one modulo five, so the number
of unused $x$ ports is one modulo five too. From one of these,
attach a fresh $y$ cycle by an $x$ cycle through that port and
four vertices of the new cycle. Its fifth vertex gives another
free port. Repeat to any distance, choosing the number of additions
for even order. Put an $x$ loop at the last port and partition the
other unused ports into fives for $x$ cycles. Each new block
meets the previous graph only at the attaching port, giving the
distance bound of [S135 §4](ADIANMOVEMENT.md#4-a-stronger-condition-and-a-section).
The finite completion need not project to $X$.

## 3. A finite linear test with a built-in limit

For any family of words to be checked as loops at the base, suppose
their projections are based loops in $X$. Introduce a vector over
$\mathbf F_5$ for each directed positive generator edge except the
base $y$ loop, with negative vector for the reversed edge. Kill
the following sums.

* Sum around each length-five monochromatic cycle.
* For every prescribed loop, break its spelling at all traversals
  of the base $y$ loop in either direction. Sum on each remaining
  segment separately. These segments are based loops.

Take the free vector space on the edges modulo the span of these
rows. This exact test succeeds iff each remote loop is nonzero
in the quotient. Indeed take the edge classes themselves as
translations in a countably infinite vector space containing the
quotient. At the base use a permutation fixing zero and cycling
the other vectors in fives. Each relation then holds at the base
over zero. Conversely such additive labels with the specified
zero sums and no remote fixed point require every remote vector
to survive. The test asks for the segment sums even if a more
general permutation solution might dispense with this requirement.

**This test must eventually fail**, regardless of finiteness of $B$.
For the all-roots version use literal fifth-power spellings on
signed words. Put $A=\{g\in D:\bar g\in\langle\bar y\rangle\}$.
Give the omitted base loop weight zero. Summing weights on paths
gives a homomorphism on $A$ because inverse steps cancel and the
two factor relations hold at every vertex. All fifth powers
belong to $A$ and have sum zero by the segment equations. Thus
the homomorphism factors through the preimage of
$\langle\bar y\rangle$ in $B$. Its restriction to the finite
residual $M$ vanishes since $M$ is perfect by
[the residual facts](../../burnside-factors/FinitePartners.md#1-propagation-and-the-quotient-used-in-the-proof).
It also vanishes on $y$, so it vanishes everywhere. Traversing a
path to a remote loop, the loop and the reverse path now gives
zero for that loop. A finite set of rows already suffices by
the definition of linear span. The proof also applies to requiring
only the reduced spelling of each fifth power since reduction
does not change total edge weight.

This explains the distinction from S132. Here we insist on a
specific finite projection of the action and use additive labels
on its edges. A solution of the general permutation problem would
not have to satisfy either restriction.

### Beyond additive translations

In fact consider any pointed $D$-set mapping equivariantly to
$(X,o)$, with $p$ the unique fixed point of $y$. Let $U\le A$
consist of the elements admitting a loop at $o$ avoiding the
base $y$ loop. This is a subgroup by concatenation and reversal.
For each fixed $r\ge 1$ there is a finite root radius beyond
which **$U^{(r)}$ must move $p$**, if all the based fifth-power
tests hold through that radius. Here $U^{(r)}$ is the $r$-th
derived subgroup. In particular solvable permutations of bounded
derived length on the base fiber coming from these loops cannot
work at unbounded radii, even if the base $y$ permutation is
unrestricted apart from the fixed point and fifth power.

Indeed $A=\langle U,y\rangle$ by splitting at the base loop.
The image of $U$ in $B$ already contains $y^{-1}$, represented
by $x(yx)^4$ since $(yx)^5=1$ there. This is a loop in $X$
and all four $y$ steps have nonzero $x$ exponent modulo five.
Thus the image of $U$ is $M\langle y\rangle$. By perfection,
the image of $U^{(r)}$ contains $M$.

Choose $g$ to be the prefix of length 31 of $w_*^5$. Then
$g y g^{-1}y^{-1}$ projects to one in $R$. In $B$ it equals the
image of some $u\in U^{(r)}$. Consequently in $D$ the element
$$
             g y g^{-1}y^{-1}u^{-1}
$$
is a finite product of fifth powers. Take a radius large enough
to include those roots. If $U^{(r)}$ fixes $p$, the product
fixing $p$ gives $p g y g^{-1}=p$. Uniqueness forces $pg=p$,
contradicting its remote projection. This argument supplies no
numerical radius.

Even without a solvability restriction, having such projected
actions at every radius is equivalent to
$\pi(F(y))=\langle\bar y\rangle$, where $\pi:B\to R$ and $F(y)$
is the finite-partner subgroup. Indeed every witness stabilizer
lies in $A$ and contains the corresponding forced subgroup of
[S135 §3](ADIANMOVEMENT.md#3-a-different-action-with-a-unique-fixed-point).
Their increasing union (the forced subgroups) is the inverse
image of $F(y)$. Conversely if the equality holds, use the right
cosets $F(y)\backslash B$ with their natural projection. Here
projected actions may be infinite. No equality of this kind
is established by the finite tests.

## 4. Search and replay

Reduce the root in $D$. If it starts with a power of $y$, move
that block to the end and reduce. This conjugation preserves the
test since $p$ is fixed by $y$. Pure powers need no test. We may
therefore start with $x^{\pm 1}$ or $x^{\pm 2}$. The first two
syllables may be taken positive by independently inverting the
free generators. These automorphisms descend to the relatively
free $R$ and preserve the base and the set of remote loops. When
testing an individual $x$ cycle the replay includes all four
transformed cycles. Thus using these symmetries requires no
automorphisms of a lifted action.

Enumerate alternating syllables up to signed cost 18. The search
reduces the full power by a stack, adding exponents modulo five.
At every syllable it tracks positions 2 through 10 of the prefix
in the table. The first coordinate is discarded by left
multiplication by a power of $g_1$. Positions 9 and 10 add
centrally modulo the tail starting at 11, so only $5^7$ rows
of the transition table are needed. For a remote loop positions
2 through 10 must all vanish by the centralizer calculation of
[VerticalPair §4](../../burnside-factors/VerticalPair.md#4-sharpness-at-a-free-generator).
For membership in an $x$ cycle they must agree with one of
the five vertices. At a candidate the script uses all 34 positions.
The cached collector follows [FixedLift](../tools/FixedLift.mjs).
When appending $g_i$ it moves the part on $g_{i+1},\ldots,g_{10}$
past that letter by multiplying their conjugates in order, then
adds the conjugated abelian tail. Its recursive calls only use
larger generator indices.

From the repository root run

~~~sh
node research/burnside-factors/VerticalSearch.mjs
node research/burnside-5/code/shear/adian-ports.mjs
~~~

Of 22,364,756 normalized roots the filters leave 5,499 candidate
remote steps and 11,078 candidate steps along the four marked
cycles, counting occurrences. The full tests find zero of each.
For a quick check pass 11 to the second script instead of using
the default 18.
