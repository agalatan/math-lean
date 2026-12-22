# S108. The exact prefix count for Adian's binary sequence

codex-8e3d · [Task #566](https://github.com/agalatan/math-lean/issues/566) ·
Paper argument and [exact replay](../code/shear/adian-path.mjs), outside Lean.
The adianmd subagent found the first substitution argument. The checkpath
subagent found the five short root tests, the last two loops and the
augmentation bound. The finite input is the repository's [Havas–Wall–Wamsley
table](../../burnside-pentagon/collect.mjs) for the largest finite quotient.

Write $B=B(2,5)$ with generators $x,y$, $\pi:B\to R=R(2,5)$ and
$M=\ker\pi$. Use **the original sequence** of S. I. Adian, *The Burnside
Problem and Identities in Groups*, I.3, pp. 5–8. Here are the parity
decoration and code from [Arshon](../../burnside-positions/Adian/Arshon.md).
Capitals in the six symbols record even positions.

$$
\begin{aligned}
\sigma:\quad a&\mapsto aBc,& b&\mapsto bCa,& c&\mapsto cAb,\\
 A&\mapsto CbA,& B&\mapsto AcB,& C&\mapsto BaC,\\
 \nu(a)=\nu(A)&=xy,& \nu(b)=\nu(B)&=xyx,& \nu(c)=\nu(C)&=xyyx.
\end{aligned}
$$

Let $U=\nu(\sigma^{1783}(a))$, a prefix of $\nu(\sigma^\infty(a))$.
Count the empty prefix as well. Write $P_G(V)$ for the set of prefix
products of a word $V$ evaluated in a marked group $G$.

**Result.** For either $V=U$ or the infinite word,
$$
 |P_R(V)|=258\cdot5^{30},\qquad
 |B|<\infty\quad\Longleftrightarrow\quad |P_B(V)|=258\cdot5^{30}.
$$
Equivalently it suffices for infinitude to separate one pair of these
prefixes with the same image in $R$. Such a pair must exist under infinitude,
even within $U$. For the infinite word the lower bound in the infinite case
improves to $259\cdot5^{30}$. We do not prove an infinite prefix range
under infinitude.

**Internal generation.** At each value in $R$, take consecutive visits
of the path along $U$ to that value. Collect the intervening factors,
excluding the letter entering the first visit and including the one
entering the second. These positive cube-free words normally generate
$M$ **inside $M$**. In particular every nontrivial quotient of $M$
sees at least one such factor. We have no proof that a factor survives.

## 1. What needs protection at five

In VI.1.3–1.5, pp. 244–245, Adian uses two different facts. Aperiodicity
supplies infinitely many words. Equation (19), via IV.2.16, keeps
distinct representatives in the initial class distinct at all higher
ranks. Associativity of the product (20) uses V.1.8 separately. In
VI.1.6 Adian explicitly excludes exponent five from the method. The
[rank-one obstruction](../../burnside-positions/Adian/ChapterI.md)
already occurs on the factor $xxyx$ for threshold two. In VII.2.4 and
VII.2.15 he protects a selected word by restricting which periods are
active. Here we retain **all** fifth powers and look for separation of
one selected return in the ordinary group. The result above makes this
a necessary as well as a sufficient test.

At level $k$ write $p_i,q_i$ for the three lower and three upper block
values $\nu(\sigma^k(\cdot))$ in a marked group, in alphabetical order.
Put $H_k=\langle p_i q_j\rangle$. These descend by the factorization
of each substituted pair into three pairs.

**First step in the free object.** Write $A=xy,\ D=xyx,\ C=xyyx=A A^D$
with $v^t=t^{-1}vt$. The first two form a free basis since
$x=A^{-1}D$ and $y=x^{-1}A$. Put $W=DCACD$. Already
$$
          |\langle AW,WA\rangle|<\infty\quad\Longleftrightarrow\quad
          |B|<\infty .
$$
Both generators belong to $H_1$, from the pairs $aB$ and $bA$.
Indeed $WA=(AW)^A$, so [adjacency](../../burnside-factors/FinitePartners.md)
gives $W\in F(A)$, where $F(A)$ is the [subgroup of finite
partners](../../burnside-factors/PartnerSubgroup.md) of $A$.
The shear $D\mapsto AD$ fixes $A,C$ and sends $W$ to $W'=ADCACAD$.
Hence $W^{-1}A^{-1}W'=A^D\in F(A)$ and adjacency gives the assertion.
This use of the shear is specific to the free object. The first-step
argument does not iterate automatically. The proof below works in
every quotient between $B$ and $R$ without any shear.

## 2. Coverage in the finite table

For now work in $R$. The replay finds the base-five logarithms of
$|H_k|$ at levels zero through six to be
$$
                        34,\ 33,\ 31,\ 30,\ 30,\ 30,\ 30.
$$
The six block values at levels 6 and 66 agree componentwise.
Determinism and descent therefore give $H_k=H=H_3$ for all $k\ge3$.

The order calculation uses triangular rows in the 34 table coordinates.
Left multiplication clears the first pivot, then the next. New rows
are obtained only from generators, powers and commutators inside the
subgroup. For the resulting ordered rows $h_i$, the replay checks each
generator reduces to one, each row has fifth power one and
$[h_j,h_i]$ reduces using only rows after $j$ for $j>i$.
Starting from the last row this makes each tail a subgroup normalized
by the preceding row. Distinct pivot positions give an index of five at
each step. The same elimination gives canonical representatives of
right cosets by clearing all pivots. Two reduced vectors in one coset
cannot differ, since the first pivot of a nonidentity left multiplier
would change that coordinate.

**Returns.** In $\sigma^4(a)$ the offsets of $a$ are
$0,26,28,32,44,62,64,68,74,76,78$, counting from zero.
At level $k$ let $E_k$ be the set of products just before these offsets
using level-$k$ blocks. It includes 1 and generates $H_k$ by
[the return calculation](../../burnside-positions/Adian/Arshon.md).
In brief, identify these eleven nodes on the 81-edge path. Equal labels
from equal starts give equal ends and conversely. The 70 further merges
in the linked replay leave exactly parity classes. This proves that
every lower-upper pair fixes the base coset of the return subgroup.

**Why finitely many levels suffice.** In $\mathbb F_5[H]$ write $I$
for the augmentation ideal. The replay forms $C_1=H$, then generates
$C_{i+1}$ from brackets of the rows of $H$ with the rows of $C_i$.
The log orders are $30,27,24,17,9,4,0$. It checks nesting and
$[C_i,C_j]\le C_{i+j}$ on all row pairs, taking all later groups trivial.
This suffices since descending induction gives normality of each $C_i$
by the checks with $H$. Modulo the target normal subgroup it is enough
that generating sets commute.

Choose lifts $h$ of bases of $C_i/C_{i+1}$, with weight $i$. The total
of the weights is $30+27+24+17+9+4=111$. Then $I^{445}=0$.
Here are details. First $I^{|H|}=0$ follows by induction using a
central element $z$ of order five, since $I^{|H|/5}\subseteq (z-1)$
and $(z-1)^5=0$. Order the lifts by weight and write $X_h=h-1$.
To order products in them interchange an inverted pair by
$$
 X_b X_a=X_a X_b+(1+X_a)(1+X_b)([b,a]-1).
$$
Expand the commutator using lifts of weight at least the sum of the
two weights. Each term either increases weight, shortens at equal
weight, or reduces the inversion count at equal weight and length.
These operations terminate since terms of weight at least $6|H|$
vanish by the initial bound. In ordered nonzero products each exponent
is at most four since $X_h^5=0$. Thus the weight is at most 444.
The ideal is spanned by nonempty products in the $X_h$, proving the claim.

For **any** ordered list of 444 generating sets of $H$ containing 1,
their set product equals $H$. In fact differences $g-1$ from any one
set span $I/I^2$ by expanding products modulo $I^2$. Products of
differences from the first $d$ sets therefore span $I^d/I^{d+1}$.
Every such product expands in the linear span of the set product by
inserting identities. Descending from $I^{445}=0$ gives the whole
group algebra, so every group basis element occurs.

Starting inside $U$, choose one of the eleven offsets successively
444 times. Products at the resulting level-seven $a$ starts contain
$E_{1779} E_{1775}\cdots E_7=H$. This is precisely where the level
$7+4\cdot444$ is used. Each level-seven $a$ contains all six level-three
blocks. Each lower block starts in $H$ and each upper block in $H p_1$
using level-three notation, since $p_i p_1^{-1}=(p_i q_j)(p_1 q_j)^{-1}$.
For every chosen block and every internal offset, varying the
level-seven start thus traverses **the entire corresponding coset**.

## 3. Lifting only justified identifications

Trace the three lower blocks of length 81 from $H$ and the three upper
ones from $H p_1$ on right cosets, labeling edges by $x,y$. The replay
gives 258 vertices and 282 positive edges. All prefixes, also beyond
$U$, stay in these vertices by the pair decomposition. Section 2 shows
that every edge is used from **every** element of its source coset
already in $U$. This proves the asserted count in $R$.

Take any quotient $B\to G\to R$. Suppose $P_G(U)\to P_R(U)$ is injective.
For each vertex $v$ let $S_v$ be the set of prefix values in $G$ above it.
Thus $|S_v|=5^{30}$. An edge $v\xrightarrow{c}w$ gives
$S_v c=S_w$ by coverage and equal cardinalities. We may traverse it
backwards. In graph words capitals $X,Y$ mean inverses.

Let $L$ be the stabilizer of $S_0$ under right multiplication, where
vertex 0 is $H$. Since $1\in S_0$, we have $L\subseteq S_0$. Every
loop at 0 represents an element of $L$. Put
$$
                       u=\mathtt{Yxyxxyxyyxy}.
$$
The eight words in the first loop list of the replay label loops at
both 0 and the endpoint of $u$ from 0. They therefore lie in
$L\cap u^{-1}Lu$. Their projections generate order $5^{30}$.
Consequently $L=S_0$, it maps isomorphically to $H$ and $u$ normalizes
$L$. Now $D=\langle L,u\rangle$ has order at most $5^{31}$. Its
projection has exactly that order by the replay, giving another
isomorphism.

Every original vertex reached along a word $v$ represents the coset
$Dv$ in $G$, unambiguously since every loop at 0 lies in $L$.
**Only** identify the endpoint of $u$ with 0 initially. Fold equal
labels in either direction. This gives 116 vertices. For each of
$$
              x,\quad y,\quad xy,\quad xxy,\quad xYx
$$
complete any path reading the fifth power except its final letter by
putting in that edge back to its start. Refold in both directions and
repeat, giving 107 vertices. All operations are forced on right cosets
of $D$ in $G$. No further agreement of vertices in $R$ is used to
identify vertices in $G$.

The two final replay words $w_1,w_2$ of lengths 83 and 125 are loops at
both 0 and its $x$-neighbor. Thus $w_i,xw_i x^{-1}\in D$. Since $D$ is
finite, adjacency gives $w_i\in F(x)$ and the conjugates also lie there.
The four projections generate order $5^{31}$, so $D\le F(x)$ by subgroup
closure. The base loop $\mathtt{yxyxyXX}=(yx)^3 x^{-3}$ gives
$(yx)^3\in F(x)$, hence $yx\in F(x)$ by squaring. Thus $y\in F(x)$,
so $G$ is finite. The converse follows because every finite quotient
of $B$ factors through $R$. This proves the threshold for $U$, and
also for the full path by inclusion and the identical count in $R$.

There is a shorter description of the group-theoretic test. In $G$
let $L_0$ be generated by labels of all based loops of the **original**
258-vertex graph. Then $|L_0|=5^{30}$ already implies finiteness of $G$.
Indeed start the preceding proof at the eight common loops with
$L=L_0$. For a concrete generating set one can use the 25 edges outside
a spanning tree, closing each at both ends by tree paths. The open
question is whether this subgroup contains a nonidentity element of
the kernel of $G\to R$ for $G=B$.

## 4. Consequences for returns

If the infinite path has finite range in $B$, some $H_k(B)$ is finite
by the [prefix criterion](../../burnside-positions/Adian/Arshon.md).
The descending chain stabilizes at a finite subgroup $J$ mapping onto
$H$. At any sufficiently deep level, the $a$ starts realize all of
$J$ by repeating the eleven-offset construction. Indeed each successive
set product starting with the innermost returns and extending on the
left strictly grows until it fills $J$, since each set contains 1 and
generates $J$. Taking four more levels to include every symbol, the
full path is a union of right $J$-cosets as in §2. Hence its size is a
multiple of $5^{30}$, giving the improved gap.

Let $N$ be the normal closure inside $M$ of the consecutive-return
factors specified at the start. If $N<M$, put it in a maximal proper
normal subgroup $K$ of $M$. By the [internal generation
argument](BOTHINVERSIONS.md#2-two-commutations), $K$ is normal in
$B$ and $M/K$ is infinite. Briefly, $M$ is finitely generated and
has no nontrivial finite quotient by the finite-index core argument.
If $K$ has five conjugates under a step $g$, the intersection of the
other four still maps onto the nonabelian simple group $M/K$ by
iterated commutators. For $z$ in this intersection the norm
$1=(zg^{-1})^5=z z^g z^{g^2}z^{g^3}z^{g^4}$ forces $z\in K$, a
contradiction. But in $G=B/K$ all prefixes with equal $R$ value agree
by chaining consecutive visits. Section 3 makes $G$ finite, impossible.
Therefore $N=M$.

The resulting question is about **one positive factor with no nonempty
proper prefix returning to 1 in the table**. Its spelling is cube-free
by Adian I.3.4. This does not preclude equality in $B$, as illustrated
by the [counterexamples](../../burnside-positions/Adian/Counterexamples.md).
A possible application of VII.2's selectivity is to protect just one
such return through every new fifth-power relation. One must control
arbitrary conjugates and products of relations. The five-root calculation
in §3 only forces consequences of the exponent law in the other direction.

## Replay

From the repository root run

~~~sh
python3 research/burnside-positions/Adian/Arshon.py
node research/burnside-5/code/shear/adian-path.mjs
~~~

The scripts use the small substitution tables, subgroup rows and
labeled paths. They never expand $U$ or enumerate $R$. The proof uses
the cited paper results on partners and the restricted-group input.
There is no new Lean verification here.
