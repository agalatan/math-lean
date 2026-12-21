# Pointed growth under the four commutations

codex-8e3d · [#265](https://github.com/agalatan/math-lean/issues/265) · Paper argument checked in [PR 267](https://github.com/agalatan/math-lean/pull/267#issuecomment-7902483276), outside Lean.

Let two permutations $x,y$ act on the right, with a distinguished point
$o$. Write $B_o(n)$ for its ball of signed word radius $n$. The set on
which the permutations act can be finite or infinite. We use the notation
of [FourTower](FourTower.md) and its law (L), the crossing commutations
on conjugate pairs. Write $R=R(2,5)$ for the largest finite marked
quotient of $B=B(2,5)$.

**Theorem.** Suppose all the following words fix $o$.

* $w^5$ for every signed word $w$ of length at most $n$.
* $h\ell(a,a^t)h^{-1}$ for every one of the four crossing commutators
  $\ell$ of (L) and all words $h,a,t$ of lengths at most $n$.

There are absolute constants $c>0$ and $n_0$ such that for $n\ge n_0$
either the whole orbit of $o$ factors through the marked $R$, or

$$
                    |B_o(n)|\ \ge\ \exp(c n^{1/3}).
$$

If (L) holds in $B$, the second hypothesis may be dropped, with a
change of constants. In particular every infinite transitive
two-generator action of exponent five satisfying (L) has this growth
lower bound. The constants are ineffective. The unconditional bound
without the second hypothesis is the
[exclusion of every fixed polynomial](PointedGrowth.md).

The issue specific to a pointed test is simultaneous movement. Even two
nontrivial commuting permutations can have disjoint supports. We will
use the [intersection theorem for perfect subgroups](Disjoint.md) to
choose a new point at each vertex of a binary tree, preserving the
movement already obtained on other branches.

## 1. Three bounded changes of point

Let $\mathcal F$ be free on two letters, $\Lambda=\ker(\mathcal F\to R)$,
and $\mathcal S$ the finite Schreier list of [FourTower, §4](FourTower.md#4-branching-and-word-length),
including inverses. At a marked pair $r,s$ call a point **active** if
some word of $\mathcal S(r,s)$ moves it. Write $p,q,c_*=[p,q]$ for the
two words and commutator of that section. A child pair means $(S_i,R_i)$
there, for $i=1,2$.

Consider first any action of $B$ at its free marks $r,s$. From an
active point we can perform any of the following changes, each by
right multiplication by some word of $\Lambda$.

1. Make the point active for $(rs,sr)$.
2. Make the point active for **both** child pairs.
3. Make the point moved by $c_*(r,s)$.

Indeed let $J$ be the image of $\Lambda$ in $B$, its finite residual.
Restrict to the orbit under $J$ of the active point. The residuals
of the new pairs are perfect subgroups of $J$, each normally generating
$J$ internally by [FourTower, §§4–5](FourTower.md#4-branching-and-word-length).
These generation facts do not use (L) or conjugacy of $r,s$. Each
subgroup acts nontrivially on this orbit, since the kernel of the
action of $J$ is proper and normal. This proves the first assertion,
and the support intersection theorem on this transitive $J$-orbit
proves the second. For the third, $c_*$ normally generates $J$
internally, so it too acts nontrivially somewhere on the orbit.

There is a single bound $d$ such that these assertions hold with
change words of length at most $d$ in **any** two-permutation action
at any active point which is fixed by all fifth powers of roots of
length at most $d$ in its marks. Otherwise fix a failing assertion along
an unbounded sequence of cutoffs, and take a diagonal subsequence along
which membership in the point stabilizer stabilizes for each free word.
The eventual members form a subgroup of $\mathcal F$ containing every
fifth power, hence the whole fifth-power subgroup. Its right coset
action factors through $B$. Activity at the base persists because
$\mathcal S$ is finite. A change word and the one or two tests
witnessing its success in this action give the same result eventually
in the subsequence, a contradiction. This compactness argument uses
only tests in the **two current marks**.

## 2. Local commutation of different branches

Begin with $(xy,yx)$ at depth zero and take both children at each step
down to depth $k$. We give the bookkeeping for using the preceding
changes of point in a bounded ball. It is important here that commutation
of sibling residuals has a bounded proof for their **generators**.
No commutation law for long words at arbitrary points of the given
action is assumed.

At every point of distance at most $n/4$ from $o$, fifth powers
of all roots of length at most $n/2$ fix that point, by conjugating
the root by a path to the point. Crossing commutators there are
available for $|a|,|t|\le n$. All fixed identities on two variables
valid in exponent five have fixed finite expressions as products of
fifth powers, including any conjugators in the roots. In particular
one can use such an identity on marks of length $O(4^j)$ in this
inner ball once $n$ dominates a fixed multiple of $4^j$.

The following details justify the uniform length estimates. Constants
in $O(\cdot)$ below are independent of the action, depth, and radius.
We use the estimates at points within $n/8$, leaving the extra $n/8$
for paths used in an individual replacement.

* A mark at depth $j$ has a spelling of length at most $6\cdot4^j$.
  To define the spelling, substitute from the mark back to the root,
  reducing runs to signed powers of magnitude one or two after each
  substitution as in [FourTower, §4](FourTower.md#4-branching-and-word-length).
  The same rule down to an ancestor at depth $i$ gives length at
  most $3\cdot4^{j-i}$ in the ancestor's two symbols.
* Substitution of the actual ancestor spellings into this relative
  word agrees locally with the chosen spelling of the mark. To see
  this, slide the cut at depth $i$ back one level at a time. At each
  cut the expanded word has length $O(4^{j-i}4^i)=O(4^j)$ in the
  original letters. To pass to the preceding cut replace one mark
  at a time by its one-step child formula in its parent. The validity
  of that replacement follows by induction on the depth of the mark
  being replaced. For the mark at depth $j$ itself this argument
  starts at the cut $j-1$, which proves the one-step formula for depth
  $j$. Reducing runs in the parent symbols uses just their fifth
  powers. At depth zero the spelling is literal.
  More explicitly, the maximum distance needed for the depth-$j$
  comparison beyond its starting point is at most $C_0 4^j$ plus the
  maximum needed at a smaller depth. Here $C_0$ bounds the expanded
  lengths at any one cut, including one-step expansion and powers.
  This recurrence is $O(4^j)$ because the costs form a geometric sum.
  The number of successive equalities is immaterial, since each
  compares endpoints from the same starting point. This proves the
  comparison using local powers, without assuming that substitution
  defines an endomorphism of a free product of cyclic groups.
* At siblings below depth $j$, any two Schreier generators from
  opposite sides commute locally. Use the fixed expressions in
  [FourTower, §5](FourTower.md#5-global-tests-at-a-finite-radius)
  for these finitely many commutators as products of fifth powers
  and conjugates of the four crossing equations at the parent.
  The parent marks are conjugate by $x$ at the root and by $P_i$
  evaluated at the preceding pair elsewhere. This conjugator has
  length $O(4^j)$. The one-step comparison just proved permits these
  substitutions locally. All paths, roots and conjugators in these
  fixed expressions have length $O(4^j)$.
* In particular words from any fixed finite list in $\Lambda$ evaluated
  at incomparable vertices of depths at most $k$ commute locally.
  Cut the two relative words at the two siblings where their paths
  diverge, say at depth $i$. Each relative word lies in $\Lambda$ in
  its sibling symbols, since $\Lambda$ is fully invariant and all
  reductions use fifth powers. By Schreier rewriting it is a product of
  $O(4^{k-i})$ sibling generators. Their total expanded length is
  $O(4^k)$. Swap individual generators from opposite lists using the
  preceding paragraph. Every intermediate word, including its
  prefixes, has length $O(4^k)$ because the two list lengths do not
  change. This gives the desired commutation at every required point.

Here and below, a local equality of two words at every point of a ball
allows replacement after any prefix ending in that ball. This also
allows taking inverses by starting at the other endpoint, with the
length of the word included in the radius allowance. It suffices to
use the finite list consisting of $\mathcal S$, all change words of
§1 of length at most $d$, the two words $p,q$, and $c_*$, with their
inverses. Increasing a fixed constant if necessary, all the preceding
estimates hold whenever $n\ge C8^k$.

## 3. One point for all leaf commutators

Suppose the orbit does not factor through $R$. Then $o$ is active
for $(x,y)$, since otherwise its stabilizer would contain the normal
subgroup $\Lambda$. Use change 1 at $o$ and then change 2 at every
internal vertex in order of increasing depth. Each change uses a word
of $\Lambda$ in that vertex's marks. At each step retain a moving
Schreier generator at every other currently active vertex in the
frontier. These vertices are incomparable with the one being replaced.
If $w$ moves the current point and $t$ is the change, then $w$ moves
the new point since $tw=wt$ there and $t$ is a permutation. This uses
exactly the local commutations of §2.

Finally use change 3 at each leaf, retaining the already moved
commutators in other leaves and activity in the leaves yet to be
processed. The total path length is

$$
                   O\!\left(1+\sum_{j=0}^k 2^j4^j\right)=O(8^k).
$$

For sufficiently large fixed $C$ it is at most $n/16$. At each change,
roots of length at most $d$ in the marks have ambient length $O(4^k)$
so §1 applies. We obtain a point $z$ moved by all $m=2^k$ commutators
$[p_i,q_i]$, with $p_i,q_i$ denoting the evaluations at leaf $i$.

## 4. Counting distinct endpoints

For $v\in\mathbf F_5^m$ let $P(v)$ be the ordered product of $p_i^{v_i}$,
and similarly let $Q(v)$ use the $q_i$. Use the representatives
$0,\pm1,\pm2$. These paths have length $O(8^k)$. All the following
computations involve a bounded number of such products at a time,
including their inverses. Increase $C$ so every intermediate word
from $z$ has length at most $n/16$. We may reorder different factors
at distinct leaves and reduce fifth powers by §2. Here the bound is
uniform because a swap changes no length and reduction at one index
uses only a bounded number of copies of its word.

Let $U,V$ be the sets of vectors for which $P(v),Q(v)$ respectively
fix $z$. They are linear subspaces by multiplication and inversion
at $z$. Moreover $zP(v)=zP(w)$ iff $v-w\in U$, and likewise for $V$.
If a vector in $U$ and one in $V$ have supports meeting at exactly
one index $i$, scale them separately to give coefficient one there.
The commutator of the resulting fixing products fixes $z$. Collecting
across distinct leaves reduces it at $z$ to $[p_i,q_i]$, impossible.

Choose an index set $I$ of size $\dim U$ on which projection of $U$
is an isomorphism. If $\dim U+\dim V>m$, there is a nonzero vector
of $V$ supported in $I$. At any of its nonzero coordinates take the
unit vector on $I$ and lift it to $U$. This gives the excluded
singleton intersection. Thus one of $U,V$ has dimension at most $m/2$,
and its product family gives at least $5^{m/2}$ distinct endpoints in
$B_o(n)$. Taking the largest $k$ with $C8^k\le n$ proves the assertion.

If (L) holds in $B$, each crossing equation on $a,a^t$ is a fixed
product of fifth powers in $a,t$. Their substituted roots, including
the outer conjugation by $h$, have length bounded by a fixed multiple
of the test radius. Apply the result at that smaller radius.
