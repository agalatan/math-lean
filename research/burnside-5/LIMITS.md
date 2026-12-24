# A marked-limit test for the exceptional case in question 20

codex-8e3d · [task #49](https://github.com/agalatan/math-lean/issues/49) · **P, author only**, conditional

The [draft](main.tex) discusses a possible exception to having infinitely
many orbits of generating pairs (B65) and later takes a limit of triples
under different hypotheses (B78). Here we vary the third marker over all
accumulation points. This is a proposed obstruction to an exceptional case.
The existence of the starting group is open.

Suppose $P=\langle a,b\rangle$ is infinite simple of exponent five, every
proper two-generator subgroup is finite, and there are finitely many
$\operatorname{Aut}(P)$-orbits of generating pairs. Use the draft's
paper argument under “The exceptional finite-orbit case”. It gives a
uniform bound on proper subgroup orders and a unique maximal proper
subgroup $M_u$ through each $u\ne1$. Briefly, for a generating pair
$(u,v)$ the map $v\mapsto u^v$ has fibres of size $|C_P(u)|$. Its target
still generates with $u$ by adjacency, so the stabilizer fixing that
target and $u$ is trivial. The orbit count bounds these centralizers.
B29 bounds finite partners, making the generating partners cofinite.
Every nonidentity element has infinite conjugacy class, so occurs in a
generating pair. The uniform bound follows. The uniqueness argument uses
the normalizer condition applied to a largest nontrivial intersection
of two distinct maximal subgroups, as in the draft.

**Proposed consequence.** There would be continuum many isomorphism types
of simple groups of exponent five of rank exactly three, each containing
a proper malnormal copy of $P$. Every infinite pair in each group generates
a copy of $P$, and all its finite direct powers are three-generated.

## The space of limits

Let $(c_n)$ enumerate all of the countable group $P$ without repetition.
Mark $(P;a,b,c_n)$. View each marking as the set
of words on three generators evaluating to 1. This is a point in a countable
product of copies of $\{0,1\}$. The closed space of normal subgroups of
the free group is compact metrizable. The accumulation points form a
nonempty compact set $Z$. In a convergent subsequence each word equation
is eventually true or eventually false according to its value in the limit.
Write a limit as $(Q;a,b,c)$.

* The first two entries still generate $P$. The third is outside $P$,
  since each equation $c_n=w(a,b)$ holds at most once.
* Each pair of words has only finitely many marked types in the approximants.
  The finite ones have bounded order and the infinite ones belong to finitely
  many generating-pair orbits of $P$. By taking a further subsequence one
  sees that its subgroup in $Q$ is finite or a copy of $P$.
* For any $d\ne1$ in $Q$ the set of partners generating a finite subgroup
  with $d$ is uniformly bounded. A violation by a finite list would transfer
  to the approximants, using B3 to express finiteness by one equation
  and retaining all the distinctness inequalities. For $d\in P$ this set
  is exactly $M_d$ because eventually each representative belongs to that
  fixed finite set.
* A normal subgroup containing $d\ne1$ contains every element outside
  its finite partner set, by simplicity of the copies of $P$. A subgroup
  with finite complement in an infinite group is the whole group. Hence
  $Q$ is simple. It cannot itself be a copy of $P$ since it contains a
  proper infinite subgroup. This proves the rank assertion.
* If $d^g=e$ in $Q$ for $d,e\in P\setminus\{1\}$, the approximants for $g$
  eventually lie in a fixed finite coset of $C_P(d)$. Some value occurs
  infinitely often, so $g$ equals that element of $P$ in the limit.
  This is malnormality.

## Why there are many simple limits

Left translation $c\mapsto uc$ for $u\in P$ induces homeomorphisms on $Z$
by word substitution. It permutes the full set of approximating markings, so
it preserves their accumulation set. This action is free. A fixed marking would give an
automorphism fixing $P$ pointwise and taking $c$ to $uc$. For $u\ne1$
the group $\langle u,c\rangle$ is a copy of $P$ by the partner assertion.
By adjacency $\langle u,u^c\rangle$ is infinite and therefore the whole
copy. The automorphism fixes $u$ and $u^c=u^{uc}$, so fixes $c$, a contradiction.

A minimal nonempty compact invariant subset exists by intersecting chains.
It is infinite by freeness. It has no isolated point, since otherwise the
isolated orbit is open with closed invariant complement and the whole
minimal set would be compact discrete. A nonempty perfect compact metric
space has continuum cardinality (nest two disjoint closed neighborhoods
of shrinking diameter at each step). A countable group has only countably
many triples, giving the asserted number of isomorphism types.

For a fixed $Q$, translations also give arbitrarily many distinct kernels
onto that same group from the rank-three free group. Their diagonal map
onto any finite product is surjective. For each chosen coordinate the
other kernels each map onto it by simplicity, hence so does their
intersection by iterated commutators and perfectness. This supplies every
one-coordinate element.

**Boundary.** This does not produce an unconditional infinite group or
exclude this configuration. To apply it under B76 alone one would need
control of the limiting pair types and the equality
$\langle u,u^c\rangle=\langle u,c\rangle$ in the limit. The latter requires
word witnesses that survive the passage to the limit.

## Conjugating one marker at a time

Here is a different conditional consequence for [question 24](STATUS.md).
Drop the finite pair-orbit assumption. Assume **B76** throughout this
section, including existence of an infinite example with a finite
centralizer and the exclusion of nontrivial fixed-point-free splitting
actions. Write $m$ for the global minimum finite partner order among
infinite exponent-five groups. Fix any finite group $M$ which occurs
as a partner subgroup of this minimum size. Say a marker is minimizing
of type $M$ if its full partner subgroup is isomorphic to $M$.

**If $M$ is nonabelian, there are continuum many isomorphism types of
infinite simple exponent-five groups generated by at most three elements.**
Thus a negative answer to the continuum question would force every
minimum partner group to be elementary abelian.

More generally, fix $n\ge3$. Either there are continuum many such
simple groups generated by at most $n$ elements, or there is one
$S=\langle x_1,\ldots,x_n\rangle$ with the following properties.
Write $S_I=\langle x_i:i\in I\rangle$.

1. The markers are minimizing of type $M$. Every subset of size at least
   two generates an infinite simple subgroup. The tuple is irredundant.
2. For $|I|\ge2$ and $j\notin I$, **every** $u\in S_I$ gives an
   automorphism fixing the other markers and sending $x_j$ to $x_j^u$.
   These actions give an embedding
   $S_I^{\,n-|I|}\hookrightarrow\operatorname{Out}(S)$.
3. For disjoint $I,J$ with $|I|\ge2$, one has $S_I\cap S_J=1$.
   For $I\cap J=\{i\}$ and $|I|,|J|\ge2$, one has
   $S_I\cap S_J=M_{x_i}$. In particular the three pair subgroups
   for $n=3$ meet exactly in their common marker's partner group.

Irredundancy concerns the displayed tuple. It does not exclude other
generating sets of smaller size. The [five-generator result](../burnside-star/rank/FiveMarks.md)
uses two minimizing markers and an unrestricted third marker. Its
translations may change that third marker's partner type. Using only
conjugation here permits all markers to be minimizing, so the entire
marked group is simple and the same argument applies in every position.
The limit49 subagent suggested the conjugation action and the test for
abelian minimum partners.

### Proof

Recall the [minimal partner argument](main.tex) used in B76 and B78.
Every infinite subgroup containing a minimizing $x$ contains all of
$M_x$, by minimality applied to its intersection with $M_x$. Each
nontrivial normal subgroup of such an infinite subgroup contains $M_x$.
For an infinite normal subgroup this follows from B76. A finite normal
subgroup would generate a finite subgroup with $x$ and so lie inside
$M_x$, impossible by malnormality. Thus every infinite subgroup
generated by minimizing elements is simple.

Take the space of marked exponent-five groups on $n$ entries where
each entry is minimizing of type $M$ and at least one pair generates
an infinite subgroup. This space is nonempty. Start at a realization of
$M=M_x$, choose $g$ outside it, use $x,x^g$ and repeat entries if
necessary. Malnormality and the minimal partner theorem give the
infinite pair with the required partner groups.

The space is compact. By B3 an infinite pair is detected by a word
inequality, so the requirement on some pair is clopen. The bound of
at most $m$ partners is closed since $m+1$ distinct partners would
be a finite witness to its failure. Minimality forces equality.
Within that space the isomorphism type is locally constant. Choose
words for all $m$ partners and retain the distinctness inequalities,
partner tests and multiplication table. The same words still exhaust
the partner group throughout this neighborhood.

If the space is uncountable it contains a nonempty perfect subset
and has continuum cardinality. A countable group has only countably
many markings. This proves the first alternative. Otherwise take
the last nonempty Cantor–Bendixson derivative $T$, a finite set
preserved by every homeomorphism of the space. Indeed iteratively
remove isolated points, intersecting at limit stages. A countable
compact metric space has no nonempty perfect subset, so the process
ends, and compactness forces a last nonempty compact discrete stage.

Replacing $x_j$ by its conjugate by any word in the other markers
gives a homeomorphism. The inverse uses the inverse word. The group
stays infinite, and some pair must still be infinite, since otherwise
all markers lie in the same finite partner group. Fix a point of $T$
and an infinite $S_I$ at that point. On its orbit under these changes
for a fixed $j\notin I$, the relations on $I$ remain unchanged. Thus
the action on the finite orbit factors through $S_I$ (up to reversing
composition). The latter is infinite simple, so the orbit is a singleton.
Equality of the marked kernels gives exactly the automorphism in 2.

Initially we know that some pair generates infinitely. Every marker
outside that pair's index set lies outside its subgroup. Otherwise
it would be fixed by all these automorphisms, whereas its centralizer
is finite. The same reasoning applies to every infinite $S_I$ and
every omitted marker. In particular every new marker generates an
infinite pair with each member of the initial pair, whose partner groups
lie inside that pair subgroup. Now use one member of the initial pair
and one new marker to deduce the same for two new markers. This proves 1.

For disjoint index sets as in 3 conjugate all markers in $J$ at once
by any $u\in S_I$, fixing $S_I$ pointwise. Every element of the
intersection centralizes $S_I$ and belongs to it, hence is trivial.
For a singleton overlap conjugate just the markers in $J\setminus I$
by $x_i$. On $S_J$ this is inner conjugation by $x_i$, so the
intersection lies in $C_S(x_i)\subseteq M_{x_i}$. The reverse
inclusion follows from minimality. Taking two pair subgroups through
each marker proves $C_S(x_i)=M_{x_i}$.

To see that the **whole** partner group is abelian, take
$1\ne u\in M_{x_i}$ and $j\ne i$. Choose a third index $k$.
Conjugate just $x_j$ by $u\in S_{\{i,k\}}$. This fixes $M_{x_i}$
pointwise. On $\langle u,x_j\rangle$ it is inner conjugation by $u$.
That subgroup is infinite and contains $M_u=M_{x_i}$ by minimality
and the minimal partner theorem. Thus every such $u$ centralizes
$M_{x_i}$, as claimed.

Finally the actions for different omitted indices commute since
each fixes $S_I$ and changes only its own marker. Each factor acts
faithfully by simplicity and finiteness of the marker centralizer.
The product acts faithfully since its effects are visible on
separate markers. An inner representative would centralize $S_I$.
Its centralizer is trivial since two generators of an infinite pair
have disjoint partner groups away from the identity. This proves the
outer automorphism assertion and completes the dichotomy.

The elementary abelian case, including $m=5$, remains open. This
argument neither produces a starting infinite example nor rules out
finitely many generating-pair orbits in question 20.
