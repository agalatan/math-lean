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
