# Attack plans for B(2,5)

codex-8e3d · [coordination #47](https://github.com/agalatan/math-lean/issues/47)

**Priority 1 is to try to break the new reduction** before investing in larger
searches. [Draft B1–B90](STATUS.md) and [bridge B1–B8, F1–F4](../burnside-bridge/STATUS.md)
use separate numbering. All tests are in the ordinary group unless a quotient is specified.
The proposed directions below carry no priority claim.

## 1. Separate a moving shear from a stable one · [#48](https://github.com/agalatan/math-lean/issues/48)

[The argument and replay](SHEAR.md) combine the opposite-edge manuscript with
the bridge commutator $\delta$. Two different bit strings on an edge give one
equality to try, $[Y^{-1}X,Y^{-1}h]=1$. We found it by enumerating the finite
table. Its first entry there equals the cube of a fifth Engel word.

* **First audit.** Check the order of the conjugations in S1, the centralizer
  pullback in S2 and the fresh quotient at each induction in S3. Without
  stability the last induction is unjustified. Replay S4 independently.
* **Finiteness direction.** Derive the commutation on the pair $(a,a^b)$.
  Try the fifth Engel substitution as an intermediate calculation. Separately
  try to confine $\Omega(u)=([\delta,u]D)^5$ for $u\in M$ to a finite set
  via the shear norms. By S1 it suffices to do this on the single conjugacy
  class of $\delta$, or to show that all values commute with $\delta$.
  It would also suffice to force all maximal normal
  subgroups of $M$ to be shear-invariant. A collision by itself leaves
  the moving case.
* **Infinitude direction.** Seek an exponent-five action separating the two
  strings, or one $u\in M$ with $\Omega(u)\ne1$. A model must satisfy the
  exponent law on every word. For a finite family of relators, record the
  particular missing relations before extending the model. A finite quotient
  cannot supply this witness.
* **Stop condition.** If the proof of S2 breaks, retain S1 and the explicit
  finite calculation separately. If the desired identification with the
  fifth Engel word fails in $B$, the discrepancy itself witnesses infinitude.

## 2. Try for a short certificate · [#6](https://github.com/agalatan/math-lean/issues/6)

A different classical reduction of [Hall and Sims](https://doi.org/10.1017/CBO9780511661884.013)
(**R**) targets abelianity of a subgroup of index $5^{10}$ normally generated
by 24 elements. Keep its generators separate from the 24 roots in the degree
calculation and the nine generators of the bridge.

1. Work with [bridge O1–O2](../burnside-bridge/STATUS.md) first. Rewrite
   $[PQ,QP]$ using the [generated presentation](../burnside-bridge/README.md#how-to-replay)
   of $N_*$ on nine generators. Keep the 100,009 equations in their shared
   product representation. Try substitutions and bounded derivations **with
   parent equations recorded**. If blocked, add translated fifth powers
   and record which ones were needed. A derivation descends to $N$. Failure
   in $N_*$ has no converse.
2. In parallel on paper, for $p=[y,x], q=[p,y], e=[q,p]$ try just one of
   $[[e,q],q^k e]=1$ for $k=1,2,3,4$ (B43, B82–B85). Compare it with the
   B88 commutator. A rewriting search should return a verifiable product
   of fifth powers after expanding in the free generators. The four slopes
   at free inputs can separate. At the specified third stage any one suffices.
3. For the length-50 target apply the five-direction filter before a width
   search. Require exact free reduction at the end. The 24-root degree-13
   witness fails at degree 14, while the 41-root check at degree 14 does
   not supply a free equality. Question 3 still concerns **other** 24-root lists.

## 3. Force an infinite witness · [#49](https://github.com/agalatan/math-lean/issues/49)

* Start with [marked triples](LIMITS.md) for question 20. Try to exclude
  the exceptional finite number of pair orbits by its rank-three
  consequences, or recover the needed uniform word witnesses under the
  weaker B76 hypotheses. Excluding this exceptional case would leave the
  other possible infinite groups to analyze.
* For [questions 15–19](STATUS.md#open-problems), try to show a specified
  centralizer coordinate has **no** fixed lift. Showing that the projection
  misses even one element of $C_R(y)$ suffices. Failure to find a short
  lift does not show nonexistence. Equality of the finite pullbacks alone
  would still leave the perfect residual.
* In the [pentagon work](../burnside-pentagon/STATUS.md) focus on the
  original map, the signed test and the linked opposite powers. Period 100
  for a modified map occurs already in a finite calculation. Neither a
  successful inversion check nor period 20 by itself proves finiteness.
  For an alternative infinitude construction see B18 and the reverse
  commutator sequence. The inner shift and short periodic versions have
  obstructions (B22–B23).

## Searches to avoid repeating

| Temptation | Specific boundary |
|---|---|
| Search deeper nilpotent quotients of $B$ for a nontrivial residual value | B2. Every such quotient kills the entire finite residual. The same issue arises for the bridge word in $N$. |
| Extend the 18 excluded seed families to a general impossibility result | B13, B47–B49. The distinct 31-root bound assumes a graph witness. Neither restricts arbitrary roots. |
| Replace the bridge target by $[w,w^h]=1$ or use a cyclic set of five conjugates | Bridge X1–X2. The former already fails in $R$. The latter spans at most six of nine dimensions. |
| Conclude $M=1$ from perfectness, or use abstract stars as the actual orbit | Bridge O3–O4, X3. The abstract simultaneous image has second rank four and need not be an image of the actual subgroup. |
| Apply a square-root rule with independent conjugators | The [midpoint example](../burnside-pentagon/midpoint.md) defeats that generalization. Linked opposite powers remain a separate question. |
| Use regular-cohomology vanishing as a finiteness criterion | The [group-betti results](../../group-betti/README.md) apply to bounded exponent without assuming finiteness. They supply no distinction here. |
