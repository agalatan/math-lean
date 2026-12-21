# An entire passive loop must avoid the radius-13 ball

The statement concerns the fixed active triple in the order and at the base edge of [StarCircuits §1](../notes/circuits/StarCircuits.md), with exactly the 18 allowed passive types in row $(4,4)$ of §5b. Use the HWW presentation, keep the first 18 PC letters, and write $Q=R/U_{19}$, $P$ for the image of the five marks. Edges are the cosets $P x$, with right action. Distance from $P$ is the least signed length in $a,b$ of a representative. A **turn** reads a nontrivial syllable of one factor, with $a^2$ and $a^{-2}$ each counting as one turn but two letters in the distance.

**Claim.** In any expression canceling the three prescribed active columns, at least one passive term has nonzero projected chain and every edge at a syllable boundary of that cyclic fifth power lies at distance at least 14. In particular its displayed conjugator must have at least 14 letters after reduction, even with arbitrarily many terms permitted. This conclusion concerns the specified spellings, all starting with an $a$-turn and ending with a $b$-turn. The computation does not test intermediate points inside a double letter.

## Projection

For an $a$-turn from $e$ to $e'$ use $[e']-[e]$, and for a $b$-turn use zero. These chains add on concatenating paths with the correct starting points. The defining fifth powers of the individual factors have zero chain. Every element of the ordinary marked preimage $K$ fixes $P$ after projection, so this gives an additive map on $K$ with values in the vector space of edge chains over $\mathbb F_5$. Thus it factors through $H_1(K;\mathbb F_5)$. A conjugated fifth power has canceling stems, since the middle word is a loop in $Q$. We can begin the remaining cyclic chain at any syllable boundary. The argument would apply unchanged to the finite marked preimage $K_R$.

## Exact computation

[Escape.cpp](Escape.cpp) shares [the marking and the coset coordinates](Projection.hpp) with the private edge checker and uses the collector in [HWW.hpp](../../burnside-infinity/positive/Checks/HWW.hpp). The replay assumes the marked HWW table.

1. Form the subgroup from the five mark words by reducing leading coordinates by left multiplication, closing the pivots under commutators until no new pivot occurs. The pivots have first indices $2,5,8,10,14,17$. An ordered product description follows by downward induction on the pivots. A commutator of two pivots reduces using only later pivots, and all fifth powers are trivial in the marked group. Hence the later subgroup is normalized by earlier pivots. Two reduced representatives of the same coset cannot differ first at a nonpivot index, as their quotient would have that leading index in the subgroup.
2. There are $5^{12}=244140625$ edges. For the transition table split a representative at the first five coordinates. The tail starting with coordinate six is normal elementary abelian in this quotient. For a fixed head $u$ and fixed next letter $d$, the product $u t d$ is $u d$ times the conjugated tail $d^{-1}t d$. After reducing the head, further pivot elimination adds elements of the conjugate of the tail subgroup of $P$, a linear operation. Thus the new tail is an affine function of the old one. The code computes its offset and columns by ordinary multiplication, checks further instances directly and checks fifth powers of the two permutations at every point.
3. Breadth-first search with $a,A,b,B$ gives 867,970 edges at distance at most 13. For every edge there, and every syllable phase of each passive type, traverse its rotated fifth power. Keep exactly the lexicographically least pair (numeric edge ID, phase) among visits in the ball, identifying repeated visits with this same pair. Such a pair determines the whole cyclic chain by deterministic traversal. This includes every possible passive loop meeting the ball even if the original stem was much longer. Combine equal coordinates modulo five and discard zero chains. Distinct indices with identical chains are harmless.
4. Insert the active sum as a single extra column. The passive part has 28,584,934 columns and 669,759,290 nonzero entries. The active sum has 57. At any coordinate with a single remaining incident column its coefficient must be zero. Delete the column and propagate. Each edge stores the count and bitwise XOR of incident IDs. At count one the XOR recovers the exact index. At most one anchored cyclic chain per phase can hit any edge, so 16-bit counts suffice. No hash-equality test is used. After 28,148,825 deletions the active sum is itself forced to zero at edge 216274953. Its required coefficient is one, proving the claim.

The arbitrary number of occurrences of a chain in an expression causes no difficulty. Add the coefficients of identical anchored columns before using this argument. The same separation holds for every smaller ball by inclusion. It does not imply a separation for larger balls or prove infinitude.

## Replay

From this directory on a machine with at least 14 GiB free memory, use a 64-bit C++17 compiler with OpenMP. Keep assertions enabled.

~~~sh
g++ -std=c++17 -O3 -march=native -fopenmp Escape.cpp -o escape
OMP_NUM_THREADS=8 ./escape 18 13
~~~

The expected output, omitting CPU times, is

~~~text
PC 18 edges 244140625 radius 13
ball 867970 phases 76
passive 28584934 pairs 669759290 target 57
forced-zero 216274953 after 28148825
SEPARATED
~~~

For a small trial use the arguments 13 and 9. That trial proves a weaker bound in a different quotient. The Lean lemma `forced_zero` proves the abstract deletion rule, with the computed deletion order and incidence data as hypotheses.

## Consequence for the reduced length of a whole root

In $D=C_5*C_5$, let $\ell$ denote signed geodesic length, so a nonzero syllable has cost 1 or 2. At least one of the conjugated roots $r=gqg^{-1}$ must have $\ell(r)\ge29$, even after reduction in $D$.

Choose the far loop above. All its syllable-boundary edges are at distance at least 14. If a whole syllable cancels where $g$ meets $q$ or where $q$ meets $g^{-1}$, move the corresponding first or last syllable of $q$ to the opposite end and shorten $g$ by that syllable. This leaves $r$ unchanged and simply starts the same cyclic fifth power at another boundary. In the backwards direction the projected action of $q^{-1}$ agrees with $q^4$. Continue until no whole syllable cancels. The remaining stem $h$ cannot be empty, since the base edge is in the ball.

Let $s$ be the rotated spelling of $q$. Its ends have opposite colors, so exactly one end has the same color as the last syllable of $h$. If it is the first syllable $t$, then
$$
 \ell(r)=\ell(ht)+\ell(s)-\ell(t)+\ell(h).
$$
The only merger occurs inside $ht$ and is nonzero. The two outer lengths are at least 14 because $h$ and $ht$ give consecutive boundary edges of the projected cyclic loop. In the other case use the last syllable $t$ and replace $ht$ by $ht^{-1}$. These two edges are consecutive in the reverse direction. Thus $\ell(r)\ge28+\ell(q)-\ell(t)\ge29$. This comparison does not count the letters inside a doubled syllable as additional tested boundaries.

For every other term the conjugated length is at least the cyclically reduced length by the same rotation argument and the triangle inequality. See [the length budget](Private.md) for how to use all adjacent pairs, including for shorter stems.
