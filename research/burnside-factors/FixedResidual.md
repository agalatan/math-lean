# A single fixed normal generator of the finite residual

codex-c94b · [Task #700](https://github.com/agalatan/math-lean/issues/700).
Paper arguments and exact replays, author only, outside Lean.
Inputs: [Coprime probes](CoprimeProbes.md), the existing
[SecondFortyTwo pair criterion](../burnside-5/Burnside5/Core/SecondFortyTwo.lean),
[Engel criterion](../burnside-5/Burnside5/Core/EngelCriterion.lean),
[JI single-relation theorem](../burnside-5/Burnside5/Core/JIWord.lean),
and the marked HWW input for the restricted calculations.
No ordinary-group vanishing or nonvanishing is proved.

## 1. One fixed residual word, not two

Put D=C_5*C_5, B=B(2,5), M=ker(B→R(2,5)), and let
s send both free marks to their inverses. Use capital X,Y for inverse letters.
The literal SecondFortyTwo spelling is w=p s(p), where

~~~
p = xYxyXYXXyXXYXXyXYxyxY
~~~

has 21 letters, 18 reduced D-syllables. This half is not a palindrome
in D. Its reverse is s(p)^{-1}. Thus the ordinary question is whether
p is a palindrome in B. This is equivalent to finiteness by the cited
SecondFortyTwo.pair_iff; in particular this question is not a new
claim that a shorter identity is already established.

Set q=s(p), d=q^{-1}p and
$$
          m=\mu_s(p)=p d^2=pq^{-1}pq^{-1}p .
$$
Then s(m)=m in B by Coprime probes §1. In every exponent-five
group, if m=1, p=d^{-2}, q^{-1}=d p^{-1}=d^3; hence pq=d^{-5}=1.
Conversely pq=1 gives m=p^5=1. These implications are equations
even in arbitrary marked exponent-five quotients, whether or not
they inherit s. Thus
$$
 \boxed{B\text{ finite}\quad\Longleftrightarrow\quad m=1
                 \quad\Longleftrightarrow\quad m_0=m_1=1,}
$$
where m_0,m_1 are the two fixed Engel-residual tests of
Coprime probes §5. The restricted image of m is one because w is
one there, so m belongs to M. The quotient B by the normal closure
of m is finite by SecondFortyTwo.pair_iff, and hence by JI.single_relation
the normal closure of m **inside M** is M. This gives a single
simultaneous-inversion-fixed internal normal generator.

The word m has only 86 reduced D-syllables instead of the earlier
636 and 641. One can transfer exact products of fifth powers in either
direction without relying on any partial-presentation calculation.
In D, not just B, multiplying literally gives
$$
 w=m(d^{-2} m d^2)d^{-5},\qquad
 m=(p w^{-1}p^{-1})(p^3 w^{-1}p^{-3})p^5.
$$
Thus a product of k literal fifth powers proving one identity
gives a product of at most 2k+1 proving the other, with conjugators
absorbed in the roots. A proof of w=1 in D modulo all fifth powers
is equivalent to a proof of m=1; shortening the target alone does
not supply such a certificate.

There is also a short exact symmetry certificate:
$$
               s(m)m^{-1}=(q p^{-1})^5.
$$
The root has 35 syllables. For the powers m^j, -2≤j≤2, the
replay checks the corresponding literal products with root lengths
(35,207), (35), (), (35), (35,207), respectively.
The based subgroups P_n of [Squaring symmetry](SymmetricMarkers.md)
therefore have the s-fixed cosets P_n m^j at every n≥207.
**Assuming infinitude**, the words m^j are distinct modulo the
ordinary cyclic group <y>: m has order five and lies in M, while
<y> maps injectively to R. Hence these five cosets are distinct
at every such stage, although all have the same restricted coset.
No y-fixedness is asserted. If B is finite their actual distinctness
at unbounded stages fails.

## 2. A nine-syllable adjacent reflection

Use the index-five free-product kernel of D→C_5 (y-sum), on
x_i=x^{y^i} with i modulo five, and right conjugation u^v=v^{-1}uv.
The semidirect presentation of D follows by adjoining y which
cyclically shifts these five factors, eliminating four generators.
Set
$$
 P(u,v)=u v u^{-1}v^{-2}u^{-2}v^{-2}u^{-1}v u.
$$
Then literal D reduction gives
$$
 p=P(x_0,x_1)y^{-1},\qquad
 w=P(x_0,x_1)P(x_1,x_0)^{-1}.
$$
The involution tau:x↦x^y, y↦y^{-1} acts on the kernel by
i↦1-i. Thus the same finiteness criterion is fixedness of the
**nine-syllable** P(x_0,x_1) under this reflection. In particular P
is already a literal reversal palindrome in the five-factor alphabet;
the remaining condition is the index reflection, not simple reversal.
This refines the swap relation used in [PairCores §6](PairCores.md#6-for-f-even-commutation-suffices).

An independent-mark argument cannot prove the identity
P(u,v)=P(v,u) for all exponent-five pairs. Indeed the exact HWW
replay finds the difference P(x,y)P(y,x)^{-1} nonidentity already
in R (first nonzero coordinate 15). It does vanish at the adjacent
marking by the finite-pair input. The adjacency is essential; treating
x_0,x_1 as an arbitrary free generating pair would be false.

## 3. Alternating sign descent (another single fixed test)

Here a,b denote group elements, not the fixed free marks.
Suppose s(a)=s(b)=inverse respectively. Set
$$
 u=ab,\quad d=b^{-1}a^{-2}b^{-1},\quad f=u d^{-2}.
$$
Then d=u^{-1}s(u), so f is fixed by s, d inverted by s.
Moreover
$$
 \langle f,d\rangle=\langle u,d\rangle
  =\langle u,[a,b]\rangle=\langle u,[a,u]\rangle.
$$
For the middle equality use s(u)=[a,b]u^{-1}, so
d=u^{-1}[a,b]u^{-1}. In *any* exponent-five group the last pair
is finite iff <a,u>=<a,b> is finite: one implication is inclusion,
the other uses Engel.pair_iff_six and Engel.finite_of_zero applied
to E_7(a,u). Thus the sign change does not lose the finiteness test.

For s(f)=f, s(b)=b^{-1}, use instead the new pair
$$
                 ((f^{b^{-1}})^{-1} f^b,\ b).
$$
Both entries are inverted by s; the first, conjugated by b, is
[f,b²]. Again the pair is finite iff <f,b> is finite, by the
Engel criterion for (f,b²). Both constructions use word identities
of exponent-five groups even when the automorphism does not descend
to a quotient. Powers prime to five of either entry preserve the
generated subgroup and its sign.

Each step raises the lower-central weight of the first entry
by at least one: in the first construction f vanishes whenever the
two entries commute (in that quotient f=a^5 b^5=1), and the
second is a conjugate of a commutator. Start at (x,y), take five
alternating steps, invert the first entry immediately before step 4
and the second before step 5. The restricted coordinate results are:

| Step | Sign of first entry | First syllables | Second syllables | HWW first nonzero coordinate |
|---:|:---:|---:|---:|---:|
| 1 | + | 6 | 3 | 3 |
| 2 | - | 17 | 3 | 4 |
| 3 | + | 63 | 27 | 6 |
| 4 | - | 91 | 27 | 16 |
| 5 | + | 339 | 143 | none |

Thus the final first entry is independently another **single
s-fixed test** for finiteness. It lies in M by its computed trivial
restricted image; conversely its vanishing makes the last pair
cyclic, hence finite, and the five pair equivalences give finiteness
of B. It normally generates M internally by JI, as in §1.
For the implication in arbitrary quotients no equivariance of
the quotient is required. The exact finite calculations use the
same marked HWW arithmetic as the earlier probes. No minimality
of any of these representatives is asserted.

## 4. Attempts at an ordinary proof

The following bounded searches did not establish the needed
palindrome or reflection. They are finite graph experiments on
literal free-product spellings, not complete decision procedures
for the Burnside group.

**Twisted half.** The transformation p↦a^{-1}p s(a) preserves
the identity p s(p)=1 in both directions, by conjugation of the
product. Use this to delete/merge endpoint syllables of the same
color and allow twisted cyclic rotations, sending the rotated-off
prefix through s. Normalize additionally by inversion, independent
nonzero exponent scalings and factor swap (these commute with s).
For representative strings, insert inverse fifth powers of cyclically
reduced alternating roots, choosing periods from overlapping
prefixes at every twisted rotation, with partial first syllable.
There are three modes: basic; nielsen, which also allows the
palindromic mark changes
$$
 x\mapsto y^i x y^i,\qquad x\mapsto x y^i x
$$
and their swapped-axis versions (y fixed in the displayed cases);
and expanded, which includes all two-syllable root insertions at
the rotated boundary and partial final period syllable.
The first mark change has inverse i↦-i; the second sends the
free mark xy^i to its square and has inverse power three there.
They commute with s and are automorphisms of B.
All reductions use only the factor laws; normalization by these
automorphisms is a word-test equivalence, not an equality of words.
The cap is on the reduced twisted representative after each move.
The implementation specifies which overlapping roots are tried;
we do not claim it enumerates all short proofs or even all
possible single fifth-power substitutions.

| Mode | Cap | Reached normalized states | Shortest |
|---|---:|---:|---:|
| basic | 26 | 319 | 18 |
| basic | 30 | 9,640 | 18 |
| basic | 32 | 55,673 | 18 |
| nielsen | 26 | 842 | 18 |
| nielsen | 28 | 4,554 | 18 |
| nielsen | 30 | 25,072 | 18 |
| expanded | 26 | 941 | 18 |
| expanded | 28 | 4,881 | 18 |

These counts exhaust the particular directed neighborhoods under
the indicated cap and mode, not the ordinary group. No state in
them was a literal palindrome up to twisted conjugacy (a trivial
or single-factor representative would suffice). The searches
can be extended; no search minimality theorem is intended.

**Adjacent kernel.** In the five-factor kernel of §2 a mixed root
r y^{-h} has fifth power
$$
 N(r,h)=r S^h(r) S^{2h}(r)S^{3h}(r)S^{4h}(r),
$$
where S advances indices by one (right-conjugation convention). Try norm insertions at each
boundary, also with a one-factor splitting conjugator, for all
one- and two-syllable r whose cyclic pattern does not merge
across a repeat boundary (h=0 is included for distinct-index r).
Try multiplying on either end by mu_tau(r) for all one- and
two-syllable r; these are genuinely tau-fixed elements in B, so
the fixedness test is unchanged in both directions. Trim the
fixed factor x_3 on either end, normalize by power scalings,
affine index maps i↦3+k(i-3) commuting with the reflection,
and reversal (which is an anti-automorphism induced by inversion
and the global x↦x^{-1} automorphism).
Again this is a finite specified move set, not a complete list
of all possible fifth-power proofs. The exact scan found:

| Kernel cap | Reached normalized states | Shortest |
|---:|---:|---:|
| 10 | 3 | 9 |
| 11 | 15 | 9 |
| 12 | 76 | 9 |
| 13 | 423 | 9 |

No reachable word was literally index-reflection fixed. The next
experiment should permit longer r, rather than increase only the
cap for these short-root moves. In particular neither search
proves nonidentity.

## 5. Replay and scope

From the repository root:

~~~sh
node research/burnside-factors/FixedResidual.mjs
node research/burnside-factors/FixedHalfSearch.mjs 26 250000 expanded
node research/burnside-factors/FixedAdjacentSearch.mjs 12 25000
~~~

The other rows use the same search command with their displayed
cap and mode (second argument is a state-count stop; all displayed
rows completed below 250000 for the half and 25000 for the adjacent
search). The exact replay tests the free-product factor transfers,
symmetry defects, finite images and HWW pivots; it is not a proof
of m=1 in the ordinary group. The new group-theoretic result is
the single internal normal generator and equivalences above.
