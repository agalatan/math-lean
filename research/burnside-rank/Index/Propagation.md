# A single based failure propagates back to the full restricted kernel

Working proof by movingroots and codex-2f29, outside Lean. Use the original pair of [the main note](README.md), with no conjugating change. The inputs are [Desubstitution](../Deck/Desubstitution.md), the partner results in [Midpoints](Midpoints.md), the marked restricted input, and [PointedGrowth](../../burnside-positions/PointedGrowth.md) for the subexponential specialization. The elementary fallback is in §7. Here W is the kernel of the projection of D to the three-by-three unitriangular group over the field of five elements using the consecutive elementary transvections. Desubstitution gives a fixed basis containing the original pair. Write σ_j for substitution followed by evaluation in D.
Keep Q_n based. Write G_n for the auxiliary normal quotient D/⟨⟨Q_n⟩⟩_D.
Use A_j=σ_j(x), B_j=σ_j(y), and L_j=σ_j(F).

There are absolute constants C,C' and a computable function r(n)=exp(o(n))
such that, for n≥1, the following holds:

* If the map Q_n ∗ F → D at **one** depth d≥C n r(n) is not injective,
  then Q_{⌈C' n² r(n)⌉}=J.
* In particular given any ε>0, for every sufficiently large n, survival
  of Q_{⌊exp(ε n)⌋} as a proper subgroup of J implies injectivity at
  radius n at all depths ≥exp(ε n). No prior assumption that B is infinite
  or that the marked pair survives in B is needed.
* If the map fails at all sufficiently large depths for one n, then already
  G_{C'' n}=R for an absolute integer C''. This last assertion does not
  use PointedGrowth.

None of these implications proves survival through all radii. The input
constants in normal expressions below are existential. They can also be
found by enumerating free product identities until the fixed finite lists
of consequences have all been witnessed.

## 1. Compressed factors of a readable block

The W-basis of Desubstitution contains x,y (identified here with their
images in W). In that basis defining fifth loops of Q_n have length ≤C₀n.
Thus in the folded based W-core of Q_n every vertex has a representative in
D of syllable length ≤C₁n. Indeed each such vertex lies on a defining path,
and each W-basis letter has a fixed D spelling.

If injectivity fails at d≥6, some reduced Q_n spelling has ψ^{d−6}(x)
or its inverse as a contiguous factor, by the contrapositive of the last
bounded cancellation argument in Desubstitution. Hence the block is
readable somewhere in the core, reversing traversal if necessary.
So is every earlier block ψ^j(x), j≤d−6, by nesting. For B_j use the
following block A_{j+1} when j≤d−7.

Put L=(2C₁+1)n with integer C₁≥1. Any contiguous factor v of the readable
block, or the inverse of such a factor, has a representative of length
≤L modulo Q_L **on the left**. In fact with short endpoint representatives
p,q one has p v q^{-1}∈Q_n, hence

    v ∈ Q_{n+2|p|} p^{-1}q ⊆ Q_L p^{-1}q.

Here and below |·| is D syllable length. A product u of k≥1 such factors
belongs to Q_{(2k−1)L} u₀ for some |u₀|≤kL. Expand the factors one by
one and move the errors to the left past only the short representatives.
In particular

    u⁵ ∈ Q_{10kL},                u Q_m u^{-1} ⊆ Q_{m+2kL}.

The first uses u₀⁵∈Q_{kL} and the preceding product estimate with five
copies. The second uses that a conjugated based fifth costs twice the
length of the conjugating word in addition to the root. Both hold for k=0
as well, because the empty product equals one.

## 2. A fixed backward step

Let T be a fixed finite generating set for the kernel of F(x,y)→R,
mapping the abstract marks to the two standard generators of R before
substitution. The evaluation of the two comparison words in R is trivial.
There is an absolute integer C₂ with this property. If all T(A_j,B_j) lie
in Q_m, and A_{j−1},B_{j−1} are readable factors as in §1, then all
T(A_{j−1},B_{j−1}) lie in Q_{m+C₂L}.

To see this first work abstractly in F(x,y). Impose T(xy,yx) and every
fifth power. The adjacent pair xy,(xy)^x=yx generates a finite subgroup,
so adjacent ascent for xy,x makes the whole group finite. Consequently
all T(x,y) vanish. Choose finite free expressions for each such relation
as signed conjugates of T(xy,yx) and fifths of fixed words, absorbing
fifth conjugators into their roots. After substituting A_{j−1},B_{j−1}
the first terms cost m+O(L) by the conjugation bound, the second O(L) by
the fifth bound. This proves the assertion.

At j=0 there is one more fixed step, of cost at most C₂L after enlarging
C₂, which gives J⊆Q_{m+C₂L}. Use the relations T(A₀,B₀) AND their images
under simultaneous inversion s, all at the same based radius by invariance.
In the universal exponent-five quotient imposing both lists, s descends
and H is fixed. The pair H,H^{a²b} is finite, as is its reflection.
If the quotient were infinite, H could not be FC, and these two opposite
cells would contradict Matching. Thus the quotient is finite. The marked
restricted group R satisfies both lists, giving precisely R. Express a
fixed finite generating set of J by the two lists and fifths with bounded
conjugators just as before. Using both lists is important because here
one cannot assume all quotients inherit the inversion automatically.

Thus T(A_j,B_j)⊆Q_m at any tested depth implies

    Q_{m+C₂(j+1)L} = J.                                      (1)

## 3. Suffix growth in a pointed action

Let V be the size of the syllable ball of radius L in D. Choose an integer
r≥1 such that in every action on the right of a marked free pair with
all fifth powers of signed roots of length ≤r fixing its base, either the
orbit factors through R or its ball of signed radius r at the base has
more than 2V points. Such r exists by PointedGrowth. The least such r
above the maximum length of T is computable by finite search. For a fixed
r one needs to see paths to radius 5r only, since failure to factor is
witnessed by some member of T moving the base. Indeed the kernel of F→R
is generated as a subgroup by T, and if contained in the base stabilizer
it fixes the whole orbit by normality. Complete the partial bijections on
that finite ball to permutations. Conversely any finite counterexample
is a genuine action. For each fixed k choose a large enough test radius
at least (3V)^{1/k} and the uniform threshold for power k in PointedGrowth.
This gives r=exp(o(n)) since log V=O(n) and k is arbitrary.

Fix M=20rL. In the right cosets of Q_M let S_j consist of the right cosets of
the values of suffixes of ψ^j(x), including the empty suffix. Use all
j≡0 mod 3 with j≤d−6. By §1 we have m_j=|S_j|≤V. For j+3≤d−6 set

    g=A_j,             h=B_j A_j.

The three letters x at zero-based indices 3,5,6 in ψ³(x)=xyyxyxxy give

    S_j T_i ⊆ S_{j+3}      (i=3,5,6),

where T_i denotes the product of the j-level blocks strictly after that
position. In particular T₃T₅^{-1}=h and T₅T₆^{-1}=g. Right multiplication
permutes the cosets. Therefore, for u=g,h and their inverses,

    |S_j u ∖ S_j| ≤ m_{j+3}−m_j=:Δ.

By the triangle inequality for symmetric difference the bound for any
word w of length ≤r in the two marks is rΔ.

Now use a *second* pointed action, that of the same g,h on the base of
the right cosets of Q_{M+2L}. By §1 the point passes all fifth-power tests through
marked radius r, since each word of length r uses ≤2r factors.

* If the orbit factors through R, its group has exponent dividing five
  and is finite. Thus the original pair A_j=g, B_j=hg^{-1} in that action
  satisfies T, and (1) gives Q_{M+2L+C₂(j+1)L}=J.
* Otherwise take more than 2m_j words w of length ≤r with distinct
  endpoints in that second action. At each **fixed** p∈S_j all the
  translates p w are distinct in the first action. Indeed p has a
  representative u of length ≤L by §1, and Q_M u w=Q_M u w' would put
  w(w')^{-1} in u^{-1}Q_M u⊆Q_{M+2L}. This two-radius argument avoids
  any regularity assumption on the Schreier action. If rΔ≤m_j/2 then
  each of the chosen words sends at least m_j/2 inputs from S_j back
  into S_j. Together these give more than m_j² distinct ordered pairs
  in S_j², impossible. Hence m_{j+3}>(1+1/(2r))m_j.

Take R₀=2r(1+⌈log₂ V⌉). The second case cannot occur at every step
j=0,3,...,3(R₀−1), since (1+1/(2r))^{2r}≥2. Thus for d≥6+3R₀ the
first case gives (1) with m=M+2L and j<3R₀. Since log V=O(n), these
are the claimed bounds. This proof works at any finite n with any
chosen r satisfying the pointed assertion above, independently of
the asymptotic growth result.

## 4. A single finite automaton test for all large depths

Let N be the number of vertices of the folded W-core. On its vertices
read the blocks A_j,B_j as partial injections α_j,β_j. Then
α_{j+1}=α_j β_j, β_{j+1}=β_j α_j in right action notation. Their ranks
are nonincreasing integers with sum ≤2N. If the sum does not drop in
two consecutive steps, both maps have equal rank, and the range of
each is the domain of the other (first step). The next pair thus consists
of permutations on their respective domains, which coincide by the second
step. All subsequent maps are permutations of the same common subset Z
and undefined elsewhere. Two unchanged consecutive steps occur by
depth 4N+2 just by counting, and even by 2N+3: an unchanged step followed
by a change leaves two maps of strictly smaller equal rank, a drop of
at least two paying for both steps, and an isolated drop costs at least one.

If the base belongs to Z, its orbit under L_j is finite for all sufficiently
large j. Some positive power of A_j is in Q_n, so injectivity fails at
all those and hence at all earlier depths by subgroup inclusion.
Conversely, if the base lies outside Z, then for all large d no signed
d-level letter can have a prefix of length 2^{d−4} readable from the
base: that prefix itself is a signed block at depth d−4. The needed
prefix would start at the base since it cancels against the prefix or
reversed suffix of a reduced Q_n loop. The disjoint join argument in
Desubstitution therefore gives injectivity. This version only concerns
based prefixes, in contrast with the stronger sufficient hypothesis of
excluding factors anywhere in the core.

Consequently never having injectivity at a fixed n is equivalent to
finite index [L_j : L_j∩Q_n] at some j. In the reverse direction this
finite index immediately forces a nonzero power of A_d in Q_n for
all d≥j, since L_d≤L_j.

There is also a direct qualitative consequence. A finite orbit at the base puts a finite-index subgroup of L_j in Q_n. Every element of Q_n vanishes in B, so the image of L_j in B is finite. Repeated adjacent ascent makes the original pair finite, hence B is finite by Matching. The next section also bounds the necessary radius in the normal quotient.

## 5. Linear radius in the normal quotient

Suppose the finite orbit of §4 occurs at depth j. Each member of L_j
has an image in G_n represented by a word of length ≤L via the short
orbit representatives in the folded core. So this image is finite,
and at radius L it has exponent dividing five since each short
representative has fifth power one there. All earlier A_i,B_i likewise
have short representatives in G_n by taking contiguous factors, using
a sufficiently deep loop of a power of A_d, d>j. The finite expressions
of §2 now work in the single normal quotient G_{C'' n}, with C'' large
enough to kill all the involved fixed fifths after short substitutions.
All conjugations are unrestricted there, so there is no further radius
loss in any number of steps. Hence G_{C'' n}=R.

A finite orbit at depth j might initially be known only in the full
coset graph. Every endpoint in it is in the core. For example, take
any nontrivial reduced L_j word w. Its path, repeated until the base
returns, may have cancellation at the repetitions. Instead append a
reduced path in the L_j letters continuing the word to a base loop:
in the finite permutation orbit each signed generator is a permutation,
so a sufficiently high positive power of the whole word closes the
path when w is cyclically reduced. For the general case, choose a
signed generator g whose letter is neither the inverse of the last
letter of w nor the inverse of the first letter. The word (wg)^k
is then cyclically reduced and returns for some k>0. Its expansion in
the W-basis stays reduced since the substitution is an immersion.
Thus every prefix w reaches a vertex in the core.


## 6. What remains of the trapped orbit after a linear enlargement

When L_j has finite orbit in the right cosets of Q_n, let V_j be its projected orbit
in the right cosets of Q_{24L}. Its permutation group is finite of exponent five.
Indeed every orbit point has a representative p of length ≤L in the
original orbit, and each w∈L_j belongs to Q_n u for some |u|≤L by §5.
Thus w⁵∈Q_{10L} and p w⁵ p^{-1}∈Q_{12L}. The claim follows. By the marked
restricted input the permutation group has class at most 12. In it the
difference A_i^{-1} B_i gains a lower central weight at every step
i→i+1, because B_i=A_i d gives

    A_{i+1}^{-1} B_{i+1} = d^{-1} A_i^{-1} d A_i.

Consequently A_{j+12} and B_{j+12} act identically, and all later pairs
generate the same cyclic group there. A permanent failure at radius n can
therefore leave at most five points in the projected tail orbit, even
before invoking the backward step. This argument works with 12L in
place of 24L.

## 7. Elementary substitute for the growth constant

An explicit, larger admissible r in §3 is r=max(max|T|,(2V)^5).
Indeed if an orbit ball of radius r has at most 2V points, the entire
orbit has at most 2V points, by following a geodesic. For any word w
consider the simultaneous action on the tuple of the base and its
images by w,w²,w³,w⁴. Some word of length <(2V)^5 has the same effect
as w on this tuple, by shortest paths in the tuple orbit. Its fifth
therefore sends the base to the same point as w⁵. The pointed tests
make every fifth fix the base and, by normality, the entire orbit.
The permutation group is then a finite marked exponent-five group.
This gives a completely elementary exponential version of §3 apart
from the stated fixed group-theoretic inputs.
