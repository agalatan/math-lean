# A fixed list of 25 mutually infinite conjugates

Paper argument by the movingroots subagent with codex-2f29, checked
within this session by the review782 subagent. Use B, H and simultaneous
inversion s as in [Matching](../Matching.md). Take the finite-partner
subgroup from [PartnerSubgroup](../../burnside-factors/PartnerSubgroup.md),
the two-pair and propagation results from
[FinitePartners](../../burnside-factors/FinitePartners.md) and
[adjacent ascent](../../burnside-5/Burnside5/Core/Single.lean). Write x^u=u^{-1}xu.
In B put

    c = a b^{-2},   t = b²,   e = c^t,   K = ⟨c,e⟩,   U = F(H).

If B is infinite, for every two different (i,j) in F₅², the corresponding
two entries of the list

    H^{c^i t^j}

generate an infinite subgroup. In particular the 25 cyclic subgroups they
generate are pairwise distinct and all 300 unordered tests, individually,
are equivalent to infinitude. All the entries lie inside the finite residual M of B by the marked HWW input.

Indeed c,t are free marks, a=ct and b=t³. The shear θ:c→c,t→ct fixes
K pointwise. It fixes H since X=ce and Y=ec in the formula of [Four](../Four.md).
The involution s sends c→e^{-1}, e→c^{-1}, t→t^{-1}, preserving K and
fixing H. Both preserve the subgroup U by functoriality. The adjacent
pair c,e cannot belong to U together by FinitePartners, since H is not
FC by Matching. Hence neither does. If z∈K then tz∉U because
θ(tz)(tz)^{-1}=c. This already excludes the differences with j−j'=1,
since c^i t c^{-i'}=t e^i c^{-i'}.

The remaining key exclusion is

    K t² K ∩ U = ∅.

Suppose z t² z'∈U with z,z'∈K. Comparing its θ^i-translate with itself
gives z c^i d^i z^{-1}∈U where d=t c t^{-1}. Taking i=1,2 shows U
contains the z^{-1}-conjugates of f=cd and f^d, since f f^d=c²d².
The pair f,d generates ⟨c,d⟩=K^{t^{-1}}. Write P for the finite
residual of K. FinitePartners applied to this conjugated adjacent pair
gives [H,P^{t^{-1} z^{-1}}]=1, and applying s gives
[H,P^{t s(z)^{-1}}]=1 as well. In other words, both

    v=H^{z t},     v^w=H^{s(z) t^{-1}},    w=t^{-1} z^{-1}s(z)t^{-1}

centralize P. Here P is perfect since K has two generators in exponent
five. Its normalizer contains K. The element w together with K generates
B, since for q=z^{-1}s(z)∈K we have wq=(t^{-1}q)², recovering t by
cubing and cancellation. The propagation rule of FinitePartners §1 now
shows v centralizes the whole normal closure of P in B. This closure
equals M, since P≤M by restriction of finite images, and killing P makes
K finite and hence B finite by adjacency. Thus v is FC, a contradiction.

For j−j'=2 the difference of conjugators is in K t² K. Negating the
difference uses inverses, and a zero difference needs only c∉U.
By adjacency, a finite pair of conjugates would put the relative
conjugator in U. The proof uses the symmetry of B. Arbitrary quotients
need not inherit it.

## More choices of the 25 placements

Choose five arbitrary z_j∈K fixed by s, independently. Replace c^i t^j
in the list by z_j c^i t^j. For equal j, an occupied relative conjugator
would put z_j c z_j^{-1} and hence also z_j e z_j^{-1} into U by s.
They generate K, impossible. For difference one the relative conjugator
lies in z_j t K. Its shear comparison would put z_j c z_j^{-1} into U,
already excluded. The ±2 proof is unchanged. For example arbitrary powers
of H can be used, though as left factors those powers do not change the
corresponding conjugates. This is a uniform list theorem, without any
assertion about pairs across distinct lists.

## Scope of the local Lean check

[FiveRows.lean](FiveRows.lean) checks the marked word, inversion,
shear, both comparisons and the subgroup calculation. Under the
explicit hypotheses in `Assumptions`, `double_coset` excludes K t² K,
`separated` gives the decorated separation, and `clique` uses the
additional adjacent-ascent implication for the 25 original entries.
The hypotheses include the exponent law, generation and the specified
automorphisms, partner invariance and exclusion, residual invariance,
the two-pair centralization, propagation and the noncentralization
deduced above from non-FC. Their application to B is on paper.
The [replay instructions](README.md#replay) cover this file.

## Two exceptions require a wheel

Now take any exponent-five quotient G=⟨a,b⟩, h non-FC, U=F(h). If two
mixed cells belong to U then U contains a wheel for some marking of G.
Include the origin in the three occupied cells. Translate their coordinates
to put any selected vertex R at the origin. This changes every g_P to
a^{-R₁}(g_P g_R^{-1})a^{R₁}, simultaneously conjugating U. Rescale axes
so another vertex is (1,1). The third has coordinates (u,v) from {2,3,4}
by the row and column exclusion in Matching, and u≠v by the repeated
displacement exclusion (with u=v, three points on a 5-line include a
three-term progression). Permuting the vertices acts on both parameters
by r↦1−r and r↦1/r, two distinct transpositions of {2,3,4}. Hence one
may assume (u,v)=(2,3). With the rescaled marks denoted a,b, the occupied
words ab and a²b³ give A=ab and b^{-1} A b² by taking their quotient.
Invert both generators of this subgroup to obtain the wheel

    ⟨A^{-1}, t² A^{-1} t^{-1}⟩,   t=b^{-1}.

Here t,A^{-1} generate G. Reversing the global conjugation gives the
claimed wheel inside U. Such a wheel must be proper and has infinite
index by the finite 5-group basis theorem. Consequently two exceptions
in any infinite quotient would in particular force escape of the
ordinary wheel of [task #216](https://github.com/agalatan/math-lean/issues/216). No wheel escape or exclusion is proved.
