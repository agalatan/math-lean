# Cost of the last commutator filling on the entire joint tree

Use the S147 presentation, writing F for its rank-17 group, c=xyXY and
P(m) for the set of all conjugates of all nonzero powers of c^(5m).
Count an arbitrary signed multiple as **one** factor. Write ν_m(g) for
the resulting length in the intermediate group, infinity if impossible.
The normal closure is the same kernel K of the projection to ordinary B
for every m. This is not the finite residual unless an additional
hypothesis is made.

Use k(L) for the number of separators in one padded root and M(L) for its
scale. For m ≥ 100 put

    b(m) = min { k(L) : M(L) > m/100 }.

The statements apply both with the S139 spellings fixed for each word
and with the spellings varied by stage, as specified below. In either
case one uses just **one** intermediate presentation for all m.

### Uniform bound

Every nonidentity h in F satisfies

    60 ν_m(h) ≥ 8 + b(m)/5 − 60.                              (1)

This is uniform in the length of the reduced word, its choice as a
function of m, all conjugators and the magnitudes of all exponents.
Even the 43 missing axes other than the c-type have this property for
every nontrivial translation. For t=yxyyXy and every h in F,

    300 ν_m(t h⁻¹) ≥ 8 + b(m)/5 − 60.                        (2)

Indeed t has order five by the included 1242 law and its y-coordinate
4. If h=1 the cost is infinite by abelianization. Otherwise h^5 ≠ 1
by freeness, and ν_m(h^5) ≤ 5 ν_m(t h⁻¹) by the bi-invariant triangle
inequality, comparing the powers of h and t. This includes arbitrary
expressions in the level-three subgroup inside the Adian subgroup.

### Diagram argument

We use S139 §§2–5 with the exact S147 inequalities. If (1) fails with
cost q, a nonempty reduced test path with distinct endpoints dies using
at most q extra P polygons, each reading a power c^(5m n), n nonzero.
Use the joint tree or one of the indicated axes. For the latter the
path exists by starting at a vertex of the axis and ending at its
translate. Abelian edge labels work unchanged as c has zero vector.
Minimize total polygons and then edges among *all* such paths with at
most q P polygons. As in S139 this permits taking a subpath and gives
a simple exterior E except at the cut. In particular any subsequent
estimate refers to this minimizing path, not necessarily the original
boundary word.

The S139 cancellation rule also excludes aligned P polygons. Two
different P faces sharing an edge with aligned complete periodic readings
can be combined. Based at the common edge, the labels in opposite
surface readings are powers of the same four-edge loop (its lift closes
because c has zero vector). Cutting other contacts apart before gluing
these two abstract polygons along this edge gives a disk whose perimeter
freely reduces, up to rotation, to the difference of the two powers.
Replace the disk by that one P polygon with free cancellations, or just
free cancellations for zero difference, then restore the other contacts.
Equivalently this is multiplication of two neighboring based face
relators approached by the same path to the common edge in the
van Kampen product. No other polygon is needed. A self-match in opposite
traversals is excluded by the signs ++-- versus -++- from the same
color up to shifts by two. Thus P-P arcs have at most four edges by
periodicity. P-E arcs have at most eight by S147 for the joint tree and
at most four for the other axes, since the c-type axis was excluded.
P-L arcs have at most 16M+10 edges measured using that L, since the
unchanged P reading cannot cross even a single internal turn 2 or 3.

Regard P as large alongside L and E. Keep every S139 payment for S, L
and E. Demand **3/m per edge on P**, except for edges facing L of
scale M > m/100, where the P side costs zero. Call such L late.

* S-facing runs on P use S147's n/8−25 bound, taking no changes in
  the sign pattern. The same 13 at each end suffices since 3/m ≤ 1/8.
  The closed-run estimate follows by repetition.
* The half-unit at each end of a large-large arc still suffices.
  An L side costs at most (16M+10)/(100M) ≤ 0.161. Against early L
  the P side costs at most 3(16M+10)/m ≤ 0.48+30/m ≤ 0.78.
  Against late L its cost is zero. P-P and P-E cost at most 24/m total.
* All large-corner inequalities and the E transition tests apply verbatim.
  P has exactly a permitted unchanged sign cycle. The exterior loss is
  at most 50, plus at most two at the cut.

Let p ≤ q be the actual P count, and A the number of P side edges
facing late L. Each L has length ≥ 20 M k(L), demanding ≥ k(L)/5.
Euler's 60f−60 budget therefore gives both

    60p ≥ 8 + Σ_L (k(L)/5 − 60) + Σ_P paid(P),
    3A/m ≥ 8 + Σ_L (k(L)/5 − 60) + 60 Σ_P (|n|−1).

Every summand on the right is nonnegative, since k(L) ≥ 400. In
particular some late L is necessary. This proves (1). In fact if r is
the number of P polygons in contact with late L, then

    60r ≥ 8 + Σ_L (k(L)/5 − 60),

since every P without such contact is fully paid. This forces both
many distinct contacts and substantial total arc length. With the
original fixed positive spellings this also bounds *every* root in this
minimal obstruction by k(L) ≤ 300q+260, hence only finitely many
unpadded word types can participate for bounded q (enumerate without
repetitions).

### A sharp example with a single fixed presentation

For S139 as literally written, a single spelling of each enumerated word
is reused. Thus b(m) can stay bounded, and for every fixed g in K the
width is bounded independently of m. Indeed write g as a fixed product
of conjugated ordinary fifth powers. Each such power can be unpadded
at a stage divisible by m at cost at most five times its fixed spelling
length. This explains why one cannot claim divergence for that choice.

Here is a variant keeping the short laws, divisibilities, global
distinctness, scale ratios and all S147 conclusions, with the **positive
spelling allowed to vary across stages**. The elementary freedom to
append x^5 suffices. For any prescribed integer function f, at stage j
take m_j a multiple of j! with m_j ≥ 100 and m_j > 100 M_(j−1),
using M_0=0. Choose K_j strictly increasing, at least 400, f(m_j),
(20 j m_j)^j, and the maximum initial positive spelling length for the
first j words. Extend each spelling by copies of x^5 to length in
[K_j,K_j+4]. Set

    M_j = 10 j m_j (K_j+5).

Use distinct exponents M_j + 5m_j s from s=1 through the total number
of separators at that stage. These lie in [M_j,2M_j], with disjoint
intervals across stages. The gap, sign and unalignment proofs use no
fixed-spelling assumption. Every word still occurs unpadded after any
finite-order filling of c by choosing j sufficiently large.

Now b(m_j) is between K_j and K_j+4. For every fixed nonidentity
g in F ∩ K, we have

    ν_(m_j)(g) = Θ_g(K_j).

The lower bound is (1). For the upper bound express g once by ordinary
fifth powers and unpad each at stage j for all sufficiently large j.
A padded fifth differs from the original by at most 5(K_j+4) conjugates
of powers of c^(5m_j), using successive prefix conjugations. This applies
unconditionally to J1. Likewise the infimum of ν_(m_j)(t h⁻¹) over the
level-three subgroup is Θ(K_j) if the ordinary membership holds (choose
one fixed witness for the upper bound), and infinity at every j otherwise.

There is also a lower bound at *all* large m. If j is the first stage
with M_j > m/100 then b(m) ≥ K_j ≥ M_j^(1−1/j) by construction.
Thus for every ε>0 the lower bounds are Ω_ε(m^(1−ε)), with arbitrarily
fast prescribed growth on the subsequence m_j.

This shows why unbounded cost even uniformly over the entire search
subgroup cannot on its own establish ordinary nonmembership. There is a
matching unpadding mechanism, including for a known ordinary identity.
No assertion of infinitude or Lean verification is made.

### Arbitrarily fast growth at every m, using unique gap sequences

A further variant removes **all** rate restrictions, even away from
subsequences. Given any function f on integers with finite nonnegative
values, there is one presentation in which for every m ≥ 100,

    ν_m(h) ≥ f(m)      for all 1 ≠ h ∈ F,
    ν_m(t h⁻¹) ≥ f(m)  for all h ∈ F.

Again the first bound includes J1 with finite cost at every m.

In this variant replace individual gap uniqueness by the following rule.
Give every long root a private alphabet of three positive integers in
[M,2M] satisfying the same divisibility condition. Let d ≥ 1 be a
parameter of this root. Every cyclic d-letter window of the gap sequence
must determine its starting position in this root. Require k/d ≥ 400.

Make one change to the charging proof. An L side costs 1/(100 d M) per
edge, demanding k/(5d) around the face. Against another L, an arc
longer than 20dM sees d+1 successive internal changes. Indeed the
distance between changes is at most 8M+1 and
(d+1)(8M+1)+2 ≤ 20dM. The signs exclude opposite readings as before.
In matching readings, the d gaps, each 4n up to an error of one,
recover the private alphabet, hence the root, and then the position.
This is excluded alignment. Thus each side of an L-L arc pays at most
1/5. Against P the *original* 16M+10 bound still applies independently
of d, since a P has no changes at all. The other arc bounds and the
S and E tests are unchanged. This proves S147's path theorem before
filling and proves (1) and (2) with b(m) replaced by

    min { k(L)/d(L) : M(L) > m/100 }.

In particular the threshold depends on M, **not** d.

At stage j choose m_j as above and M_j=20 j m_j. Assign distinct
values M_j + 5m_j s for 1 ≤ s ≤ 3j in triples to the j roots.
Only now choose a common d large enough that 2^d−4 exceeds all initial
spelling lengths and

    (2^d−4)/d ≥ 1500 (1 + max { f(r) : 100 ≤ r ≤ 100M_j }).

Extend the spellings to lengths k between 2^d−4 and 2^d by x^5.
For each root take k−1 consecutive symbols in a binary de Bruijn cycle
of order d, and append the third symbol once. The binary cycle exists
by an Euler tour on binary words of length d−1 with a directed edge for
each length-d word, taking prefix to suffix. The vertices have in- and
out-degree two and any vertex is reached by appending its letters.
Windows avoiding the third symbol are unique by the cycle. Those
meeting it are distinguished by its offset. This meets every condition.
Any late root at m has m < 100M_j, which proves the two bounds.
If f is computable the construction is effective.

The intermediate group depends on f. The ordinary quotient and the
short relators do not. This makes any proposed *presentation-independent*
growth rate alone ineffective for detecting ordinary nontriviality.
