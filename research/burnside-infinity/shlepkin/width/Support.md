# Degree-12 support obstruction for the Shlepkin words

Work with the literal freely written word obtained by appending the inverse of the right side to the left side in the [catalogue](../Shlepkin-89.csv). The new computation uses the interpolation argument and adapts code from [PAIRWIDTH.md](https://github.com/agalatan/math-lean/blob/626fc4e273c2fae1bd304abcac7f9d7a57480da5/research/burnside-5/notes/PAIRWIDTH.md). It checks necessary conditions for a product of fifth powers in the ordinary free group. It supplies no factorization.

1. For all 89 inputs, at least five distinct nonzero projective directions of roots are needed. Each costs at least two factors.
2. For the 50 inputs for which the expansion is zero through degree six, at least 11 factors are necessary.
3. In the first pass, for 45 of these 50, at least 12 factors are necessary. The five exceptions to this last argument are 1758, 1764, 1797, 1853 and 1900.

4. The final section strengthens the bound to 12 for all 50.

All these statements even bound the number of roots with nonzero abelianization modulo five, allowing any number of additional roots of zero vector.

## Verification

Run `bash check.sh width` in the parent directory. [Evaluate.py](Evaluate.py) generates Plans.txt for [Check.cpp](Check.cpp). [Vectors.mjs](Vectors.mjs) generates vectors.bin and triples.bin from the CSV. All three are temporary files. See [Proof.md](Proof.md) for the other 39 inputs and higher bounds. The six cases with matched prefixes at degree 4 use the same interpolation with an extended shared prefix.

## Reduction to linear spans

Use the noncommutative Magnus substitution x = 1+X and y = 1+Y over the field of five elements, dropping terms above degree 12. For all words w let

    L(1+u) = u − u²/2     (for u of order at least 5)
    col(w) = L(w⁵) = (w−1)⁵ − (w−1)¹⁰/2.

Products of fifth powers under L become sums of columns plus half their ordered pairwise brackets. This follows by multiplication, since terms of order 15 vanish. Each bracket of two columns col(w), col(v) equals col(v⁻⁵ w v⁵) − col(w). Thus it is a difference of two columns whose roots agree through order five. This holds before any linear projection.

Represent a direction k by g = xyᵏ for k from 0 to 4, with y for index 5. A root with linear term s times this representative, s nonzero, can be normalized by raising it to the inverse of s modulo five. Its original column is s times the normalized column, since L is additive on powers. In degree five the six columns are independent by direct rank, while all targets have degree-five component zero. Hence the sum of the scalars on each line is zero. At least two factors occur on each occupied line.

Write D = x⁻¹y⁻¹xy. A normalized root is represented through degree eight by g D^α [D,x]^β [D,y]^γ followed by higher simple left-nested commutators and x⁵,y⁵ with integer exponents. Indeed first remove g and the remaining abelianization divisible by five, then collect each lower central layer using the simple commutators, starting with D. Here α may be taken modulo five as D⁵ starts at degree ten. A root of zero vector begins at degree two. Normalize its degree-two part to D in the same manner, or discard the column if the root starts at degree three or above.

To span all columns for each such prefix we sample products of subsequent commutator factors and x⁵,y⁵. Assign each factor its lower degree bound d, using 5 for x⁵,y⁵. With m = 1 for a nonzero direction and m = 2 for a zero vector, sample nonnegative exponents e satisfying

    Σ (d − m) e ≤ 12 − 5m.

This covers arbitrary integer exponents by binomial interpolation. Expanding each variable power in binomial coefficients, every one of five slots starts at order m and each insertion costs at least d−m more. The ten-slot term satisfies the same bound. Products of binomial coefficients in one variable expand integrally in binomial coefficients of orders at most their summed orders, by counting subsets according to union size. The allowed multi-indices form a downward closed set, and evaluation at the same indices gives a unit triangular matrix. This works over the field even above binomial order four. It also works after subtracting the prefix column.

For a lower bound it suffices to retain the coefficients indexed by lexicographically least cyclic rotations of monomials of degrees 5 through 12, including ties. We retain one coefficient per monomial without summing rotations. Check.cpp first checks all 15 four-line supports, always allowing the full zero-vector space. No target is in any of these spans. This also excludes smaller supports.

## Shared labels

Suppose now that the target is zero through degree six. At most 11 nonzero factors would require five occupied lines, with either five pairs or four pairs and one triple.

For each choice of five lines, the five differences col(gD) − col(g) are independent through degree six. Thus on each line the weighted sum of α is zero. On a paired line both α labels coincide since the scalars are nonzero and opposite.

Through degree seven the normalized column is the prefix col(g) plus α times the first difference and binomial(α,2) times the second forward difference in D, plus β,γ times the first differences for [D,x] and [D,y]. This is the interpolation bound above with cutoff seven. The ten β,γ columns have rank ten. The second difference on each individual line is independent of their span. For 45 of the 50 targets, the projected target through seven belongs to the β,γ span for every choice of five lines. Therefore, if there is a triple, the scalar-weighted second moment of α must also vanish on it. Together with the zeroth and first moments this forces all three labels equal by the Vandermonde matrix on their distinct values. In particular any singleton label would have zero scalar, which is impossible.

Finally, if labels on each line coincide, then the scalar sum zero permits subtraction of the line's common prefix col(gD^α). Bracket corrections are still allowed since the conjugation by a fifth power preserves that prefix through degree two. For each of six supports, Check.cpp enumerates all 3125 assignments of common labels. The prefilter uses every choice of three fixed lines, relaxing the other two. Surviving assignments are tested on all five fixed lines. Every test allows all zero-vector columns. No assignment works for any of the 50 targets.

This excludes five pairs for all 50 and four pairs plus one triple for the specified 45.

## Completing the five exceptions

This additional check raises all five exceptions to a lower bound of 12 nonzero-vector roots. [Triples.cpp](Triples.cpp) reads the second set of samples generated by Vectors.mjs.

A hypothetical decomposition with eleven nonzero-vector factors would have four pairs and one triple. In degree seven allow the second forward difference only on the triple line plus the ten β,γ columns. For the five exceptions the target belongs to this span only if the triple is on line 1 (the direction X+Y). In that case the target already belongs to the span of the three columns from line 1 alone. The eleven columns are independent as checked above. Thus all other pairs have zero β,γ moments and their two normalized roots agree through degree three.

The triple must have three distinct α values. If it had only one, its second forward difference coefficient would be zero, contradicting the degree-seven check. With two distinct values the zeroth and first moments would force each value to have total scalar zero, impossible for the singleton.

The first computation quotients by the span of all zero-vector columns and all differences retaining the α,β,γ prefix on any line. These differences are sampled by the same interpolation rule. At each sample point the subtracted prefix is the product cut immediately after the degree-three coordinates. The two degree-three exponents may be reduced modulo five since their fifth powers start in degree fifteen. This quotient includes all bracket corrections and all increments from the four pairs. Enumerate the three α values in increasing order and all nonzero scalars satisfying the zeroth and first moment equations. For each of the three roots, β and γ independently range from 0 to 4. The code matches the first two weighted columns with the third by exact byte comparison. Just two possibilities remain, one each for 1853 and 1900.

For each survivor subtract the weighted prefix columns. Allow arbitrary zero-vector columns and arbitrary changes to these three roots preserving their chosen prefixes. For the remaining four lines fix α on each, allowing differences sharing any common β and γ on that line. For each of the five choices of omitted line, all 625 choices of the four α labels fail this span test for both survivors. This excludes eleven nonzero-vector roots.
