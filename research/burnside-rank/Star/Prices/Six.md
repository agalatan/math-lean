# The first drop is at radius eleven

Use the notation and basis from LawCut §§1–3. The 156 vectors there
are independent through radius ten. The next step already kills
**1112** and at least seven others. Here are certified upper bounds,
not claims to exhaust what happens at radii eleven and thirteen.

| Radius | Newly certified deaths | Rank at most on the 156 |
|---|---|---:|
| 11 | 1112 1413 2122 2313 3242 3433 4142 4443 | 148 |
| 13 | 1211 1314 1323 2221 3334 4232 4241 4344 | 140 |

For these sixteen the minimal number of placements is **six**, even
with arbitrary conjugators and arbitrary nonzero coefficients mod five
in the limit. Every other individual candidate needs at least ten
placements, or at least eleven if only coefficients ±1 are allowed.
Here a placement is one conjugate of one selected mixed fifth power.
The lower bounds do not require a radius restriction. They allow
arbitrary commutators and fifth powers of elements of I for free.

The same tests give a sharp bound on **every linear combination**
on the original 156-dimensional source. For support size s, with
arbitrary coefficients, at least ⌈11s/4⌉ placements are necessary.
The only nonzero vectors achievable in six or fewer placements
are scalar multiples of the sixteen individual candidates above.

## 1. Six actual conjugates

For g=1112=xyxy² put z=xy and h=z⁻⁵g=YXYXYXy. Removing its cyclic
ends gives a cyclic rotation of the inverse of xxyxy. Thus z⁵ and h⁵
are selected laws up to conjugation and inversion. Put z_i=g^i z g^(−i).
In D, literally,

    h⁵ = z₀⁻⁵ z₁⁻⁵ z₂⁻⁵ z₃⁻⁵ z₄⁻⁵ g⁵.

The syllable lengths of z₀,z₁,z₂,z₋₂,z₋₁,h are 2,9,17,11,3,7.
Since g⁵ is in I₄, membership of z_i⁵ in I_n for n≥4 is equivalent
to membership of z_(i−5)⁵ there, by conjugation within I_n.
So five of the six law placements belong to I₁₁. The sixth does too
by solving the displayed identity for its one missing factor. Thus
all six contributions lie in L₁₁, including the long-root placement.
This is even membership in the normal closure in I₁₁ of the selected
conjugates lying there, before abelianizing.

For the other fifteen use the same formula. Test16.py verifies the
free-product equality, the law identifications and the second-largest
length for each of the sixteen choices. The two missing factors at
radius ten explain why this argument first succeeds at eleven.
The lower bound of eleven on the first radius uses Law/Short.check.

## 2. All-radius lower bounds for the number of placements

Use two tests in parallel on a hypothetical expression of one
candidate. Both factor through the mod-five abelianization of I.
Neither assumes that the ordinary group B equals its finite quotient.

First use the central tails of LawCut. Impose the overlap and choice
equations and the pure fifths x⁵,y⁵. This leaves 31 free tail coordinates.
Each assignment gives an actual central extension of the HWW group:
adjoin a central generator of order five, append the prescribed tails
to the triangular rules and use the resolved rewriting overlaps.
The two marked lifts satisfy the factor relations. The image of I is
central elementary abelian since the HWW group has exponent five.
Thus the coefficient total for each law is forced, independently of
placement, by expressing the candidate's tail row on the 31 law rows.
The replay uses the free columns of the row reduction and checks
invertibility. Only the sixteen above have support one. The other
supports are at least seven. Both six-syllable law totals are always
zero, which still permits cancelling pairs of their placements.

For the second test, project the free-product tree to the graph for
the first 18 HWW generators. Its edges are the elements of the
quotient by generators 19–34 and vertices the cosets of the two
factors. For a law or candidate with cyclic root length d, record
the 5d edge labels around its polygon. They are the successive
prefixes before each syllable and their signs alternate in the
oriented edge chain. Every list has distinct labels, verified in
the replay. A conjugator translates the list on the left. In
particular its stem contributes zero as a chain. These chains are
additive on I by concatenation and factor through H₁(I; F₅).

The replay normalizes one shared edge to identity and compares
the two cyclic lists starting there. There are only d possible
phases for a given root, by periodicity and exponent five in the
projection. If entire projected supports coincide, the test
verifies the laws have the same type with equal orientations.
Merge such duplicates and discard zero coefficients. This cannot
increase either the number or the signed cost, and preserves the
totals. The single candidate never merges with a law.

For each remaining polygon i take any nonempty subset S of its
d phases. The 5|S| corresponding edges need a total payment of at
least 10|S|. Another polygon j pays one per common edge in this
subset, plus one if the two weighted contributions cancel on that
edge. Indeed, cancellation by one other term is worth two, and two
or more other terms pay at least two together. For each fixed ratio
of coefficients and phase subset, maximize this payment over the
finitely many shared-edge normalizations. Summing these individual
maxima is a necessary bound, allowing incompatible relative placements.

Prices.py enumerates the counts and nonzero coefficients for each
type with its fixed total. Include the candidate with coefficient −1.
For each multiset check the bound for every polygon and phase subset.
It tests up to four placements beyond the support size, stopping at
eleven or the first unexcluded size. Larger supports need only the
first test. The complete lower-bound histograms are in Prices.check.
For signed cost also use the sum over coefficient totals of the
least absolute representatives. Upper bounds do not follow from the
necessary tests. The six-placement upper bounds in §1 are independent
word identities.

## 3. Simultaneous bound

Use the projection to the first twelve HWW generators. Among the
156 based candidate polygons call an edge private if it occurs
exactly once in the entire list. Each 20-edge polygon has at least
13 private edges, including positions 4 through 16 numbered from
zero. Give weight 2 to positions 6 through 14 and weight 1 to
4,5,15,16. This gives 22 per active polygon, with no possible
cancellation against other candidates there. Every law placement
covers weight at most 8. This proves the claimed 11s/4 bound and
handles all combinations supported on at least three coordinates
for the six-placement test.

To check the bound without enumerating the quotient, start a
cyclic law at each private edge in each phase. All nonzero
comparisons occur this way. For the pair test keep a traversal
when its starting edge is lexicographically least among the private
edges that it touches. This covers every placement touching any
private edge, possibly with repetitions. Record all its private
contacts including those of weight zero. Each traversal hits at
most four private edges of any one polygon. For each pair i,j
with p_i,p_j private edges, sum over all retained traversals the
positive parts of

    (number of private contacts with i and j together) − 4.

Call this sum b_ij. The union of six placements covers at most
24+b_ij of these private edges. Reusing an identical set of
contacts cannot enlarge its union. The replay stores only positive
bonuses. For every pair with p_i+p_j ≤ 24+b_ij, all four ratios
of nonzero coefficients have central support greater than six by
§2. Thus six placements never suffice for a pair either.

This establishes the minimum for the sixteen individual vectors and
rules out small individual deaths among the other 140. It supplies
no nonzero vector in the direct limit.

## Replay

From a separate temporary directory, with PACK absolute path to
Adian, SRC to this directory and REPO to math-lean, assertions on,

~~~sh
python3 -B "$SRC/Test16.py" "$PACK/Law" | diff -u "$SRC/Test16.check" -
python3 -B "$PACK/Law/J2Data.py" "$REPO" > hww.in
sed '/^void scan/,$d' "$PACK/Law/Basis.cpp" > combine.cpp
cat "$SRC/Prices.inc" >> combine.cpp
c++ -O3 -std=c++17 -Wall -Wextra -Werror combine.cpp -o costs
./costs "$PACK/Law" < hww.in > sums
python3 -B "$SRC/Prices.py" < sums | diff -u "$SRC/Prices.check" -
~~~
