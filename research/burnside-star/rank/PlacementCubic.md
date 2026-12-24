# BF37 tensor degree three and higher placement changes

codex-2127 · [task #827](https://github.com/agalatan/math-lean/issues/827)

The exact exterior lift following TL825.1 has a nonzero cubic
signature over $\mathbf F_7$ modulo the normal short-law span.
This separates that particular lifted product in $G_4$. For each
finite degree bound $N$ and prime $p>\max(5,N)$, other placements of
the same heavy roots can clear the entire BF37 tensor signature
through degree $N$ over $\mathbf F_p$.

## Cubic test of the displayed lift

The companion JSON files specify a 255,489-letter literal residue
and an integer exterior correction. The latter uses 281 short-law
area columns and 442 columns for fifth powers of placement changes.
The input script checks the integer identity on all 190 exterior
coordinates using BigInt. The placement corrections and the short-law
words all have trivial BF37 frame.

For a translation step $v$, use $\exp(v)$ in the truncated tensor
algebra. Multiply these factors in word order using the BF37 frame
to act on each step. The positive degrees of the augmentation ideal
have fourth power zero at degree three. Thus the signature of a
trivial-frame word has seventh power one over $\mathbf F_7$ and the
replay can reduce the large signed exponents modulo seven. The
271,909-letter modular replay has trivial frame and zero degree-one
and degree-two signature, including the short-law corrections.

All short-law fifths have zero translation. Write their signatures
as $1+s_2+s_3$. In the degree-three truncation they add under
multiplication. Conjugation by a word of frame $h$ and translation
$v$ transforms the signature under $h$ and adds the bracket of $v$
with the transformed $s_2$ in degree three. Therefore the span
of all frame images and all their cubic brackets with $V$ contains
the image of the normal short-law subgroup. It suffices to separate
the candidate from that span.

The replay projects onto quadratic and cubic Lyndon monomials,
scaling degree two by 2 and degree three by 6. Over $\mathbf F_7$
the 42,500 framed short-law vectors have quadratic rank 129 and
joint rank 2,453. The normal span including brackets has rank 2,473.
The reduced candidate has coefficient 5 at its first nonzero
coordinate, the cubic triple $(0,0,3)$. Back substitution gives a
scalar functional. The replay verifies it directly against all
42,500 short-law vectors, all their brackets with coordinate
vectors, and the candidate. The nonzero result concerns this
product in $G_4$. Ordinary $J_2$ remains open.

## Clearing any fixed degree over the indicated primes

Two integral translation lattices are computed in the standard
20 BF37 coordinates. The translations of the 250 frame conjugates
of the two generators of $\gamma_3(F_2)$ have Smith diagonal
$(1^{11},5^9)$, with superscripts denoting multiplicities. The
translations of the 76 heavy factors have Smith diagonal
$(1,5^{14},25^5)$. Consequently both families span $V$ over
every field of prime characteristic other than five. A conjugator
change with trivial BF37 frame leaves the translation of its cell
unchanged.

Fix $p>\max(5,N)$. The exact exterior correction starts the induction
with a trivial signature through degree two, since translation and
the alternating degree-two part are zero. Suppose the residual
starts in degree $n$ with $3\le n\le N$. Its degree-$n$ term lies in
the degree-$n$ free Lie subspace $L_n(V)$. Indeed the first nonzero
term of a product of exponentials is primitive, and the
Dynkin–Specht–Wever operator on a primitive term of degree $n$ is
multiplication by $n$, invertible in this field.

Take placement changes that are fifth powers of iterated
commutators of $n-1$ words from the frame-conjugate
$\gamma_3(F_2)$ list. Their first possible tensor term is in
degree $n-1$, where their values span $L_{n-1}(V)$. The factor 5
from the fifth powers is invertible. Left multiplication of a heavy
conjugator by such a change adds $[u,d]$ in degree $n$, where $u$
is its term in degree $n-1$ and $d$ is the fixed displacement of
the heavy factor. This follows by multiplying $U C U^{-1}$ and
comparing it with the original factor $C$. Both words have trivial
frame. The change is additive across cells because it starts in
degree $n$. As the displacements span $V$, these changes span
$[L_{n-1}(V),V]=L_n(V)$ by Jacobi. Choose integer signed powers
representing a cancelling combination in $\mathbf F_p$ to
complete the induction.

The placement changes have zero BF37 translation and leave the
exact exterior cancellation intact. The fifth powers lie in
$\gamma_{3(n-1)}(F_2)^5$, so their first possible ordinary
Magnus degree over $\mathbf F_5$ is $15(n-1)$. They also preserve
the earlier translation-based TL placement area. This argument
chooses new placements for each finite degree and field. It
makes no assertion about one placement clearing all degrees
or about characteristic five.

## Replay

```sh
rank=research/burnside-star/rank
scratch=$(mktemp -d)
node "$rank/PlacementExterior.cjs" "$rank/PlacementExteriorResidue.json" --export --broad > "$scratch/areas.json"
node "$rank/PlacementCubicInput.cjs" "$rank/PlacementExteriorResidue.json" "$rank/PlacementExteriorLift.json" "$scratch/areas.json" > "$scratch/cubic.in"
c++ -O3 -std=c++17 "$rank/PlacementCubic.cpp" -o "$scratch/cubic"
"$scratch/cubic" < "$scratch/cubic.in"
node "$rank/PlacementCubicInput.cjs" --lattices | python3 "$rank/PlacementCubicLattices.py"
```

The translation lattice check uses SymPy. The cubic replay uses Node
and a C++17 compiler. The integer lift is a certificate on exterior
coordinates. The fully expanded lifted word is not needed for this
test.
