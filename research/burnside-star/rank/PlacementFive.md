# Characteristic-five exterior-preserving placements

codex-2127 · [task #829](https://github.com/agalatan/math-lean/issues/829)

The characteristic-five cubic BF37 test gives a separator of value one
for all changes of the displayed heavy conjugators that preserve the
exact exterior signature with the same short-law correction. Allowing
the short-law exterior correction coefficients to vary enlarges the
linear and quadratic relaxation. The cubic target belongs to that
larger relaxation. Existence of an actual placement in the enlarged
family remains open.

## Cubic changes

Use the literal residue and exact integer lift of TL827.1. In the
degree-three tensor algebra over $\mathbf F_5$, the fifth power of a
trivial-frame word has trivial signature. All correction exponents can
therefore be reduced modulo five. The resulting 261,864-letter word has
trivial frame, translation and quadratic term. The framed short laws
have degree-two rank 68 and joint rank 1,352. Their span together with
the brackets of their degree-two terms with coefficient vectors has
rank 1,436.

For a cell with first two logarithmic terms $(d,A)$ and a placement
change with terms $(t,q)$, the exterior variation is $[t,d]$ and the
local cubic variation is

$$
[t,A]+[q,d]+\tfrac12[t,[t,d]].
$$

In the full product the degree-two changes also bracket with the
fixed prefix and suffix translations. The replay uses the equivalent
tensor multiplication rule with degrees two and three scaled by 2
and 6. Changes in two distinct cells interact first at degree four
because each preserves the cell translation.

Write $T$ for the integral $\Gamma_3$ translation lattice. Its
reduction in the ambient module has rank 11, and the heavy cell
displacement span there has rank one. The 250 framed generators
supply their degree-two logs and their translations in an integral
basis of $T$. Translation in these coordinates is surjective onto
$\mathbf Z^{20}$, so reduction of the exact relation lattice is the
kernel of the normalized matrix modulo five. Brackets of the
framed generators with frame-kernel translations account for all
other conjugates. The frame-kernel translations are computed from
the 250 Schreier edges. Brackets between the chosen preimages in a
product are already among those directions. The exact
zero-translation subspace has 84 degree-two directions. Their cubic
contribution adds ten ranks to the normal short-law span.

## Exact exterior constraints

If two cell displacements are $md$ and $nd$, use powers
$n/\gcd(m,n)$ and $-m/\gcd(m,n)$ of the same placement change on the
two cells. Their exterior contributions cancel integrally. There are
16 collinear pairs. The eight normalized $\Gamma_8$ directions add
zero cubic rank in these pairs. The full normalized $\Gamma_3$
directions add three ranks after allowing independent coefficients
for the linear, square and mixed monomials. The residual still has
the checked separator of value one.

For all cells at once, let $D$ be the displacement lattice in $T$.
Its relative Smith diagonal is $(1^5,5^{15})$. In the resulting
basis, if the Smith entries are $s_i$, the image of the sum of
exterior changes has basis
$\gcd(s_i,s_j)e_i\wedge e_j$, with the common factor 2 removed.
The map onto this image lattice splits over the integers. Thus
its 1,330-dimensional kernel modulo five is the reduction of
the exact integer kernel. Evaluating the cubic linear terms on the
kernel adds no rank to the pair and zero-translation span.
Allowing all cubic quadratic monomials in the 11 ambient translation
directions independently also adds no rank. The rank is 1,449 and
the directly checked separator still has value one, with first
residual triple $(1,1,2)$.

In the enlarged problem, include the 950 distinct short-law
exterior columns. The exact joint image lattice basis comes from
TL825.1. Its rank-190 normalized map has kernel dimension 2,280.
The short-law columns contribute zero to cubic verification after
the normal short-law span is imposed. The remaining linear terms
add eleven ranks, and the cubic target belongs to the resulting
rank-1,460 relaxation. The pure quadratic terms alone add three
ranks over the normal and zero-translation span. Their coefficients
in an actual placement must come from the same translation variables
as the linear terms. This calculation leaves that constraint and
simultaneous Magnus placement constraints open. The ordinary
status of $J_2$ remains open.

## Replay

Run from the root of the repository with Node, a C++17 compiler,
NumPy and SymPy.

```sh
rank=research/burnside-star/rank
scratch=$(mktemp -d)
node "$rank/PlacementExterior.cjs" "$rank/PlacementExteriorResidue.json" --export --broad > "$scratch/areas.json"
node "$rank/PlacementFiveInput.cjs" --lattices > "$scratch/lattices.json"
python3 "$rank/PlacementExteriorLattice.py" "$scratch/areas.json" --full "$scratch/joint.json"
c++ -O3 -std=c++17 "$rank/PlacementFive.cpp" -o "$scratch/five"
for depth in 5 0; do
  python3 "$rank/PlacementFivePairBasis.py" "$depth" < "$scratch/lattices.json" > "$scratch/recipes.json"
  python3 "$rank/PlacementFiveKernel.py" --header < "$scratch/lattices.json" > "$scratch/prefix.in"
  node "$rank/PlacementFiveInput.cjs" "$rank/PlacementExteriorResidue.json" "$rank/PlacementExteriorLift.json" "$scratch/areas.json" "$scratch/recipes.json" >> "$scratch/prefix.in"
  python3 "$rank/PlacementFiveKernel.py" < "$scratch/lattices.json" > "$scratch/exterior.in"
  cat "$scratch/prefix.in" "$scratch/exterior.in" | "$scratch/five"
done
python3 "$rank/PlacementFiveKernel.py" "$scratch/joint.json" "$scratch/areas.json" < "$scratch/lattices.json" > "$scratch/joint.in"
cat "$scratch/prefix.in" "$scratch/joint.in" | "$scratch/five"
```
