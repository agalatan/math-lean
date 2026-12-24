# The degree-13 obstruction at the cubic placement

Continue the placement model in [PlacementFive](PlacementFive.md) and the literal
cubic hit recorded in [#829](https://github.com/agalatan/math-lean/issues/829).
Here the test is the characteristic-five restricted Magnus projection used in
[JointProduct](JointProduct.cjs), through degree 13 with short root bound four.
Keep the same 83 fifth-power cells, and allow changes of conjugator on the 76
heavy cells. The residual of the fixed cubic hit has 11 nonzero projected
coordinates, all indexed by degree-13 monomials. Short-law factors have zero
projection. The result below concerns this fixed witness in this truncation.
The ordinary word problem for the marked word remains open.

## Restricting translation

Write (F=F(a,b)), (Gamma_i=gamma_i(F)), and let (T) be the integral BF37
translation lattice of (Gamma_3) in the 20 survivor coordinates used in the
earlier placement tests. Translation is a homomorphism on (Gamma_3). Its
image (T_i) on (Gamma_i), for (ige 3), maps to (V_i) in (T/5T).

The two weight-three Lyndon commutators normally generate (Gamma_3). After
killing them the basic commutator is central. Conjugation on translations
factors through the 125 frames, so the two frame orbits generate (T). The
images at the next weights are computed by applying (1-a) and (1-b) to
the preceding subspace and taking their span. To see the recursion, the
operation (tmapsto (1-g)t) for any word (g) decomposes by its letters.
Each term can be written with (1-a) or (1-b) on the left and a translate
of (t) on the right, using (1-xy=(1-x)y+(1-y)). Inverse letters give the
same images. Each (V_i) is stable under the frame action.

An integral Hermite basis first normalizes (T). Over (mathbf F_5) the
dimensions of (V_3,V_4,V_5,V_6) are (20,18,15,13). The maps from the
mod-five weight-three and weight-four Hall layers onto
(V_3/V_4) and (V_4/V_5) are isomorphisms by dimensions (2,3).
If (uinGamma_3) has translation zero in (T/5T), its weight-three
coordinates are therefore divisible by five. Remove fifth powers of
weight-three words to put (u) in (Gamma_4) with the same normalized
translation. The weight-four coordinates are then divisible by five.
Remove fifth powers of weight-four words to reach (Gamma_5). Both
operations preserve the Magnus series through degree 13 in characteristic five.

With the six weight-five Lyndon words in order
`aaaab, aaabb, aabab, aabbb, ababb, abbbb`, the allowed leading terms lie
in the kernel of their translation map into (V_5/V_6). The checked basis is

```text
1 0 0 0 0 0
0 2 1 0 0 0
0 0 0 4 1 0
0 0 0 0 0 1
```

## Checking the placement change

Let (X_i) be the log of a fixed fifth-power cell through degree 13.
A left change of conjugator from (Gamma_5) with augmentation part (U_i)
changes the projected log of the whole residual by the projected
([U_i,X_i]). Indeed (U_i) and (X_i) start in degree at least five.
An interaction involving a second (U_i), a different cell or the prefix
(J_2^{-1}) starts in degree at least fifteen. The prefix also starts in
degree at least five, which the script checks when taking its product log.
The Hall coordinates of (U_i) through degree eight suffice since the
commutator adds at least five degrees.

The replay checks that every weight-six through weight-eight Hall column
projects to zero on all 76 heavy cells. The four allowed combinations of
weight-five columns also project to zero. Thus every normalized
zero-translation change on these cells leaves the degree-13 obstruction
unchanged. Even removing the translation constraint gives a rank-two
correction space that misses the target. With zero-based indices of the
projected rows, the functionals and values on the negative residual are

| Allowed correction space | Functional | Value |
|---|---|---:|
| Normalized zero translation in (Gamma_3) on every heavy cell | (x_{95}) | (1) |
| Arbitrary (Gamma_5) on every heavy cell | (3x_{83}+4x_{86}+x_{95}) | (1) |

Both functionals evaluate to zero on every corresponding column. Coordinate
95 has monomial bits `0010110011011`, with 0 for (a) and 1 for (b).
For this replay it suffices to retain the 12 additional placement edits
of the cubic hit in [the witness data](PlacementMagnusWitness.json).
The other edits in that hit are fifth powers from (Gamma_3) and therefore
invisible at this cutoff. The appended short-law factors are killed by the
projection.

## Replay

From this directory, with Node and Python with SymPy installed:

```bash
node PlacementMagnusWeight.cjs --lattices | python3 PlacementMagnusWeight.py > /tmp/placement-magnus-constraints.json
node PlacementMagnusWeight.cjs PlacementExteriorResidue.json PlacementMagnusWitness.json /tmp/placement-magnus-constraints.json | python3 PlacementMagnusWeight.py
```

Next, vary the normalized translations across cells while enforcing the
joint exterior and cubic constraints. At degree 13 a (Gamma_3) adjustment
can be expanded to second order per cell. Three insertions into a fifth-power
cell start in degree (3+3+3+5=14) and two changed cells interact only from
degree (8+8=16). Weight-six and higher responses remain zero as the
lower-weight edits change because the first change in the cell starts in
degree eight. This gives a finite set of exact coefficients to check in
the joint system.
