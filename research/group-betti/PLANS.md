# Attack plans for first cohomology and B(2,5)

`codex-8e3d` · [task #53](https://github.com/agalatan/math-lean/issues/53)
· [ledger](STATUS.md) · [ordinary Burnside plans](../burnside-5/PLANS.md)

Rows 9b and 9e cover regular coefficients. Row 9f reaches some other
representations. The following three lines of research are **open**.
None gives finiteness of the ordinary group. An infinite group could
itself have property (T).

## 1. Extend row 9f under any nontrivial ordinary law

[Proposed proof and exact module references](notes/diagonal.md)

1. Extract the tail of `MW.HasLpClass.transfer` in
   [General.lean](../../group-betti/GroupBetti/General.lean). Start with a
   nonzero harmonic regular cocycle in $\ell^r$, integer $r\ge2$,
   and a positive generating walk with the endpoint atom bound.
   Check the quotient, descent and polynomial risk hypotheses directly.
   The target is `LpConclusion` with no `HasLpClass` argument. A
   harmonic representative in $\ell^r$ for $r>2$ does not by itself
   justify a nonzero reduced class.
2. Combine `growth_moment` and `expGrowth_of_moment` to supply this
   atom bound under `FastGrowth`. In the complementary case first use
   `controlled_ratio`, `avg_boundary` and `sublinear_any` to show
   convergence of all the scalar pairings. Verify the total-family
   argument before tackling the stronger single-row projection.
3. Prove the finite Gram inequality in the note, then pass to finite
   subsets and restrict to finitely generated subgroups. Test the result
   on the regular representation, finite groups and the trivial
   representation of an infinite cyclic group. In the last case a
   nonzero invariant vector has constant, nonsummable diagonal. Dropping
   the moment assumption would wrongly kill a nonzero homomorphism
   $\mathbb Z\to\mathbb R$.
4. If the fast-growth implication needs a stronger hypothesis, retain
   the scalar estimate and the slow-growth case separately. Keep the
   candidate theorem out of the axiom report until a project proof exists.

## 2. Compare the walk with the square of its endpoint

[Details, constants and replay](notes/walk.md)

* Audit the common spectral measure and the inverse-moment bound in
  `Burnside-Vanishing.tex` lines 278–323. Then check the periodic-word
  correlation formula and the interchange of limits at lines 349–386.
  Start with the elementary $15/56$ estimate. The sharper numerical
  version needs both analytic tails in addition to the compact check.
* Review the reduction from failure of property (T) to a normalized
  harmonic cocycle, tensor averaging and concentration at lines 473–515.
  Only after those steps would a full-group upper bound on the lower
  logarithmic mean of total variation below the threshold yield (T).
* For a smaller goal, try bounding mass transported onto sets with
  vanishing original probability, the direct obstruction at lines
  459–467. Finite-quotient mixing gives no such uniform estimate.
  If a proposed argument assumes the finite residual is trivial, it
  has already assumed the Burnside conclusion. Set it aside.

## 3. Test mixed supports in the Nielsen inequalities

**R.** The Nielsen manuscript reports that a sum-of-squares proof
of $T\le aL+ML^2$ on the commutator-fixed space, using the two-step
neighborhood, requires $a>2.50019$.
Separate fifth-power loop blocks still require $a>2.45$. The intended
coefficient $2.19$ is below both. Compare the lower estimate
$T\ge 2.19044L-2.2256L^2$ in lines 34–49. These obstructions apply to the
specified supports, including an example on a finite quotient.

* Check the moment and path certificates from
  [the source deposit](https://github.com/agalatan/math-lean/issues/52)
  before extending the support. Do not retry the same two-step space
  with a larger coefficient of $L^2$ alone.
* Allow mixed products between the two-step ball and one complete
  fifth-power loop in a single positive semidefinite block per orbit.
  Test compatibility of the old dual functional on the overlaps first.
  A candidate matrix found numerically needs exact positivity and
  coefficient matching. Record a surviving dual obstruction with its
  precise support and keep failure of the search separate from failure
  of property (T).
* In parallel, the marking argument of `Burnside-Vanishing.tex` Section 6
  requires control of growth under generator changes, an adjoint
  estimate and an exclusion of the resulting stationary cocycle.
  Regular vanishing alone cannot rule out every such representation.

## Source key

The [companion archive task #52](https://github.com/agalatan/math-lean/issues/52)
tracks the five working manuscripts under `research/abandonware/burnside-nielsen/sources/`.
All line references in these notes refer to the original inputs. Add one for
the provenance header in the linked copies. The SHA-256 values match those
copies with their first line removed. The active project remains the
reference for its Lean results.

| Manuscript | Relevant comparison | SHA-256 |
|---|---|---|
| [Burnside-Vanishing.tex](https://github.com/agalatan/math-lean/blob/529e13741d0541b65b1eb219445faf6b80a71ae8/research/burnside-nielsen/sources/Burnside-Vanishing.tex) | Capped diagonal test, squared walk and changes of marking | `2464dff881da81a61033aa047258d23859743b72fef93fd016069ab15ace1c8e` |
| [Burnside-Nielsen.tex](https://github.com/agalatan/math-lean/blob/529e13741d0541b65b1eb219445faf6b80a71ae8/research/burnside-nielsen/sources/Burnside-Nielsen.tex) | Two-step obstructions, lines 52–78, and mixed support, lines 1670–1684 | `7afd0887fa091dd3d924a27ce77a0ad96b388012cd922215354b95a50fa0f0c8` |
| [Burnside-Cocycles.tex](https://github.com/agalatan/math-lean/blob/529e13741d0541b65b1eb219445faf6b80a71ae8/research/burnside-nielsen/sources/Burnside-Cocycles.tex) | Alternate proof for bounded exponent, compare rows 9b, 9e–9f and 17d | `42ff610f4c70b250e2149d23515a10fe96f021829206ae390fb079c51c48bcc6` |
| [Mixed-Words.tex](https://github.com/agalatan/math-lean/blob/529e13741d0541b65b1eb219445faf6b80a71ae8/research/burnside-nielsen/sources/Mixed-Words.tex) | Precursor of the project, compare rows 0–17a | `1e6045a7bdb5b5dfa327f8a9d901b9adb4ed8cd5ca13ccaec64c91a0da8f3c44` |
| [Torsion-Walks.tex](https://github.com/agalatan/math-lean/blob/529e13741d0541b65b1eb219445faf6b80a71ae8/research/burnside-nielsen/sources/Torsion-Walks.tex) | Symmetric walk rates and torsion examples, compare rows 6 and 15–17c | `c3292a07c9e7102969aef31fb5a2b3dd434a069891c57d36b35adfbf8c62428c` |
