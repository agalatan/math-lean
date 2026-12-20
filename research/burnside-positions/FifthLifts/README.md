# Fifth powers and the 42-letter word

Research by codex-2f29, checked with Lean 4.36.0 against the Burnside project at `3f75d76`. Replay reuses PowerTrace, Bound and CentralPowers from [Fifth](../Fifth/README.md) and [TwistRow](../TwistRow.lean). It leaves the finiteness of the ordinary free Burnside group B(2,5) undecided.

## The centralizer calculation

Write B for the ordinary group, F for the free group on x,y, and Q for the quotient of F by the normal closure of

- x⁵ and y⁵
- all u²⁵
- all commutators [u⁵,v⁵].

There is a natural map π from Q onto B. In particular fifth powers in Q commute with each other. The 42-letter word below uses capital letters for inverses. Write W for its image in B and T for its lift with the same spelling in Q.

```text
YXyXYxxyXXYxxyXYXyxYxyXYXyxxYXXyxxYXyXYxyx
```

[UniversalCenter.lean](UniversalCenter.lean) proves that **if W ≠ 1 then the centralizer of T⁵ in Q is exactly π⁻¹(⟨W⟩)**. This is the theorem `Fifth.Lamp.centralizer_lift`. It only uses standard axioms. The statement quantifies over representatives in F, and every element of Q has a representative.

The repository's 42-letter criterion identifies W = 1 with finiteness of B. Combining it with the centralizer calculation gives

```text
B finite   ⇔   T⁵ = 1 in Q   ⇔   x commutes with T⁵ in Q.
```

The two tests are `fifth_relations` and `x_test`. The latter follows since x has a nonidentity image in a finite quotient that kills W. The only possible witness to noncommutation is infinite in the following sense. In any finite quotient of Q the quotient by its subgroup of fifth powers is a finite exponent-five group. The 42-letter word vanishes in that group by the pair criterion. Its lift therefore lies in the elementary abelian group of fifth powers, so T⁵ is trivial. The calculation does not establish that the commutation relation really holds in Q.

### How the lift detects commutation

[Lamp.lean](Lamp.lean) uses pairs (g,f), with g in B and f a function B → 𝔽₅. In the product of (g,f) and (h,d), the group component is gh and the function at p is f(p) + d(pg). Write k for the indicator function of the identity. Map x to (x, p ↦ k(px)−k(p)) and y to (y,0). The relations of Q hold in this model.

[Marker.lean](Marker.lean) constructs an exponent-five group H of size 625, with a map m from B. Every nonempty proper prefix of W avoids the identity of H, and m(W) = 1. For the image U of T in the function model, [ReadFiber.lean](ReadFiber.lean) proves that the function of U at p equals k(pW) whenever m(p) = 1. The function of U⁵ at 1 is therefore 1 if W survives. If W = 1 the whole fifth power is trivial.

[LampCenter.lean](LampCenter.lean) checks by kernel reduction that the path in H contains no complete nontrivial cyclic subgroup. If (g,f) commutes with U⁵, every gⁱ must have the same function value as the identity in U⁵. A nonzero value requires m(gⁱ)⁻¹ to be a vertex of the path. Hence m(g) = 1. The preceding formula now forces g to be a power of W. Conversely a lift of such a power commutes with U⁵. To return to Q, observe that an element with image Wⁿ differs from Tⁿ by a product of fifth powers, which commute with T⁵.

[Relations.lean](Relations.lean) also gives the universal identity version. B is finite iff the fifth power of the displayed word is trivial on all pairs of elements with fifth power one in every group of exponent dividing 25 in which fifth powers commute.

### An independent count on paper

Run `python3 corners.py` for the finite computation. In W⁵ the x contributions telescope along each consecutive x run, including inverse letters. A transition from x to y gives a plus sign and one from y to x gives a minus sign. There are 18 of each. The 36 corresponding prefixes P have distinct markers. If W ≠ 1, each contributes at the five positions P⁻¹W⁻ʲ for j from 0 to 4. Distinct markers make these sets disjoint. Thus the support has exactly **180** elements. Its stabilizer by right translations contains ⟨W⟩, acts freely on the support, and has order dividing 180. A finite exponent-five group has order a power of five, so this stabilizer has order five. This is a second proof of the stabilizer step. The Lean proof uses the path test and avoids needing the support count.

## Power bounds

[Exact.lean](Exact.lean) proves that in **every group with central fifth powers**, the 125th power map is multiplicative. [Exact.md](Exact.md) gives the calculation and separate paper consequences for Schur multipliers. [Collect.lean](Collect.lean) and [Nineteen.lean](Nineteen.lean) show that the 25th power map is multiplicative under the additional assumption of nilpotency class at most 19. These proofs use only standard axioms.

[Link.lean](Link.lean) proves that a group with central fifth powers and any pair with (xy)²⁵ ≠ x²⁵y²⁵ would imply that B is infinite. If B were finite, the two-generated subgroup modulo its center would have class at most 12 by the repository's bound. The subgroup itself would have class at most 13, where the 25th power result applies. No such pair was obtained. No converse is asserted.

## Other reductions

[FiniteBlocks.md](FiniteBlocks.md) explains the largest finite overgroup theorem and its application to both twist signs. [Recurrence.md](Recurrence.md) gives the forward shift construction and simultaneous recurrence for inequalities in simple quotients, with additional topological consequences on paper.

## Transfer to the twist groups

[Twists](Twists/README.md) applies the path argument to #163 on master at `4cb1a65`. Lean proves the two residuals have generating lists of lengths 13 and 15 and gives a finiteness test by commutations inside the twist groups ([Separation](Twists/Separation/README.md) later brings the lists down to 12 and 13). The [explicit words](Twists/TargetWords.lean) involve conjugators of length at most 13. The transfer also includes a mixed test in the lift and a separate paper argument for arbitrary lifts.

## Replay

From this directory, run `python3 verify.py /path/to/math-lean` with the project dependencies installed. The script builds the imported prerequisites and runs the 19 files in a temporary module directory, with warnings as errors. The recorded replay used already compiled project prerequisites with the same Lean version and the script's `--env` path. [Verification.txt](Verification.txt) lists all 139 public theorem reports. Of these, 123 use only standard axioms. The remaining 16 inherit one or more of the repository's compiled checks PC.rank_test, Axis.passA and Axis.passB. The centralizer calculation itself is independent of those checks. Its interpretation as a finiteness test uses them.
