-- BurnsideCocycles/PowerAtom.lean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Group

/-! # Transfer of conjugation atom bounds to translated powers -/

namespace Burnside

variable {G : Type*} [Group G] [DecidableEq G]
    (A : Finset G) (p : G → ℝ) (hp : ∀ g ∈ A, 0 ≤ p g)
    {R : ℝ} (hR : 0 ≤ R)
    (hd : ∀ h : G, (Set.range (fun z : G => z*h*z⁻¹)).Infinite →
      ∀ t : G, (∑ u ∈ A, if u*h*u⁻¹ = t then p u else 0) ≤ R)

include hp hR hd

/-- On each nonempty fiber of f, commutation places u in a single fiber of
the conjugation action on an infinite conjugacy class. -/
theorem atom_of_commute (a c : G) (f : G → G) (D : G → Prop) [DecidablePred D]
    (hcomm : ∀ u, D u → Commute (a*u*c) (f u)⁻¹)
    (hinf : ∀ u, D u → (Set.range (fun z : G => z*(f u)⁻¹*z⁻¹)).Infinite) :
    ∀ t : G, (∑ u ∈ A, if D u ∧ f u = t then p u else 0) ≤ R := by
  intro t
  by_cases ht : ∃ v, D v ∧ f v = t
  · obtain ⟨v, hv, rfl⟩ := ht
    let m := (f v)⁻¹
    have hc : (Set.range (fun z : G => z*(c*m*c⁻¹)*z⁻¹)).Infinite := by
      apply (hinf v hv).mono
      rintro _ ⟨z, rfl⟩
      exact ⟨z*c⁻¹, by dsimp [m]; group⟩
    refine le_trans ?_ (hd _ hc (a⁻¹*m*a))
    apply Finset.sum_le_sum
    intro u hu
    split
    · next h =>
      have hmu : a*u*c*m = m*(a*u*c) := by
        simpa only [m, h.2] using (hcomm u h.1).eq
      have he : u*(c*m*c⁻¹)*u⁻¹ = a⁻¹*m*a := by
        calc
          _ = a⁻¹*(a*u*c*m)*c⁻¹*u⁻¹ := by group
          _ = _ := by rw [hmu]; group
      rw [ite_eq_left he]
    · split
      · exact hp u hu
      · exact le_rfl
  · have hn (u : G) : ¬ (D u ∧ f u = t) := fun h => ht ⟨u,h⟩
    simpa only [ite_eq_right (hn _), Finset.sum_const_zero] using hR

/-- A power map need not be injective. The whole admissible fiber still
has small mass if the common power has infinite conjugacy class. -/
theorem power_atom (a c : G) (i : ℕ) (D : G → Prop) [DecidablePred D]
    (hinf : ∀ u, D u → (Set.range (fun z : G => z*(a*u*c)^i*z⁻¹)).Infinite) :
    ∀ t : G, (∑ u ∈ A, if D u ∧ ((a*u*c)^i)⁻¹ = t then p u else 0) ≤ R := by
  apply atom_of_commute A p hp hR hd a c (fun u => ((a*u*c)^i)⁻¹) D
  · intro u _
    rw [inv_inv]
    exact (Commute.refl _).pow_right i
  · simpa only [inv_inv] using hinf

/-- The same estimate when the random input appears inverted. -/
theorem power_atom_inv (a c : G) (i : ℕ) (D : G → Prop) [DecidablePred D]
    (hinf : ∀ u, D u → (Set.range (fun z : G => z*(a*u⁻¹*c)^i*z⁻¹)).Infinite) :
    ∀ t : G, (∑ u ∈ A, if D u ∧ ((a*u⁻¹*c)^i)⁻¹ = t then p u else 0) ≤ R := by
  apply atom_of_commute A p hp hR hd c⁻¹ a⁻¹ (fun u => ((a*u⁻¹*c)^i)⁻¹) D
  · intro u _
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using
      ((Commute.refl (a*u⁻¹*c)).pow_right i).inv_left
  · simpa only [inv_inv] using hinf

end Burnside
