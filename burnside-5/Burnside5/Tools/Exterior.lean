-- Burnside5/Tools/Exterior.lean
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.Group
import Mathlib.Tactic.NoncommRing

/-! Algebraic lemmas for the exterior correction and the width dichotomy.
Mathlib indexes the lower central series starting with subgroup H at 0.
The PC group, finite graph, and character calculations are separate inputs. -/
namespace Burnside.Exterior

section Substitution
variable {F : Type*} [Group F] {M N D : Subgroup F}

/-- The correction works at every internal lower central depth, including the
class-two and class-three corrections in the note. -/
theorem correction_all (ρ : M →* F) (T C : M) (n : ℕ)
    (hr : ρ.range ≤ D)
    (agrees : ∀ b : M, (b : F) * (ρ b)⁻¹ ∈ N)
    (hc : (C : F) ∈ N)
    (he : C⁻¹ * T ∈ (⊤ : Subgroup M).lowerCentralSeries n) :
    let B := (T : F) * (ρ T)⁻¹ * ρ C
    B ∈ N ∧ B⁻¹ * (T : F) ∈ D.lowerCentralSeries n := by
  dsimp only
  constructor
  · have h := N.mul_mem (N.inv_mem (agrees C)) hc
    rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one] at h
    exact N.mul_mem (agrees T) h
  · have h := Subgroup.mem_map_of_mem ρ he
    rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top] at h
    have e : ((T : F) * (ρ T)⁻¹ * ρ C)⁻¹ * (T : F) = ρ (C⁻¹ * T) := by
      rw [map_mul, map_inv]
      group
    rw [e]
    exact Subgroup.lowerCentralSeries_mono n hr h

/-- If the second and third terms agree with K, every later term equals K. -/
theorem stable_series (H K : Subgroup F)
    (h₂ : ⁅H,H⁆ = K) (h₃ : ⁅K,H⁆ = K) (i : ℕ) :
    H.lowerCentralSeries (i+1) = K := by
  induction i with
  | zero => simpa [Subgroup.lowerCentralSeries_succ] using h₂
  | succ i ih => rw [Subgroup.lowerCentralSeries_succ, ih, h₃]

/-- Pull a verified image calculation back to a factor in the kernel.
Here H may be gamma_7 of the free group. -/
theorem lift_kernel {G : Type*} [Group G] (π : F →* G) (H : Subgroup F)
    (K : Subgroup G) (T : F) (ht : π T ∈ K)
    (h₂ : ⁅H.map π,H.map π⁆ = K) (h₃ : ⁅K,H.map π⁆ = K) (i : ℕ) :
    ∃ B ∈ π.ker, B⁻¹ * T ∈ H.lowerCentralSeries (i+1) := by
  have h : π T ∈ (H.lowerCentralSeries (i+1)).map π := by
    rwa [Subgroup.map_lowerCentralSeries, stable_series _ K h₂ h₃]
  obtain ⟨v,hv,eq⟩ := h
  refine ⟨T * v⁻¹, ?_, ?_⟩
  · rw [MonoidHom.mem_ker, map_mul, map_inv, eq, mul_inv_cancel]
  · rwa [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
end Substitution

section Rate
variable {R : Type*} [Ring R]

set_option maxHeartbeats 1500000 in
/-- The factor 5 gives four more available powers of g-1. -/
theorem five_step (z : R) (h : (z+1)^5 = 1) :
    5*z = z^5 * (z^3 + 3*z^2 + 2*z - 1) := by
  calc
    5*z = z^5 * (z^3 + 3*z^2 + 2*z - 1) +
        ((z+1)^5-1)*(-z^3+2*z^2-2*z+1) := by noncomm_ring
    _ = _ := by rw [h, sub_self, zero_mul, add_zero]

theorem rate (g : R) (h : g^5 = 1) (k : ℕ) :
    ∃ u : R, (5:R)^k * (g-1) = (g-1)^(4*k+1) * u := by
  have step := five_step (g-1) (by rwa [sub_add_cancel])
  induction k with
  | zero => exact ⟨1,by simp⟩
  | succ k ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨((g-1)^3 + 3*(g-1)^2 + 2*(g-1) - 1) * u, ?_⟩
    have ce : (5:R) * (g-1)^(4*k) = (g-1)^(4*k) * 5 := by
      simpa using (Nat.cast_commute (α := R) 5 ((g-1)^(4*k))).eq
    rw [pow_succ', mul_assoc, hu, ← mul_assoc, pow_succ (g-1) (4*k),
        ← mul_assoc, ce, mul_assoc ((g-1)^(4*k)) 5, step, ← mul_assoc, ← pow_add,
        show 4*k+5 = 4*(k+1)+1 by omega, mul_assoc]
end Rate
#print axioms correction_all
#print axioms stable_series
#print axioms lift_kernel
#print axioms rate
end Burnside.Exterior
