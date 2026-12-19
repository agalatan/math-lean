-- codex-2f29, check of the short hypotheses of BS14a at math-lean PR 110, af52e09
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
The stated two mixed powers and twist relation do not force the adjacent
rows to commute in PSL₂. The missing k = 2 law really fails on this example.
-/

namespace Burnside5.Burnside.TwistEleven

open Matrix
open scoped MatrixGroups

abbrev S := SL(2, ZMod 11)
abbrev P := PSL(2, ZMod 11)
def U : S := .mk !![5, 0; 0, 9] (by rw [det_fin_two_of]; decide +kernel)
def A : S := .mk !![3, 0; 1, 4] (by rw [det_fin_two_of]; decide +kernel)
def B : S := .mk !![3, 0; 3, 4] (by rw [det_fin_two_of]; decide +kernel)
def C : S := .mk !![3, 0; 9, 4] (by rw [det_fin_two_of]; decide +kernel)
def W : S := .mk !![9, 0; 7, 5] (by rw [det_fin_two_of]; decide +kernel)
def K : S := .mk !![1, 0; 7, 1] (by rw [det_fin_two_of]; decide +kernel)
def D : S := .mk !![1, 0; 9, 1] (by rw [det_fin_two_of]; decide +kernel)

def π : S →* P := QuotientGroup.mk' _
def twist {G : Type} [Group G] (u a : G) : G :=
  let b := u⁻¹ * a * u
  b * a ^ 2 * (u⁻¹ * b * u)⁻¹

set_option maxHeartbeats 1500000 in
theorem products :
    U ^ 5 = 1 ∧ A ^ 5 = 1 ∧ (A * U ^ 4) ^ 5 = 1 ∧ (A * U) ^ 5 = 1 ∧
    A * U = U * B ∧ B * U = U * C ∧ B * A ^ 2 = W * C ∧ A * W = W * A ∧
    A * B = B * A * K ∧ (A * U ^ 3) ^ 5 = D := by
  repeat' apply And.intro
  all_goals
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel

theorem noncentral : π K ≠ 1 ∧ π D ≠ 1 := by
  have check (M : S) (ne : (U * M) 1 0 ≠ (M * U) 1 0) : π M ≠ 1 := by
    intro eq
    have mem : M ∈ Subgroup.center S := QuotientGroup.eq_one_iff _ |>.mp eq
    exact ne (congrArg (fun m : S ↦ m 1 0) (Subgroup.mem_center_iff.mp mem U))
  exact ⟨check K (by decide +kernel), check D (by decide +kernel)⟩

theorem counterexample :
    ∃ u a : P, u ^ 5 = 1 ∧ a ^ 5 = 1 ∧ (a * u⁻¹) ^ 5 = 1 ∧ (a * (u ^ 4)⁻¹) ^ 5 = 1 ∧
      Commute a (twist u a) ∧ ¬ Commute a (u⁻¹ * a * u) ∧ (a * (u ^ 2)⁻¹) ^ 5 ≠ 1 := by
  obtain ⟨hu, ha, h1, h4, hb, hc, hw, hcomm, hk, h2⟩ := products
  have inv : U⁻¹ = U ^ 4 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hu])
  have inv2 : (U ^ 2)⁻¹ = U ^ 3 := inv_eq_of_mul_eq_one_right (by rw [← pow_add]; exact hu)
  have inv4 : (U ^ 4)⁻¹ = U := inv_eq_of_mul_eq_one_right (by rw [← pow_succ]; exact hu)
  have shift : U⁻¹ * A * U = B := by rw [mul_assoc, hb, inv_mul_cancel_left]
  have shift' : U⁻¹ * B * U = C := by rw [mul_assoc, hc, inv_mul_cancel_left]
  refine ⟨π U, π A, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← map_pow, hu, map_one]
  · rw [← map_pow, ha, map_one]
  · rw [← map_inv, inv, ← map_mul, ← map_pow, h1, map_one]
  · rw [← map_pow, ← map_inv, inv4, ← map_mul, ← map_pow, h4, map_one]
  · unfold twist
    simp only [← map_inv, ← map_mul, ← map_pow, shift, shift', hw, mul_inv_cancel_right]
    change π A * π W = π W * π A
    rw [← map_mul, ← map_mul, hcomm]
  · rw [← map_inv, ← map_mul, ← map_mul, shift]
    intro comm
    have e : π (A * B) = π (B * A) := by rw [map_mul, map_mul, comm.eq]
    rw [hk, map_mul] at e
    exact noncentral.1 (mul_left_cancel (e.trans (mul_one _).symm))
  · rw [← map_pow, ← map_inv, inv2, ← map_mul, ← map_pow, h2]
    exact noncentral.2

end Burnside5.Burnside.TwistEleven
