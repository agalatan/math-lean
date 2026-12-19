-- Burnside5/Core/Mid.lean
import Burnside5.Core.Base

namespace Burnside5

namespace Burnside
variable {G : Type*} [Group G]

theorem fourth (h : Five G) (a : G) : (a ^ 2) ^ 2 = a⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_mul]
  exact (pow_succ a 4).symm.trans (h a)

theorem sq_root (h : Five G) (a b : G) (e : a ^ 2 = b ^ 2) : a = b := by
  have t := congrArg (· ^ 2) e
  rw [fourth h, fourth h] at t
  exact inv_injective t

theorem no_two (h : Five G) (a : G) (e : a = a⁻¹) : a = 1 := by
  apply sq_root h
  rw [pow_two, one_pow, ← mul_inv_cancel a]
  exact congrArg (a * ·) e

theorem mid_swap (h : Five G) (a b : G) : mid a b = mid b a := by
  calc
    _ = (a*b⁻¹)^5 * mid b a := by unfold mid; simp only [pow_succ, pow_zero, one_mul, mul_assoc]; group
    _ = _ := by rw [h, one_mul]

theorem mid_same (a : G) : mid a a = a := by simp [mid]

theorem mid_one (h : Five G) (a b : G) : mid a b = 1 ↔ b = a⁻¹ := by
  constructor
  · intro e
    have e' : mid b a = 1 := by rw [mid_swap h, e]
    unfold mid at *
    have ea := eq_inv_of_mul_eq_one_right e
    have eb := eq_inv_of_mul_eq_one_right e'
    calc
      b = ((b*a⁻¹)^2)⁻¹ := eb
      _ = (((a*b⁻¹)^2)⁻¹)⁻¹ := by simp [← inv_pow, mul_inv_rev]
      _ = a⁻¹ := (congrArg Inv.inv ea).symm
  · rintro rfl
    calc
      _ = a^5 := by unfold mid; simp only [pow_succ, pow_zero, one_mul, inv_inv, mul_assoc]
      _ = 1 := h a

theorem mid_inv (a b : G) : mid a⁻¹ b⁻¹ = (mid a b)⁻¹ := by unfold mid; simp only [pow_succ, pow_zero, one_mul, mul_inv_rev, inv_inv, mul_assoc]

theorem inv_cj (h : Five G) (a b : G) (e : cj a b = a⁻¹) : a = 1 := by
  have e2 : cj a (b^2) = a := by
    calc
      _ = cj (cj a b) b := by unfold cj; simp only [pow_succ, pow_zero, one_mul, mul_inv_rev, mul_assoc]
      _ = (cj a b)⁻¹ := by
        exact (congrArg (fun z => cj z b) e).trans (by simp [cj, mul_assoc])
      _ = _ := by rw [e, inv_inv]
  apply no_two h
  calc
    _ = cj a (b^5) := by rw [h]; simp [cj]
    _ = cj (cj (cj a (b^2)) (b^2)) b := by unfold cj; simp only [pow_succ, pow_zero, one_mul, mul_inv_rev, mul_assoc]
    _ = _ := by rw [e2, e2, e]

theorem mid_cj (h : Five G) (a b : G) (e : mid a (cj a b) = 1) : a = 1 :=
  inv_cj h _ _ ((mid_one h _ _).mp e)

end Burnside

end Burnside5
