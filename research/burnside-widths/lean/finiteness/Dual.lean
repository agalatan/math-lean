-- Dual.lean
import SymmetricLift

/-! The two recurrences are inverse up to conjugation by a fixed power of the parameter. -/
namespace Pentagon.Middle
open Function
variable {G : Type*} [Group G]
variable (five : ∀ a : G, a^5 = 1)
include five

private theorem toInv (a : G) : a^3 = (a^2)⁻¹ := by
  rw [← mul_eq_one_iff_eq_inv, ← pow_add, five]

private theorem sq (a : G) : (a^3)^2 = a := by
  rw [← pow_mul, show (3:ℕ)*2 = 5+1 by rfl, pow_succ, five, one_mul]

private theorem rt (a : G) : (a^2)^3 = a := by
  rw [← pow_mul, show (2:ℕ)*3 = 5+1 by rfl, pow_succ, five, one_mul]

def back (s h : G) := (h^2 * (s^2)⁻¹)^3*s
theorem next_back (s h : G) : next s (back s h) = h := by
  have E (u : G) : u*(s⁻¹*u*s) = (u*s⁻¹)^2*s^2 := by rw [pow_two (u*s⁻¹)]; group
  rw [next,E,back,mul_inv_cancel_right,sq five,inv_mul_cancel_right,rt five]

theorem back_next (s h : G) : back s (next s h) = h := by
  rw [back,next,sq five,show h*(s⁻¹*h*s)*(s^2)⁻¹=(h*s⁻¹)^2 by rw [pow_two (h*s⁻¹)]; group,
      rt five,inv_mul_cancel_right]

theorem dual_step (x y : G) : step x y = y * back ((y^2)⁻¹) x * y⁻¹ := by
  have a : ((y^2)⁻¹)^2 = y := by rw [← toInv five, sq five]
  rw [step,back,a,toInv five (x^2*y⁻¹),←toInv five y, pow_two (x^2*y⁻¹)]
  group
  simp only [show y ^ (2 : ℤ) = y*y by exact (zpow_natCast y 2).trans (pow_two y),mul_assoc]

omit five in
private theorem equiv_back (y x : G) (n : ℕ) :
    back ((y^2)⁻¹) (y^n*x*(y^n)⁻¹) = y^n * back ((y^2)⁻¹) x * (y^n)⁻¹ := by
  unfold back
  rw [pow_two (y^n*x*(y^n)⁻¹)]
  simp only [show ∀ u : G, u^3=u*u*u by intro u; rw [pow_succ,pow_two]]
  group
  simp only [show x ^ (2 : ℤ) = x*x by exact (zpow_natCast x 2).trans (pow_two x),mul_assoc]

theorem dual_iter (x y : G) (n : ℕ) :
    (fun z => step z y)^[n] x =
      y^n * (back ((y^2)⁻¹))^[n] x * (y^n)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, dual_step five, equiv_back, iterate_succ_apply', pow_succ' y]
    group

theorem dual_five (x y : G) :
    (fun z => step z y)^[5] x = x ↔ (next ((y^2)⁻¹))^[5] x = x := by
  rw [dual_iter five, five, one_mul, inv_one, mul_one]
  let s := (y^2)⁻¹
  constructor
  · intro h
    calc
      _ = (next s)^[5] ((back s)^[5] x) := congrArg ((next s)^[5]) h.symm
      _ = x := (show LeftInverse (next s) (back s) from next_back five s).iterate 5 x
  · intro h
    calc
      _ = (back s)^[5] ((next s)^[5] x) := congrArg ((back s)^[5]) h.symm
      _ = x := (show LeftInverse (back s) (next s) from back_next five s).iterate 5 x

#print axioms dual_step
#print axioms dual_five
end Pentagon.Middle
