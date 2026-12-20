-- codex-2f29
import Burnside5.Core.Base

/-! A three-relator identity in arbitrary groups. Each line in `eliminate` is a
free reduction of conjugated products of two already known relators. -/
namespace Burnside5.Burnside.Petresco
variable {G : Type*} [Group G]

private def turn (g : G) (rev : Bool) (t : G) := t⁻¹ * (if rev then g⁻¹ else g) * t

private theorem turn_one {g : G} (h : g = 1) (r : Bool) (t : G) : turn g r t = 1 := by
  simp [turn, h]

private theorem join {g h : G} (e : g = 1) (f : h = 1)
    (r : Bool) (s : G) (t : Bool) (u : G) (v : Bool) (w : G) :
    turn (turn g r s * (turn h t u)⁻¹) v w = 1 :=
  turn_one (mul_inv_eq_one.mpr ((turn_one e r s).trans (turn_one f t u).symm)) v w

set_option maxHeartbeats 3000000 in
theorem eliminate {a b c : G}
    (h1 : a^2 * b^2 * c = 1)
    (h2 : a^3 * b^4 * c^3 = 1)
    (h3 : a^4 * b^7 * c^7 = 1) :
    a = 1 ∧ b = 1 ∧ c = 1 := by
  simp only [pow_succ, pow_zero, one_mul] at h1 h2 h3
  have h4 : a⁻¹ * c⁻¹ * c⁻¹ * c⁻¹ * b⁻¹ * b⁻¹ * c = 1 := by
    simpa only [turn, Bool.false_eq_true, ite_false, ite_true, mul_inv_rev, inv_inv,
      inv_one, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, mul_inv_cancel,
      inv_mul_cancel, one_mul, mul_one] using
      join h2 h1 true (a * a * a * b) true (c⁻¹ * b⁻¹)
        false (b⁻¹ * a⁻¹ * a⁻¹)
  have h5 : a⁻¹ * a⁻¹ * c * c * a * c⁻¹ = 1 := by
    simpa only [turn, Bool.false_eq_true, ite_false, ite_true, mul_inv_rev, inv_inv,
      inv_one, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, mul_inv_cancel,
      inv_mul_cancel, one_mul, mul_one] using
      join h4 h1 true (c⁻¹ * b) false (c⁻¹ * b⁻¹)
        false (b * c * a * a)
  have h6 : a⁻¹ * c⁻¹ * c⁻¹ * c⁻¹ * c⁻¹ * c⁻¹ * b⁻¹ * b⁻¹ * b⁻¹ * b⁻¹ * a⁻¹ * c = 1 := by
    simpa only [turn, Bool.false_eq_true, ite_false, ite_true, mul_inv_rev, inv_inv,
      inv_one, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, mul_inv_cancel,
      inv_mul_cancel, one_mul, mul_one] using
      join h5 h2 true (a⁻¹ * a⁻¹) false (1)
        false (a * a * c)
  have h7 : a⁻¹ * a⁻¹ * a⁻¹ * a⁻¹ * c⁻¹ * c⁻¹ * a * c⁻¹ * a * b⁻¹ * b⁻¹ * b⁻¹ = 1 := by
    simpa only [turn, Bool.false_eq_true, ite_false, ite_true, mul_inv_rev, inv_inv,
      inv_one, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, mul_inv_cancel,
      inv_mul_cancel, one_mul, mul_one] using
      join h6 h3 false (a⁻¹) true (c⁻¹ * c⁻¹)
        true (c⁻¹ * c⁻¹ * c⁻¹ * c⁻¹ * c⁻¹ * b⁻¹ * b⁻¹ * b⁻¹ * b⁻¹ * b⁻¹ * b⁻¹ * b⁻¹)
  have h8 : a⁻¹ * c⁻¹ * b⁻¹ * b⁻¹ * c⁻¹ * b * b * c * c * c = 1 := by
    simpa only [turn, Bool.false_eq_true, ite_false, ite_true, mul_inv_rev, inv_inv,
      inv_one, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, mul_inv_cancel,
      inv_mul_cancel, one_mul, mul_one] using
      join h4 h1 true (a⁻¹) false (a)
        false (a * b * b * c * a)
  have h9 : a⁻¹ * a⁻¹ * a⁻¹ * a⁻¹ * c⁻¹ * b⁻¹ * b⁻¹ * c⁻¹ * b⁻¹ * b⁻¹ = 1 := by
    simpa only [turn, Bool.false_eq_true, ite_false, ite_true, mul_inv_rev, inv_inv,
      inv_one, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, mul_inv_cancel,
      inv_mul_cancel, one_mul, mul_one] using
      join h8 h2 false (a⁻¹ * c⁻¹ * b⁻¹ * b⁻¹ * c⁻¹) false (a * a * a * b * b)
        false (b * b * c * c * c * a * a * a)
  have h10 : a⁻¹ * c * a⁻¹ * c * b⁻¹ * b⁻¹ * c⁻¹ * b = 1 := by
    simpa only [turn, Bool.false_eq_true, ite_false, ite_true, mul_inv_rev, inv_inv,
      inv_one, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, mul_inv_cancel,
      inv_mul_cancel, one_mul, mul_one] using
      join h7 h9 false (b * b) false (b * b)
        true (b⁻¹ * b⁻¹ * a⁻¹ * a⁻¹ * a⁻¹ * a⁻¹ * c⁻¹ * b⁻¹ * b⁻¹ * c⁻¹ * b)
  have h11 : a⁻¹ * a⁻¹ * c * b⁻¹ * b⁻¹ * a⁻¹ * c⁻¹ = 1 := by
    simpa only [turn, Bool.false_eq_true, ite_false, ite_true, mul_inv_rev, inv_inv,
      inv_one, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, mul_inv_cancel,
      inv_mul_cancel, one_mul, mul_one] using
      join h5 h1 true (c * a⁻¹) true (1)
        true (c⁻¹ * c⁻¹ * a * a)
  have h12 : a⁻¹ * a⁻¹ * c * b⁻¹ * b⁻¹ * c⁻¹ * b * b * c * c = 1 := by
    simpa only [turn, Bool.false_eq_true, ite_false, ite_true, mul_inv_rev, inv_inv,
      inv_one, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, mul_inv_cancel,
      inv_mul_cancel, one_mul, mul_one] using
      join h11 h4 false (c * a) false (1)
        false (a⁻¹ * c⁻¹)
  have h13 : a⁻¹ * c⁻¹ * a * b * c * c = 1 := by
    simpa only [turn, Bool.false_eq_true, ite_false, ite_true, mul_inv_rev, inv_inv,
      inv_one, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, mul_inv_cancel,
      inv_mul_cancel, one_mul, mul_one] using
      join h10 h12 true (b⁻¹ * c * b) true (a⁻¹ * a⁻¹ * c * b⁻¹)
        false (b * c⁻¹ * a * a)
  have h14 : a⁻¹ * c⁻¹ * a⁻¹ * c⁻¹ * b⁻¹ * c * c = 1 := by
    simpa only [turn, Bool.false_eq_true, ite_false, ite_true, mul_inv_rev, inv_inv,
      inv_one, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, mul_inv_cancel,
      inv_mul_cancel, one_mul, mul_one] using
      join h13 h1 false (a⁻¹ * c⁻¹ * a) false (a * a)
        false (b * c * c)
  have h15 : a⁻¹ * c⁻¹ * a⁻¹ * c⁻¹ * a * b⁻¹ * c = 1 := by
    simpa only [turn, Bool.false_eq_true, ite_false, ite_true, mul_inv_rev, inv_inv,
      inv_one, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, mul_inv_cancel,
      inv_mul_cancel, one_mul, mul_one] using
      join h10 h11 true (b⁻¹ * c * b) true (c * a * b)
        false (b * c⁻¹ * a * a * c * a)
  have h16 : a⁻¹ * b⁻¹ * c * b = 1 := by
    simpa only [turn, Bool.false_eq_true, ite_false, ite_true, mul_inv_rev, inv_inv,
      inv_one, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, mul_inv_cancel,
      inv_mul_cancel, one_mul, mul_one] using
      join h14 h15 false (a⁻¹) false (a⁻¹)
        false (c⁻¹ * a⁻¹ * c⁻¹ * a)
  have h17 : a⁻¹ * a⁻¹ * c * a⁻¹ * c * b⁻¹ = 1 := by
    simpa only [turn, Bool.false_eq_true, ite_false, ite_true, mul_inv_rev, inv_inv,
      inv_one, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, mul_inv_cancel,
      inv_mul_cancel, one_mul, mul_one] using
      join h16 h10 false (a⁻¹) true (1)
        false (b⁻¹ * c * b)
  have h18 : a⁻¹ * a⁻¹ * c * a⁻¹ * a⁻¹ * c * b⁻¹ * b⁻¹ * c⁻¹ = 1 := by
    simpa only [turn, Bool.false_eq_true, ite_false, ite_true, mul_inv_rev, inv_inv,
      inv_one, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, mul_inv_cancel,
      inv_mul_cancel, one_mul, mul_one] using
      join h11 h5 false (c * a) true (c)
        false (a⁻¹ * c⁻¹ * c⁻¹ * a * a)
  have h19 : a⁻¹ * a⁻¹ * c * a⁻¹ * c⁻¹ * a * b⁻¹ = 1 := by
    simpa only [turn, Bool.false_eq_true, ite_false, ite_true, mul_inv_rev, inv_inv,
      inv_one, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, mul_inv_cancel,
      inv_mul_cancel, one_mul, mul_one] using
      join h10 h18 true (b⁻¹ * c * b) true (c * b)
        false (b * c⁻¹ * a * c⁻¹ * a * b⁻¹)
  have h20 : a⁻¹ * c * c = 1 := by
    simpa only [turn, Bool.false_eq_true, ite_false, ite_true, mul_inv_rev, inv_inv,
      inv_one, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, mul_inv_cancel,
      inv_mul_cancel, one_mul, mul_one] using
      join h17 h19 false (a⁻¹) false (a⁻¹)
        false (a⁻¹ * c * a⁻¹ * c)
  have ha : a = c*c := by
    rw [mul_assoc, inv_mul_eq_one] at h20
    exact h20
  have hc : c = 1 := by
    have k := h5
    rw [ha] at k
    simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, one_mul,
      mul_one, inv_eq_one] at k
    exact k
  rw [hc, mul_one] at ha
  simp only [ha,hc,one_mul,mul_one] at h1 h3
  have hb : b = 1 := by
    rw [h1,one_mul,h1,one_mul,h1,one_mul] at h3
    exact h3
  exact ⟨ha,hb,hc⟩
#print axioms eliminate
end Burnside5.Burnside.Petresco
