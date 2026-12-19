-- burnside-5/Burnside5/Pentagon/TwistCycles.lean
import Burnside5.Pentagon.OrbitProduct
import Mathlib.Dynamics.PeriodicPts.Defs

namespace Burnside5

/-! Exact period of the twist from the exclusion of four-cycles. -/
namespace Pentagon.Period
open Realization Primitive Function
set_option maxHeartbeats 1500000
variable {G : Type*} [Group G]

theorem twist_snd_conj (p : G × G) (n : ℕ) :
    ∃ t : G, (twist^[n] p).2 = t⁻¹ * p.2 ^ (2^n : ℕ) * t := by
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t * (twist^[n] p).1, ?_⟩
    rw [iterate_succ_apply',twist,ht,pow_succ (2 : ℕ),pow_mul,pow_two,pow_two]
    group

private theorem eq_one_of_conj_inv (h : Five G) (t a : G)
    (e : t⁻¹ * a * t = a⁻¹) : a = 1 := by
  have E : (t^2)⁻¹ * a * t^2 = a := by
    calc
      _ = t⁻¹ * (t⁻¹ * a * t) * t := by simp only [pow_two,mul_inv_rev,mul_assoc]
      _ = t⁻¹ * a⁻¹ * t := by rw [e]
      _ = (t⁻¹ * a * t)⁻¹ := by group
      _ = a := by rw [e, inv_inv]
  have F : a = a⁻¹ := by
    calc
      _ = (t^5)⁻¹ * a * t^5 := by rw [h]; simp
      _ = t⁻¹ * ((t^2)⁻¹ * ((t^2)⁻¹ * a * t^2) * t^2) * t := by group
      _ = a⁻¹ := by rw [E,E,e]
  have H : a^2 = 1 := by rw [pow_two, ←eq_inv_iff_mul_eq_one]; exact F
  have u := fourth h a
  rw [H,one_pow] at u
  exact inv_eq_one.mp u.symm

theorem fixed_twist10 (h : Five G) (p : G × G) (e : twist^[10] p = p) :
    p.2 = 1 := by
  obtain ⟨t,ht⟩ := twist_snd_conj p 10
  rw [e,show (2 : ℕ)^10=5*204+2*2 by rfl,pow_add,pow_mul,h,one_pow,one_mul,
    pow_mul,fourth h] at ht
  apply eq_one_of_conj_inv h t
  calc
    _ = (t⁻¹ * p.2⁻¹ * t)⁻¹ := by group
    _ = _ := congrArg Inv.inv ht.symm

theorem twist_cycles (h : Five G) (p : G × G) (ne : p.2 ≠ 1)
    : minimalPeriod twist p = 20 := by
  have four := twist_four h p
  have H := (show IsPeriodicPt twist 20 p from twist20 h p).minimalPeriod_dvd
  have H4 : ¬ minimalPeriod twist p ∣ 4 :=
    fun d => ne (four (isPeriodicPt_iff_minimalPeriod_dvd.mpr d))
  have H10 : ¬ minimalPeriod twist p ∣ 10 :=
    fun d => ne (fixed_twist10 h p (isPeriodicPt_iff_minimalPeriod_dvd.mpr d))
  have small : ∀ i : Fin 21, i.val ∣ 20 → ¬ i.val ∣ 4 → ¬ i.val ∣ 10 →
      i.val = 20 := by decide
  exact small ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide : 0 < 20) H)⟩ H H4 H10

end Pentagon.Period

end Burnside5
