-- burnside-5/Burnside5/Pentagon/PowerTwists.lean
import Burnside5.Pentagon.SquareWalk

namespace Burnside5

/-! Equivariant conjugating factors and their effect on periods. -/
namespace Pentagon.Period
open Realization Primitive Commuting Function
set_option maxHeartbeats 1500000
variable {G : Type*} [Group G]

def EquivariantFactor (f : G × G → G) : Prop :=
  ∀ (u : G) (p : G × G), f (byConj u p) = u * f p * u⁻¹

def vary (f : G × G → G) (p : G × G) := byConj (f p) (T p)

def ordered (f : G × G → G) (p : G × G) : ℕ → G
  | 0 => 1
  | i + 1 => ordered f p i * f (T^[i] p)

theorem vary_conj {f : G × G → G} (hf : EquivariantFactor f) (u : G) :
    Function.Commute (vary f) (byConj u) := by
  intro p
  rw [vary, hf, T_conj u p, vary,byConj_mul,byConj_mul]
  simp [mul_assoc]

theorem vary_iter {f : G × G → G} (hf : EquivariantFactor f) (p : G × G) (n : ℕ) :
    (vary f)^[n] p = byConj (ordered f p n) (T^[n] p) := by
  induction n with
  | zero => rw [ordered,byConj_one]; rfl
  | succ n ih =>
    rw [iterate_succ_apply', ih, vary_conj hf _ _, vary, byConj_mul, ordered,
      iterate_succ_apply']

theorem vary20 (h : Five G) {f : G × G → G} (hf : EquivariantFactor f) (p : G × G) :
    (vary f)^[20] p = byConj (ordered f p 20 * (ev h (rev p) z)^2) p := by
  rw [vary_iter hf, twentieth h, byConj_mul]

theorem vary100 (h : Five G) {f : G × G → G} (hf : EquivariantFactor f) (p : G × G) :
    (vary f)^[100] p = p := by
  let d := ordered f p 20 * (ev h (rev p) z)^2
  have P (n : ℕ) : (vary f)^[20*n] p = byConj (d^n) p := by
    induction n with
    | zero => simp [byConj_one]
    | succ n ih =>
      rw [Nat.mul_succ, Nat.add_comm, iterate_add_apply, ih,
        (vary_conj hf _).iterate_left 20 p, vary20 h hf, byConj_mul, pow_succ d]
  exact (P 5).trans (by rw [h,byConj_one])

private def gauge (v : G × G → G) (p : G × G) := byConj (v p) p

private theorem gauge_conj {v : G × G → G} (hv : EquivariantFactor v) (u : G) :
    Function.Commute (gauge v) (byConj u) := by
  intro p
  rw [gauge,hv,byConj_mul,gauge,byConj_mul]
  simp [mul_assoc]

private theorem gauge_inj {v : G × G → G} (hv : EquivariantFactor v) :
    Injective (gauge v) := by
  have E : LeftInverse (gauge (fun p => (v p)⁻¹)) (gauge v) := by
    intro p
    simp only [gauge,byConj_mul]
    rw [hv]
    rw [show (v p * v p * (v p)⁻¹)⁻¹ * v p = 1 by group,byConj_one]
  exact E.injective

theorem coboundary_return {v f : G × G → G} (hv : EquivariantFactor v)
    (e : ∀ p, f p * v (T p) = v p) (p : G × G) (n : ℕ) :
    (vary f)^[n] p = p ↔ T^[n] p = p := by
  have H : Semiconj (gauge v) (vary f) T := by
    intro q
    rw [vary, gauge_conj hv _ _, gauge, byConj_mul, e, gauge, T_conj _ _]
  have E := H.iterate_right n p
  rw [← (gauge_inj hv).eq_iff,E,gauge,(T_conj _).iterate_left n p]
  exact (show Injective (byConj (v p)) from
    (show LeftInverse (byConj (v p)⁻¹) (byConj (v p)) from
      fun t => by rw [byConj_mul,inv_mul_cancel,byConj_one]).injective).eq_iff

private def shiftFactor (p : G × G) := (p.1^2)⁻¹ * p.2⁻¹

private theorem shift_equiv : EquivariantFactor (shiftFactor (G:=G)) := by
  intro u p
  simp only [shiftFactor,byConj,pow_two]
  group

private theorem shift_T (h : Five G) (p : G × G) :
    shiftFactor (T p) = p.1 * p.2⁻¹ := by
  simp only [shiftFactor,T,fourth h,inv_inv]
  group

theorem square_return (h : Five G) (p : G × G) (n : ℕ) :
    (vary (fun q => q.1^2))^[n] p = p ↔ T^[n] p = p := by
  apply coboundary_return shift_equiv
  intro q
  rw [shift_T h,← mul_assoc, ← pow_succ]
  have e : q.1^3 = (q.1^2)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one,← pow_add]; exact h _
  rw [e]; rfl

private def reflected (p : G × G) : G × G := byConj (shiftFactor p) (altPair p)

private theorem reflected_involution : Involutive (reflected (G:=G)) := by
  intro p
  apply Prod.ext <;> simp only [reflected,shiftFactor,altPair,byConj,pow_two] <;> group

private theorem reflected_conj (u : G) :
    Function.Commute (reflected (G:=G)) (byConj u) := by
  intro p
  apply Prod.ext <;> simp only [reflected,shiftFactor,altPair,byConj,pow_two] <;> group

private theorem twist_eq (p : G × G) : twist p = byConj p.1⁻¹ (T p) := by
  apply Prod.ext <;> simp only [twist,byConj,T,pow_two] <;> group

private theorem reflected_step (h : Five G) :
    Semiconj (reflected (G:=G)) (vary (fun q => (q.1^2)⁻¹)) twist := by
  intro p
  rw [vary,reflected_conj _ _,reflected,shift_T h,alt_T,byConj_mul,
    reflected,twist_eq,T_conj _ _,byConj_mul]
  congr 1
  simp only [shiftFactor,byConj,altPair,pow_two]
  group

theorem inv_square_cycles (h : Five G) (p : G × G) (ne : p.2 ≠ 1) :
    minimalPeriod (vary (fun q => (q.1^2)⁻¹)) p = 20 := by
  have H (n : ℕ) :
      minimalPeriod (vary (fun q => (q.1^2)⁻¹)) p ∣ n ↔
        minimalPeriod twist (reflected p) ∣ n := by
    rw [← isPeriodicPt_iff_minimalPeriod_dvd, ← isPeriodicPt_iff_minimalPeriod_dvd]
    unfold IsPeriodicPt Function.IsFixedPt
    rw [← reflected_involution.injective.eq_iff,(reflected_step h).iterate_right n p]
  have E : (reflected p).2 ≠ 1 := by
    intro e
    simp [reflected,byConj,altPair,mul_inv_eq_one] at e
    exact ne e
  rw [← twist_cycles h (reflected p) E]
  exact Nat.dvd_antisymm ((H _).mpr dvd_rfl) ((H _).mp dvd_rfl)

end Pentagon.Period

end Burnside5
