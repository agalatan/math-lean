-- group-betti/GroupBetti/OrderRefined.lean
import GroupBetti.OrderReturn

/-! # The return-deletion criterion at the retained conjugation limsup -/
namespace GroupBetti.MW.Order
open Finset Real Overlap
open scoped Classical
noncomputable section

variable {G Ω Ξ : Type*} [Group G] [Fintype Ω] [Fintype Ξ]
    {μ : Law Ω} {ν : Law Ξ} {X : Ω → G} {Y : Ξ → G}
    {d : ℕ} {a r C v w : ℝ} {f : G → ℝ} {y : G}

theorem avg_signal (hh : ∀ z, Visible.expect μ (fun i => signal f (X i) z) = 0)
    (n : ℕ) (u z : G) :
    avg μ X n (fun x => signal f (u*x) z) = signal f u z := by
  induction n with
  | zero => simp [avg_zero]
  | succ n ih =>
    rw [avg_add μ X n 1]
    have h (x : G) : avg μ X 1 (fun t => signal f (u*(x*t)) z) = signal f (u*x) z := by
      have he (t : G) : signal f (u*(x*t)) z =
          signal f (u*x) z + signal f t ((u*x)⁻¹*z) := by
        simp [signal,mul_assoc]
      rw [avg_one]
      simp only [he,Visible.expect,mul_add,sum_add_distrib,←sum_mul,Law.total,one_mul]
      exact add_eq_left.mpr (hh _)
    simp_rw [h]
    exact ih

theorem Deleted.harmonic (hd : Deleted μ X ν Y d a) (ha : a < 1)
    (hh : ∀ z, Visible.expect μ (fun i => signal f (X i) z) = 0) (z : G) :
    Visible.expect ν (fun i => signal f (Y i) z) = 0 := by
  have he := hd (fun x => signal f x z)
  have hz : avg μ X d (fun x => signal f x z) = 0 := by
    simpa [signal] using avg_signal hh d 1 z
  rw [hz,avg_one,show signal f 1 z = 0 by simp [signal],mul_zero,zero_add] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (by linarith)

theorem Deleted.detect (hd : Deleted μ X ν Y d a) (hd' : 0 < d) (ha : a < 1)
    (hh : ∀ z, Visible.expect μ (fun i => signal f (X i) z) = 0)
    (hy : 0 < Visible.expect μ (fun i => |signal f (X i) y|)) :
    0 < Visible.expect ν (fun i => |signal f (Y i) y|) := by
  have h : 0 < avg μ X d (fun x => |signal f x y|) := by
    have hu := hy
    rw [←avg_one μ X (fun x => |signal f x y|)] at hu
    conv_rhs => rw [show d = 1 + (d-1) by omega,avg_add]
    apply lt_of_lt_of_le hu
    apply avg_mono
    intro x
    rw [←avg_signal hh (d-1) x y]
    unfold avg Visible.expect
    apply le_trans (abs_sum_le_sum_abs _ _)
    exact sum_le_sum (fun ω _ => by rw [abs_mul,abs_of_nonneg ((μ.iid _).pos ω)])
  rw [hd,avg_one,show signal f 1 y = 0 by simp [signal],abs_zero,mul_zero,zero_add] at h
  exact pos_of_mul_pos_right h (by linarith)

theorem Deleted.refined [Nontrivial G] (h : Deleted μ X ν Y d a) (hd : 0 < d)
    (ha : 0 ≤ a) (ha' : a < 1)
    (hr : 1 ≤ r) (hX : NormBound f r C X) (hY : NormBound f r C Y)
    (hh : ∀ z, Visible.expect μ (fun i => signal f (X i) z) = 0)
    (hy : 0 < Visible.expect μ (fun i => |signal f (X i) y|))
    (hv : 0 < v) (hw : 0 < w)
    (hgap : d*v < (1-a)*w) (hκ : 2*(r-1)*w < log (1/kappa ν Y)) :
    FastOrder μ X v := by
  have hC : 0 ≤ C := by
    have he : (univ : Finset Ω).Nonempty := by
      by_contra ht
      have hh := μ.total
      rw [not_nonempty_iff_eq_empty.mp ht,sum_empty] at hh
      exact zero_ne_one hh
    simpa using hX he.choose ∅
  have hY' : NormBound f r ((d:ℝ)^r*C) Y := fun x E => (hY x E).trans
    (le_mul_of_one_le_left hC (one_le_rpow (by exact_mod_cast hd) (by linarith)))
  have ht := sharp_tail hr hY' (h.harmonic ha' hh) (h.detect hd ha' hh hy) hw hκ
  apply h.transfer hd ha ha' hv hw hgap ht
  intro s hs ω E
  exact (hX.walk hr s ω E).trans (mul_le_mul_of_nonneg_right
    (rpow_le_rpow (by positivity) (Nat.cast_le.mpr hs.le) (by linarith)) hC)

/-- Every value in the strengthened open interval is obtained, with no
rationality restriction on the exponent of integrability. -/
theorem Deleted.gain (h : Deleted μ X ν Y d a) (hd : 0 < d)
    (ha : 0 ≤ a) (ha' : a < 1)
    (hr : 1 ≤ r) (hX : NormBound f r C X) (hY : NormBound f r C Y)
    (hh : ∀ z, Visible.expect μ (fun i => signal f (X i) z) = 0)
    (hy : 0 < Visible.expect μ (fun i => |signal f (X i) y|))
    (hv : 0 < v) (hκ : 2*(r-1)*v < (1-a)/d * log (1/kappa ν Y)) :
    FastOrder μ X v := by
  let T := log (1/kappa ν Y)
  let t := d*v/(1-a)
  have ht : 0 < t := by unfold t; positivity
  have hT : 2*(r-1)*t < T := by
    unfold t T
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)] at hκ
    linarith
  have : Nontrivial G := nontrivial_of_gap (lt_of_le_of_lt (by positivity) hT)
  have hW : ∃ w, t < w ∧ 2*(r-1)*w < T := by
    rcases hr.eq_or_lt with he | he
    · subst r
      exact ⟨t+1,by linarith,by linarith⟩
    have hp : 0 < 2*(r-1) := by positivity
    obtain ⟨w,hw,hw'⟩ := exists_between ((lt_div_iff₀' hp).mpr hT)
    exact ⟨w,hw,(lt_div_iff₀' hp).mp hw'⟩
  obtain ⟨w,hw,hw'⟩ := hW
  exact h.refined hd ha ha' hr hX hY hh hy hv (ht.trans hw)
    ((div_lt_iff₀' (by positivity : 0 < 1-a)).mp hw) hw'

end
end GroupBetti.MW.Order
