-- group-betti/GroupBetti/OrderIdentity.lean
import GroupBetti.OrderGreen

/-! # Exact formula for κ and strict comparison of the two order exponents -/
namespace GroupBetti.MW.Order
open Finset Real Overlap
open scoped Classical
noncomputable section

variable {G Ω Ξ : Type*} [Group G] [Fintype Ω] [Fintype Ξ]
    {μ : Law Ω} {ν : Law Ξ} {X : Ω → G} {Y : Ξ → G}
    {d : ℕ} {a r C : ℝ}

theorem Deleted.reverse_estimate (h : Deleted μ X ν Y d a) (ha : 0 ≤ a) (ha' : a < 1)
    (hY : Geometric ν Y C r) (s N : ℕ) :
    Atoms (μ.iid (Fin (d*N+s))) (endpt X (d*N+s)) (C * (a+(1-a)*r)^N) := by
  intro u z hu
  let F : G → ℝ := mark (fun x => x*u*x⁻¹ = z)
  have he (j : ℕ) : mixed μ X ν Y j s F ≤ C*r^j + 0*1^j := by
    rw [zero_mul,add_zero,mixed_comm,← avg_const μ X s (C*r^j)]
    apply avg_mono
    intro x
    have hn : x*u*x⁻¹ ≠ 1 := by
      intro hx
      exact hu (by simpa [mul_assoc] using congrArg (fun y => x⁻¹*y*x) hx)
    change avg ν Y j (mark (fun y => y*x*u*(y*x)⁻¹ = z)) ≤ C*r^j
    rw [avg_mark]
    apply le_trans ((ν.iid _).mono ?_) (hY j (x*u*x⁻¹) z hn)
    intro ω e
    simpa only [mul_assoc,mul_inv_rev] using e
  have hh := h.envelope ha ha'.le _ _ _ _ _ _ he N
  rw [zero_mul,add_zero,avg_mark] at hh
  exact hh

variable [Nontrivial G]

theorem Deleted.lower (h : Deleted μ X ν Y d a) (hd : 0 < d) (ha : 0 ≤ a) (ha' : a < 1) :
    a + (1-a)*kappa ν Y ≤ kappa μ X ^ d := by
  by_contra! hbad
  have hv : a < a + (1-a)*kappa ν Y := lt_add_of_pos_right _ (mul_pos (by linarith) (kappa_pos ν Y))
  obtain ⟨s,h₁,h₂⟩ := exists_between (max_lt hbad hv)
  have hs := (max_lt_iff.mp h₁).2
  have hs0 := ha.trans_lt hs
  have hsu : s < 1 := by nlinarith [kappa_unit ν Y]
  let t := s^(d:ℝ)⁻¹
  have ht : t^d = s := rpow_inv_natCast_pow hs0.le hd.ne'
  have ht0 : 0 < t := by unfold t; positivity
  have htu : t < 1 := by
    apply (pow_lt_pow_iff_left₀ ht0.le zero_le_one hd.ne').mp
    rwa [ht,one_pow]
  have hkt : kappa μ X < t := by
    apply (pow_lt_pow_iff_left₀ (kappa_pos μ X).le ht0.le hd.ne').mp
    rw [ht]
    exact (max_lt_iff.mp h₁).1
  obtain ⟨q,hq,hq'⟩ := exists_between hkt
  obtain ⟨B,hB,hX⟩ := geometric_of_kappa hq (hq'.trans htu)
  have hq0 := (kappa_pos μ X).trans hq
  have hq1 : q^d < s := (pow_lt_pow_left₀ hq' hq0.le hd.ne').trans_eq ht
  have hY := h.estimate ha ha' hq0 hX hs hq1
  have hB' : 0 < 1 - q^d/s := sub_pos.mpr ((div_lt_one hs0).mpr hq1)
  have hK := hY.le (by positivity) (by positivity)
  have hh := (le_div_iff₀' (by linarith : 0 < 1-a)).mp hK
  linarith

theorem Deleted.upper (h : Deleted μ X ν Y d a) (hd : 0 < d) (ha : 0 ≤ a) (ha' : a < 1) :
    kappa μ X ^ d ≤ a + (1-a)*kappa ν Y := by
  by_contra! hbad
  have hk : kappa μ X ^ d ≤ 1 := pow_le_one₀ (kappa_pos μ X).le (kappa_unit μ X)
  have hr : kappa ν Y < (kappa μ X ^ d - a)/(1-a) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  obtain ⟨r,h₁,h₂⟩ := exists_between hr
  have hu : r < 1 := by
    apply lt_of_lt_of_le h₂
    exact (div_le_one (by linarith)).mpr (by linarith)
  have h₃ : a+(1-a)*r < kappa μ X ^ d := by
    have hh := (lt_div_iff₀ (by linarith : 0 < 1-a)).mp h₂
    linarith
  obtain ⟨B,hB,hY⟩ := geometric_of_kappa h₁ hu
  let t := a+(1-a)*r
  have hr0 := (kappa_pos ν Y).trans h₁
  have ht0 : 0 < t := by unfold t; positivity
  have htu : t < 1 := h₃.trans_le hk
  let q := t^(d:ℝ)⁻¹
  have hq : q^d = t := rpow_inv_natCast_pow ht0.le hd.ne'
  have hq0 : 0 < q := by unfold q; positivity
  have hqu : q < 1 := by
    apply (pow_lt_pow_iff_left₀ hq0.le zero_le_one hd.ne').mp
    rwa [hq,one_pow]
  have hg : Geometric μ X (B/t) q := by
    intro n x z hx
    have hb := h.reverse_estimate ha ha' hY (n%d) (n/d)
    rw [Nat.div_add_mod] at hb
    apply (hb x z hx).trans
    change B * t^(n/d) ≤ B/t * q^n
    rw [div_mul_eq_mul_div, le_div_iff₀ ht0, mul_assoc, ←pow_succ,←hq, ←pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hqu.le
      (Nat.lt_mul_div_succ n hd).le) hB.le
  exact h₃.not_ge ((pow_le_pow_left₀ (kappa_pos μ X).le (hg.le (by positivity) hq0) d).trans_eq hq)

/-- The formula holds without irreducibility, generation or spectral assumptions. -/
theorem Deleted.identity (h : Deleted μ X ν Y d a) (hd : 0 < d)
    (ha : 0 ≤ a) (ha' : a < 1) :
    kappa μ X ^ d = a + (1-a)*kappa ν Y :=
  le_antisymm (h.upper hd ha ha') (h.lower hd ha ha')

theorem Deleted.strict (h : Deleted μ X ν Y d a) (hd : 0 < d) (ha : 0 < a) (ha' : a < 1)
    (hκ : kappa μ X < 1) :
    kappa ν Y < 1 ∧ log (1/kappa μ X) < (1-a)/d * log (1/kappa ν Y) := by
  have he := h.identity hd ha.le ha'
  have ht := pow_lt_pow_left₀ hκ (kappa_pos μ X).le hd.ne'
  rw [one_pow] at ht
  have hy : kappa ν Y < 1 := by nlinarith
  refine ⟨hy,?_⟩
  let t := kappa μ X ^ d
  have ht0 : 0 < t := pow_pos (kappa_pos μ X) d
  have hy0 := kappa_pos ν Y
  have h₁ := log_lt_sub_one_of_pos (inv_pos.mpr ht0)
    (inv_ne_one.mpr (ne_of_lt ht))
  have h₂ := log_le_sub_one_of_pos (div_pos hy0 ht0)
  rw [log_inv] at h₁
  rw [log_div hy0.ne' ht0.ne',div_eq_mul_inv] at h₂
  have h₃ := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₁ ha)
    (mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ 1-a))
  have h₄ : (a+(1-a)*kappa ν Y)*t⁻¹ = 1 := by rw [←he]; exact mul_inv_cancel₀ ht0.ne'
  have hh : (1-a)*log (kappa ν Y) < log t := by linarith
  unfold t at hh
  rw [log_pow] at hh
  rw [one_div,log_inv,one_div,log_inv,div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
  linarith

end
end GroupBetti.MW.Order
