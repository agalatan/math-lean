-- group-betti/GroupBetti/OrderReturn.lean
import GroupBetti.OrderSuffix

/-! # The improved exponent after deleting returns
We use a two-term exponential majorant and the exact binary recursion.
This handles both atypically few retained blocks and the residual steps. -/
namespace GroupBetti.MW.Order
open Finset Real Overlap
open scoped Classical
noncomputable section

variable {G Ω Ξ : Type*} [Group G] [Fintype Ω] [Fintype Ξ]
    {μ : Law Ω} {ν : Law Ξ} {X : Ω → G} {Y : Ξ → G}
    {d : ℕ} {a r C v w : ℝ} {f : G → ℝ}

private theorem mix_bound {t s : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (ht : 0 < t) (hs : s*(1+t) ≤ 1-a) (n : ℕ) :
    (a+(1-a)*exp (-t))^n ≤ exp (-(s*t)*n) := by
  have hh : exp (-t) ≤ (1+t)⁻¹ := by
    rw [exp_neg]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [add_one_le_exp t])
      |>.trans_eq (one_div _)
      |>.trans' (one_div _).symm.le
  have h : a + (1-a)*(1+t)⁻¹ ≤ 1 - s*t := by
    have h' := mul_le_mul_of_nonneg_right hs ht.le
    rw [←div_eq_mul_inv,←le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    linarith
  rw [mul_comm _ (n:ℝ),exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity)
  exact (add_le_add (le_refl a) (mul_le_mul_of_nonneg_left hh (by linarith))).trans
    (h.trans (by linarith [add_one_le_exp (-(s*t))]))

private theorem scalar {D η : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (ha' : a < 1)
    (hD : 0 < D) (hη : 0 < η) (hv : 0 < v) (hw : 0 < w)
    (hgap : d*v < (1-a)*w) :
    ∃ (t L b : ℝ), 0 < t ∧ 0 < L ∧ 0 < b ∧ ∀ n : ℕ,
      D * (a+(1-a)*exp (-η))^(n/d) +
      exp (t*(v*n/w)) * (a+(1-a)*exp (-t))^(n/d) ≤ L*exp (-b*n) := by
  obtain ⟨s,hs,hs'⟩ := exists_between ((div_lt_iff₀ hw).mpr hgap)
  have hs0 : 0 < s := lt_trans (by positivity) hs
  let t := (1-a)/s - 1
  have ht : 0 < t := sub_pos.mpr ((one_lt_div hs0).mpr hs')
  let u := (1-a)/(1+η)
  have hu : 0 < u := by unfold u; positivity
  have he : 0 < s*t/d - t*v/w := by
    rw [sub_pos,div_lt_div_iff₀ hw (by positivity)]
    have hh := mul_lt_mul_of_pos_left ((div_lt_iff₀ hw).mp hs) ht
    linarith
  let b := min (u*η/d) (s*t/d-t*v/w)
  have hb : 0 < b := lt_min (by positivity) he
  refine ⟨t,D * exp (u*η) + exp (s*t),b,ht,by positivity,hb,?_⟩
  intro n
  let j := n / d
  have hnj : (n:ℝ) ≤ d*((j:ℝ)+1) := by exact_mod_cast (Nat.lt_mul_div_succ n hd).le
  have hn : (n:ℝ)/d ≤ (j:ℝ)+1 := (div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  rw [add_mul,mul_assoc]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hD.le
    apply le_trans (mix_bound ha ha' hη (s:=u) (by unfold u; rw [div_mul_cancel₀ _ (by positivity)]) j)
    rw [←exp_add]
    apply exp_monotone
    have h₁ := mul_le_mul_of_nonneg_right (show b ≤ u*η/d from min_le_left _ _)
      (Nat.cast_nonneg (α:=ℝ) n)
    have h₂ := mul_le_mul_of_nonneg_left hn (show 0 ≤ u*η by positivity)
    simp only [div_eq_mul_inv] at h₁ h₂ ⊢
    linarith
  · have hh : s*(1+t) ≤ 1-a := by
      unfold t
      rw [add_sub_cancel, mul_div_cancel₀ _ hs0.ne']
    apply le_trans (mul_le_mul_of_nonneg_left (mix_bound ha ha' ht hh j) (exp_pos _).le)
    rw [←exp_add,←exp_add]
    apply exp_monotone
    have h₁ := mul_le_mul_of_nonneg_right (show b ≤ s*t/d-t*v/w from min_le_right _ _)
      (Nat.cast_nonneg (α:=ℝ) n)
    have h₂ := mul_le_mul_of_nonneg_left hn (show 0 ≤ s*t by positivity)
    simp only [div_eq_mul_inv] at h₁ h₂ ⊢
    linarith

theorem Deleted.transfer (h : Deleted μ X ν Y d a) (hd : 0 < d)
    (ha : 0 ≤ a) (ha' : a < 1) (hv : 0 < v) (hw : 0 < w)
    (hgap : d*v < (1-a)*w)
    (htail : FastTail ν Y f r C w)
    (hlast : ∀ s : ℕ, s < d → ∀ ω : Fin s → Ω, GoodLast f r C (endpt X s ω)) :
    FastOrder μ X v := by
  obtain ⟨D,η,hD,hη,hY⟩ := htail
  obtain ⟨t,L,b,ht,hL,hb,hbnd⟩ := scalar hd ha ha' hD hη hv hw hgap
  refine ⟨L,b,hL,hb,fun n => ?_⟩
  let F := mark (Short (exp (v*n)) : G → Prop)
  have hh (j : ℕ) : mixed μ X ν Y j (n%d) F ≤
      D * exp (-η)^j + exp (t*(v*n/w)) * exp (-t)^j := by
    by_cases hj : v*n ≤ w*j
    · rw [mixed_comm, ←exp_nat_mul,mul_comm (j:ℝ)]
      apply le_trans _ (le_add_of_nonneg_right (by positivity))
      rw [← avg_const μ X (n%d) (D * exp (-η*j))]
      apply sum_le_sum
      intro ω _
      apply mul_le_mul_of_nonneg_left _ ((μ.iid _).pos ω)
      let z := endpt X (n%d) ω
      change avg ν Y j (mark (fun y => Short (exp (v*n)) (y*z))) ≤ _
      rw [avg_mark]
      apply le_trans ((ν.iid _).mono ?_) (hY j z (hlast _ (Nat.mod_lt n hd) ω))
      exact fun _ h => ⟨h.1,h.2.trans (exp_monotone hj)⟩
    · have h1 : mixed μ X ν Y j (n%d) F ≤ 1 := by
        rw [←avg_const ν Y j 1]
        apply avg_mono
        intro y
        rw [←avg_const μ X (n%d) 1]
        apply avg_mono
        intro x
        unfold F mark
        split <;> norm_num
      apply h1.trans
      apply le_add_of_nonneg_of_le (by positivity)
      rw [←exp_nat_mul,←exp_add]
      apply one_le_exp
      have hh := mul_le_mul_of_nonneg_left ((lt_div_iff₀ hw).mpr
        (show (j:ℝ)*w < v*n by linarith)).le ht.le
      linarith
  have he := h.envelope ha ha'.le _ _ _ _ _ _ hh (n/d)
  rw [Nat.div_add_mod] at he
  exact (avg_mark μ X n (Short (exp (v*n)))).symm.le.trans (he.trans (hbnd n))

end
end GroupBetti.MW.Order
