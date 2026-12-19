-- group-betti/GroupBetti/GrowthTilt.lean
import GroupBetti.HeatTransferExponential

/-! # The elementary entropy comparison with a bounded perturbation -/
noncomputable section
namespace GroupBetti.MW.HeatTransfer
open Real

def tilt (L δ a z : ℝ) := δ*a*z / (1 + 2*L*δ*|z|)
def ent (x : ℝ) := -(x * Real.log x)

private theorem compare_ent {x u : ℝ} (hx : 0 < x) (hu : 0 < u) :
    ent x ≤ -(x * log u) + u - x := by
  have h := log_le_sub_one_of_pos (div_pos hu hx)
  rw [log_div hu.ne' hx.ne'] at h
  have h' := mul_le_mul_of_nonneg_right h hx.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hx.ne'] at h'
  unfold ent
  linarith

theorem ent_bound {x V : ℝ} (hx : 0 ≤ x) (hV : 0 < V) :
    ent x ≤ x * Real.log V + V⁻¹ - x := by
  rcases hx.eq_or_lt with rfl|hx
  · simp [ent,hV.le]
  · simpa only [Real.log_inv,mul_neg,neg_neg] using compare_ent hx (inv_pos.mpr hV)

private theorem log_lower {t : ℝ} (h : -(1/2) ≤ t) : t-2*t^2 ≤ log (1+t) := by
  have hp : 0 < 1+t := by linarith
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hl
  have hm := mul_le_mul_of_nonneg_right hl hp.le
  rw [sub_mul,inv_mul_cancel₀ hp.ne'] at hm
  apply le_of_mul_le_mul_right _ hp
  nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1+2*t by linarith)]

private theorem tilt_aux {L δ a z : ℝ} (hL : 0 < L) (hd : 0 < δ) (ha : |a| ≤ L) :
    0 < 1 + tilt L δ a z ∧ δ*a*z - 4*L^2*δ^2*z^2 ≤ log (1 + tilt L δ a z) := by
  let t := tilt L δ a z
  let u := L*δ*|z|
  have hu : 0 ≤ u := by unfold u; positivity
  have he : t*(1+2*u) = δ*a*z := by
    unfold t tilt u
    rw [show 1+2*(L*δ*|z|) = 1+2*L*δ*|z| by ring]
    exact div_mul_cancel₀ _ (by positivity)
  have he' : |t| *(1+2*u) ≤ u := by
    rw [← abs_of_nonneg (show 0 ≤ 1+2*u by positivity),← abs_mul,he,abs_mul,abs_mul,
      abs_of_pos hd]
    unfold u
    rw [mul_comm L]
    gcongr
  have ht : |t| ≤ u := le_trans (le_mul_of_one_le_right (abs_nonneg _)
      (by linarith : 1 ≤ 1+2*u)) he'
  have ht' : |t| ≤ 1/2 := by
    by_contra! h
    nlinarith
  have hlo : -(1/2) ≤ t := (abs_le.mp ht').1
  have hsq : t^2 ≤ u^2 := by
    rw [← sq_abs t]
    gcongr
  have hu' : u^2 = L^2*δ^2*z^2 := by unfold u; rw [mul_pow,mul_pow,sq_abs]
  refine ⟨show 0 < 1+t by linarith,le_trans ?_ (log_lower hlo)⟩
  nlinarith [mul_le_mul_of_nonneg_right (abs_le.mp ht).2 hu]

theorem tilt_bound {L δ a z x y : ℝ} (hL : 0 < L) (hd : 0 < δ) (ha : |a| ≤ L)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : y = 0 → x = 0) :
    ent x + x * (δ*a*z - 4*L^2*δ^2*z^2) ≤ -(x * Real.log y) + y * (1 + tilt L δ a z) - x := by
  obtain ⟨ht,hl⟩ := tilt_aux (z:=z) hL hd ha
  rcases hx.eq_or_lt with rfl|hx
  · simpa [ent] using mul_nonneg hy ht.le
  · have hy' := lt_of_le_of_ne hy (Ne.symm (mt hxy hx.ne'))
    have hc := compare_ent hx (mul_pos hy' ht)
    rw [log_mul hy'.ne' ht.ne'] at hc
    linarith [mul_le_mul_of_nonneg_left hl hx.le]

end GroupBetti.MW.HeatTransfer
