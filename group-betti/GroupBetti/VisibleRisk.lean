-- group-betti/GroupBetti/VisibleRisk.lean
import GroupBetti.VisibleShiftProof
import GroupBetti.ShiftCorollary
import GroupBetti.Rates

/-! # The polynomial risk theorem from ordinary heat alone -/
namespace GroupBetti.MW
open Finset Filter Real Overlap
open scoped ENNReal Classical
noncomputable section

variable {G Ω : Type*} [Group G] [Fintype Ω] {μ : Law Ω}
    {step : Ω → G} {len : G → ℕ} {q : ℕ} {L K c θ : ℝ} {B : G → G → ℝ}

private theorem side_length {n M T x : ℕ} (hx : x ≤ radius n M T + 2*n)
    {Z : ℝ} (hZ : 2 + (n:ℝ) + M + T ≤ Z) :
    (1+(x:ℝ))^q ≤ 8^q * Z^(2*q) := by
  have hn : (0:ℝ) ≤ n := by positivity
  have ht : (0:ℝ) ≤ T := by positivity
  have hm : (0:ℝ) ≤ M := by positivity
  have hZ' : 1 ≤ Z := by linarith
  have hx' : (x:ℝ) ≤ ((radius n M T + 2*n : ℕ):ℝ) := Nat.cast_le.mpr hx
  unfold radius at hx'
  push_cast at hx'
  rw [pow_mul,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ 1 + (2*(Z*(2*Z)) + 2*Z) := by
      exact add_le_add le_rfl (hx'.trans (by gcongr <;> linarith))
    _ ≤ _ := by nlinarith

private theorem scale_block {n m : ℕ} {u R a : ℝ}
    (hu : 0 < u) (ha : 0 < a) (hθ : 0 < θ) (hm : a*n ≤ m)
    (hR : R ≤ u * a^θ) :
    exp (-u * (m:ℝ)^θ) ≤ exp (-(R * (n:ℝ)^θ)) := by
  rw [exp_le_exp,neg_mul,neg_le_neg_iff]
  calc
    _ ≤ u * a^θ * (n:ℝ)^θ := mul_le_mul_of_nonneg_right hR (by positivity)
    _ = u * (a*n)^θ := by rw [Real.mul_rpow ha.le (by positivity), mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hm hθ.le) hu.le

private theorem truncate_count {n t : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (h : ((2 * (2 * (4 * t + 1)) : ℕ) : ℝ) < 8 * ρ * (n/(2*1) : ℕ) / 8) :
    ((2 * (2 * (4 * t + 1)) : ℕ) : ℝ) < ρ * n := by
  have h' := mul_le_mul_of_nonneg_left
    (Nat.cast_le (α := ℝ) |>.mpr (Nat.div_le_self n (2*1))) hρ.le
  exact h.trans_le (by linarith)

/-- Finite-horizon risk after separation of lengths in both heat estimates.
Both the atom and visibility errors use the same majorant. -/
private theorem polynomial_at {n t k M T : ℕ} {δ v : ℝ} {S A : Finset G} {y : G} {f : G → ℝ}
    (h : Control f len q L) (hl : Length len) (ha : ∀ a ∈ A, len a ≤ T)
    (hs : ∀ x ∈ S, len x ≤ 1) (hs' : ∀ x, step x ∈ S)
    (ht : 1 ≤ t) (htn : t ≤ n) (hd : 0 < δ)
    (hAt : AtomBounds (μ.iid (Fin n)) (walk step) len n t (radius n M T) v)
    (hVis : (μ.iid (Fin n)).pr (fun ω => ¬ 2 * (2 * (4 * t + 1)) <
        (level f (walk step) y n δ ω).card) ≤ v) :
    walkRisk μ step n (Fin k) A M ≤
      budgetConstant S.card q L δ * ((2:ℝ)+n+k+M+A.card+T)^budgetDegree q * v := by
  have hv := hAt.nonneg
  have hh := risk_bound (v := v) (y := y) h (show 0 < tolerance n M δ by unfold tolerance; positivity)
    hl ha hs ht htn (fun _ => rfl) (by intro ω j hj; simpa [walk,hj] using hs' (ω ⟨j,hj⟩))
    hAt (by rwa [threshold_tol]) (Fin k)
  rw [Fintype.card_fin] at hh
  refine hh.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (cost_bound S.card A.card n k M T q h.nonneg hd) hv))
  unfold tolerance
  rw [add_mul _ _ v]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ 2*k by linarith) hv)

/-- A stretched exponential ordinary endpoint estimate and a nonzero
harmonic regular cocycle suffice. The conjugation estimate is derived.
The extra polynomial loss over a uniform two-kernel bound is 2*q. -/
theorem polynomial_lp (hB : HeatTransfer.RegularCocycle B)
    (hgen : Visible.PositiveStepsGenerate μ step)
    (hicc : ∀ h : G, h ≠ 1 → (Set.range fun g => g*h*g⁻¹).Infinite)
    (hq : 1 ≤ q) (hmem : ∀ x, Memℓp (B (step x)) (q : ℝ≥0∞))
    (hmean : ∀ z, ∑ x, μ.w x * B (step x) z = 0)
    (hne : ∃ x y, 0 < μ.w x ∧ B (step x) y ≠ 0)
    (hK : 0 ≤ K) (hc : 0 < c) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hatom : ∀ i z, (μ.iid (Fin i)).pr (fun ω => walk step ω i = z) ≤
      K * exp (-c * (i:ℝ)^θ))
    (hL : 0 ≤ L)
    (hcontrol : ∀ h (F : Finset G), (∑ x ∈ F, |B h x| ^ q) ≤ (L * len h)^q)
    (hl : Length len) (hs : ∀ x, len (step x) ≤ 1) :
    PolynomialRisk μ step len θ := by
  have hr : (q : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top q
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have hshift := Visible.visibility_shifted μ step B hB hgen hicc hr hmem hmean hne
    hK hc hθ hθ1 hatom
  obtain ⟨J,d,hJ,hd,hconj⟩ := Visible.conjugation_atoms μ step B hB hshift hθ hK hc
    hatom len hp hL (by simpa only [Real.rpow_natCast] using hcontrol)
  simp only [Real.rpow_natCast] at hconj
  obtain ⟨y,δ,ρ,b,U,hδ,hρ,hb,hU,hvis⟩ :=
    Visible.visibility_cocycle μ step B hB hr hmem hmean hne hK hc hθ hθ1 hatom
  obtain ⟨f,rfl⟩ := potential hB
  have H : Control f len q L := ⟨hL,hcontrol⟩
  let S := univ.image step
  have hs' (x : Ω) : step x ∈ S := mem_image_of_mem _ (mem_univ _)
  have hS (x : G) (hx : x ∈ S) : len x ≤ 1 := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact hs a
  obtain ⟨a,ha,hcut⟩ := cutoff (k := 1) zero_lt_one (show 0 < 8 * ρ by positivity)
  let R := min b (min (c * a^θ) (d * a^θ))
  have hR : 0 < R := by unfold R; positivity
  let W := K + U + J*8^q
  have hW : 0 < W := by unfold W; positivity
  have hbudget := budgetConstant_pos S.card q hL hδ
  refine ⟨budgetConstant S.card q L δ * W,R,budgetDegree q + 2*q,by positivity,hR,?_⟩
  filter_upwards [hcut] with n hn
  obtain ⟨t,ht,htn,hat,_,hfrac⟩ := hn
  let E := exp (-(R * (n:ℝ)^θ))
  have he : 0 < E := exp_pos _
  intro k M T A hA
  let Z := (2:ℝ)+n+k+M+A.card+T
  have hZ : 2 + (n:ℝ) + M + T ≤ Z := by unfold Z; linarith
  have hZ' : 1 ≤ Z := by unfold Z; linarith
  let V := W * Z^(2*q) * E
  have hw : W ≤ W * Z^(2*q) := le_mul_of_one_le_right hW.le (one_le_pow₀ hZ')
  have hv : 0 ≤ V := mul_nonneg (hW.le.trans hw) he.le
  have hJw : J*8^q ≤ W := by unfold W; exact le_add_of_nonneg_left (by positivity)
  have hat' := atoms_of_endpoints μ step len n t (radius n M T) hv
    hl.one hl.mul hl.inv hs
    (fun m hm _ z => (hatom m z).trans (mul_le_mul
      (le_trans (show K ≤ W by unfold W; exact
        (le_add_of_nonneg_right hU.le).trans (le_add_of_nonneg_right (by positivity))) hw)
      (scale_block hc ha hθ (hat.trans (Nat.cast_le.mpr hm)) ((min_le_right _ _).trans
        (min_le_left _ _))) (exp_pos _).le (hW.le.trans hw)))
    (fun m hm _ x z hx hlen => (hconj m x z hx).trans (mul_le_mul
      (le_trans (mul_le_mul_of_nonneg_left (side_length (q := q) hlen hZ) hJ.le)
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hJw (by positivity)))
      (scale_block hd ha hθ (hat.trans (Nat.cast_le.mpr hm)) ((min_le_right _ _).trans
        (min_le_right _ _))) (exp_pos _).le (hW.le.trans hw)))
  have ht' := truncate_count hρ hfrac
  have hv' : (μ.iid (Fin n)).pr (fun ω => ¬ 2 * (2 * (4 * t + 1)) <
        (level f (walk step) y n δ ω).card) ≤ V := by
    refine le_trans ((μ.iid (Fin n)).mono ?_) ((hvis n (fun _ => 0)).trans ?_)
    · intro ω hw'
      simp only [sub_zero]
      refine lt_of_le_of_lt (Nat.cast_le.mpr (le_trans (card_le_card ?_) (le_of_not_gt hw'))) ht'
      intro i hi
      obtain ⟨hi,hv⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (by have := (mem_Icc.mp hi).2; omega),hv⟩
    · have hU' : U ≤ W := by
        unfold W
        exact (le_add_of_nonneg_left hK).trans (le_add_of_nonneg_right (by positivity))
      exact mul_le_mul (hU'.trans hw) (exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))))
        (exp_pos _).le (hW.le.trans hw)
  refine (polynomial_at H hl hA hS hs' ht htn hδ hat' hv').trans ?_
  push_cast
  unfold V E Z
  rw [pow_add]
  exact le_of_eq (by ring)
end
end GroupBetti.MW
