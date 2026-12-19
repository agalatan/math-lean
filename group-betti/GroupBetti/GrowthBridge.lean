-- group-betti/GroupBetti/GrowthBridge.lean
import GroupBetti.GrowthLaw
import GroupBetti.GrowthTilt
import GroupBetti.GrowthMoment
import GroupBetti.BoundedExponent

/-! # Positive entropy rate from a harmonic coordinate

A bounded tilt of the first-step probabilities tests the entropy gain
directly. The penalty uses only a second moment, without a separate
total-variation or Pinsker inequality.
-/
noncomputable section
namespace GroupBetti.MW.HeatTransfer
open Finset Real
open scoped Pointwise

variable {G : Type*} [Group G] (μ : StepMeasure G) [DecidableEq G]

def entropy (n : ℕ) := ∑ g ∈ μ.S^n, ent (W μ n g)

theorem entropy_upper (n : ℕ) : entropy μ n ≤ log ((μ.S^n).card:ℝ) := by
  have hs : μ.S.Nonempty := by
    by_contra hn
    have := μ.mass
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at this
    norm_num at this
  have hv : (0:ℝ) < (μ.S^n).card := Nat.cast_pos.mpr (card_pos.mpr hs.pow)
  unfold entropy
  refine (sum_le_sum (s:=μ.S^n) fun g _ => ent_bound (W_nonneg μ n g) hv).trans ?_
  rw [sum_sub_distrib,sum_add_distrib,← sum_mul,W_mass,sum_const,nsmul_eq_mul,
    mul_inv_cancel₀ hv.ne',one_mul,add_sub_cancel_right]

private theorem ent_shift (n : ℕ) {s : G} (hs : s ∈ μ.S) :
    ∑ g ∈ μ.S^(n+1), ent (W μ n (s⁻¹*g)) = entropy μ n := by
  let A := (μ.S^n).image (fun x => s*x)
  have ht : A ⊆ μ.S^(n+1) := by
    intro g hg
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
    rw [pow_succ']
    exact Finset.mem_mul.mpr ⟨s,hs,x,hx,rfl⟩
  have hi : Function.Injective (fun x : G => s*x) := fun _ _ he => mul_left_cancel he
  rw [← sum_subset ht, sum_image hi.injOn]
  · simp [entropy]
  · intro g _ hg
    rw [W_off μ n _ (fun hx => hg <| mem_image.mpr ⟨s⁻¹*g,hx,by simp⟩)]
    simp [ent]

omit [DecidableEq G] [Group G] in
private theorem ent_step (hw : ∀ s ∈ μ.S, 0 < μ.w s) {L δ : ℝ} (hL : 0 < L)
    (hd : 0 < δ) (a : G → ℝ) (ha : ∀ s ∈ μ.S, |a s| ≤ L)
    (hz : ∑ s ∈ μ.S, μ.w s * a s = 0)
    (x : G → ℝ) (hx : ∀ s, 0 ≤ x s) (z : ℝ) :
    ∑ s ∈ μ.S, μ.w s * (ent (x s) + x s * (δ*a s*z - 4*L^2*δ^2*z^2)) ≤
      ent (∑ s ∈ μ.S, μ.w s * x s) := by
  let y := ∑ s ∈ μ.S, μ.w s * x s
  have hy : 0 ≤ y := sum_nonneg (fun s hs => mul_nonneg (μ.pos s hs) (hx s))
  have hxy (s : G) (hs : s ∈ μ.S) (h : y = 0) : x s = 0 := by
    have h' : μ.w s * x s ≤ y := single_le_sum
      (f:=fun t => μ.w t * x t) (fun t ht => mul_nonneg (μ.pos t ht) (hx t)) hs
    exact le_antisymm (nonpos_of_mul_nonpos_right (h'.trans h.le) (hw s hs)) (hx s)
  have htilt : ∑ s ∈ μ.S, μ.w s * tilt L δ (a s) z = 0 := by
    have he (s : G) : μ.w s * tilt L δ (a s) z =
        μ.w s * a s * (δ*z / (1 + 2*L*δ*|z|)) := by unfold tilt; ring
    simp_rw [he, ← sum_mul,hz,zero_mul]
  refine (sum_le_sum (s:=μ.S) (fun s hs => mul_le_mul_of_nonneg_left
    (tilt_bound (z:=z) hL hd (ha s hs) (hx s) hy (hxy s hs)) (μ.pos s hs))).trans ?_
  have hform (s : G) : μ.w s * (-(x s*log y) + y*(1+tilt L δ (a s) z) - x s) =
      -(μ.w s*x s*log y) + y * (μ.w s + μ.w s * tilt L δ (a s) z) - μ.w s*x s := by ring
  simp_rw [hform,sum_sub_distrib,sum_add_distrib,sum_neg_distrib,← sum_mul,← mul_sum,
    sum_add_distrib,μ.mass,htilt]
  change -(y * log y) + y * (1+0) - y ≤ ent y
  simp [ent]

theorem entropy_gain (hw : ∀ s ∈ μ.S, 0 < μ.w s) {L δ : ℝ} (hL : 0 < L)
    (hd : 0 < δ) {b : G → G → ℝ} (hb : RegularCocycle b) (hh : Harmonic μ b)
    (y : G) (ha : ∀ s ∈ μ.S, |b s y| ≤ L)
    (n : ℕ) (hz : ∀ x, (∑ g ∈ μ.S^n, W μ n g * b g x) = 0) :
    entropy μ n + δ*(∑ s ∈ μ.S, μ.w s * (b s y)^2) -
      4*L^2*δ^2 * (∑ g ∈ μ.S^(n+1), W μ (n+1) g * (b g y)^2) ≤ entropy μ (n+1) := by
  let D := 4*L^2*δ^2
  have h (g : G) :
      (∑ s ∈ μ.S, μ.w s * (ent (W μ n (s⁻¹*g)) + δ*b s y*(W μ n (s⁻¹*g)*b g y))) -
        D * (W μ (n+1) g * (b g y)^2) ≤ ent (W μ (n+1) g) := by
    rw [W_succ, sum_mul, mul_sum, ← sum_sub_distrib]
    refine le_trans ?_ (ent_step μ hw hL hd (fun s => b s y) ha (hh y)
      (fun s => W μ n (s⁻¹*g)) (fun s => W_nonneg μ n _) (b g y))
    apply sum_le_sum
    intro s _
    unfold D
    exact le_of_eq (by ring)
  have he (s : G) (hs : s ∈ μ.S) :
      ∑ g ∈ μ.S^(n+1), μ.w s * (ent (W μ n (s⁻¹*g)) + δ*b s y*(W μ n (s⁻¹*g)*b g y)) =
        μ.w s * entropy μ n + δ * (μ.w s * (b s y)^2) := by
    rw [← mul_sum,sum_add_distrib,ent_shift μ n hs,← mul_sum,
      W_shift μ n hs (fun g => b g y)]
    simp_rw [hb s, mul_add, sum_add_distrib, ← sum_mul,W_mass,hz]
    ring
  have hi := sum_le_sum (s:=μ.S^(n+1)) (fun g _ => h g)
  rw [sum_sub_distrib,← mul_sum,sum_comm,sum_congr rfl he,
    sum_add_distrib,← sum_mul,← mul_sum,μ.mass,one_mul] at hi
  exact hi

theorem expGrowth_of_moment (hw : ∀ s ∈ μ.S, 0 < μ.w s)
    {b : G → G → ℝ} (hb : RegularCocycle b) (hh : Harmonic μ b)
    (y : G) {C : ℝ} (hC : 0 < C) (hp : 0 < ∑ s ∈ μ.S, μ.w s * (b s y)^2)
    (hz : ∀ n : ℕ, ∀ x, (∑ g ∈ μ.S^n, W μ n g * b g x) = 0)
    (hm : ∀ n : ℕ, ∀ x, (∑ g ∈ μ.S^n, W μ n g * (b g x)^2) ≤ C) :
    ExpGrowth μ.S := by
  let A := ∑ s ∈ μ.S, μ.w s * (b s y)^2
  have hA : 0 < A := hp
  let L := 1 + ∑ s ∈ μ.S, |b s y|
  have hL : 0 < L := by unfold L; positivity
  have ha (s) (hs : s ∈ μ.S) : |b s y| ≤ L :=
    (single_le_sum (f:=fun s => |b s y|) (fun _ _ => abs_nonneg _) hs).trans
      (le_add_of_nonneg_left zero_le_one)
  let δ := A/(8*L^2*C)
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : δ * (8*L^2*C) = A := div_mul_cancel₀ _ (by positivity)
  have ht (n : ℕ) : (δ*A/2) * n ≤ entropy μ n := by
    induction n with
    | zero => simp [entropy,W_zero,ent]
    | succ n ih =>
      have h := entropy_gain μ hw hL hd hb hh y ha n (hz n)
      have hx := mul_le_mul_of_nonneg_left (hm (n+1) y) (by positivity : 0 ≤ 4*L^2*δ^2)
      rw [Nat.cast_succ]
      change entropy μ n + δ * A - _ ≤ _ at h
      linarith only [ih,h,hx,congrArg (fun r : ℝ => δ*r) hδ]
  refine ⟨1,δ*A/2,one_pos,by positivity,fun n => ?_⟩
  have hs : μ.S.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at hp
    exact hp.false
  have hv : (0:ℝ) < (μ.S^n).card := Nat.cast_pos.mpr (card_pos.mpr hs.pow)
  have he := exp_le_exp.mpr ((ht n).trans (entropy_upper μ n))
  rw [exp_log hv] at he
  rw [one_mul]
  exact he.trans (Nat.cast_le.mpr (card_le_card (pow_subset_pow_left subset_union_left)))

theorem expGrowth_of_expands {S : Finset G} (h : Burnside.Expands S) : ExpGrowth S := by
  obtain ⟨ε,hε,he⟩ := h
  refine ⟨1,log (1+ε),one_pos,log_pos (by linarith),fun R => ?_⟩
  have hp (n : ℕ) : (1+ε)^n ≤ ((S^n).card:ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ']
      exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (he _)
  rw [one_mul,mul_comm (log _),exp_nat_mul,exp_log (by positivity)]
  exact (hp R).trans (Nat.cast_le.mpr (card_le_card (pow_subset_pow_left subset_union_left)))

open scoped ENNReal

theorem expGrowth_of_reduced (hw : ∀ s ∈ μ.S, 0 < μ.w s)
    (hg : FastGrowth μ.S) (hgen : Subgroup.closure (μ.S : Set G) = ⊤)
    {p : ℝ≥0∞} (hp : 1 ≤ p.toReal) {b : G → G → ℝ} (hb : RegularCocycle b)
    (hm : ∀ g, Memℓp (b g) p) (hn : ¬ AlmostInner p b) : ExpGrowth μ.S := by
  let r := ENNReal.ofReal (p.toReal+2)
  have hr : r.toReal = p.toReal+2 := ENNReal.toReal_ofReal (by positivity)
  obtain ⟨_,_,hc,hh,hc',hne⟩ := harmonic_replacement_of_growth μ hw hg hp
    (by linarith : p.toReal < r.toReal) hb hm hn
  obtain ⟨y,C,hC,hp',hz,hm'⟩ := growth_moment μ hw hg hgen
    (by linarith : 2 ≤ r.toReal) hc hh hc' hne
  exact expGrowth_of_moment μ hw hc hh y hC hp' hz hm'

end GroupBetti.MW.HeatTransfer
