-- group-betti/GroupBetti/LpLarge.lean
import GroupBetti.HeatTransfer
import GroupBetti.BoundedExponent

/-! Transfer of expansion to conjugation outside an ℓᵖ cocycle sublevel.
For every finite real p≥1, use a pointwise two-term inequality for the
p-th power. This avoids changing the exponent or passing through ℓ². -/
noncomputable section
namespace GroupBetti.MW.HeatTransfer
open Finset Filter
open scoped ENNReal Pointwise Topology

variable {G : Type*} [Group G] {p : ℝ≥0∞}

/-- Scalar two-term estimate with the principal coefficient as close
to one as desired. -/
theorem two_term {p δ : ℝ} (hp : 0 < p) (hd : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ x y : ℝ,
      ‖x‖^p ≤ (1+δ)*‖y‖^p + B*‖x-y‖^p := by
  let d := (1+δ)^p⁻¹
  have hd1 : 1 < d := Real.one_lt_rpow (by linarith) (by positivity)
  have hd0 : 0 < d := by linarith
  have hd2 : 0 < d-1 := by linarith
  refine ⟨(d/(d-1))^p, by positivity, fun x y => ?_⟩
  rcases le_or_gt ‖x‖ (d*‖y‖) with h|h
  · have hh := Real.rpow_le_rpow (norm_nonneg _) h hp.le
    rw [Real.mul_rpow hd0.le (norm_nonneg _),show d^p = 1+δ from
      Real.rpow_inv_rpow (by positivity) hp.ne'] at hh
    exact hh.trans (le_add_of_nonneg_right (by positivity))
  · have hh : ‖x‖ ≤ d/(d-1) * ‖x-y‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hd2]
      linarith only [h, mul_le_mul_of_nonneg_left (norm_le_norm_sub_add x y) hd0.le]
    have h' := Real.rpow_le_rpow (norm_nonneg _) hh hp.le
    rw [Real.mul_rpow (by positivity) (norm_nonneg _)] at h'
    exact h'.trans (le_add_of_nonneg_left (by positivity))

private def shiftP (hp : 0 < p.toReal) (g : G) (f : Seq G p) : Seq G p :=
  ⟨fun x => f (g⁻¹*x),memℓp_gen (((lp.memℓp f).summable hp).comp_injective
    (Equiv.mulLeft g⁻¹).injective)⟩

private theorem norm_shift (hp : 0 < p.toReal) (g : G) (f : Seq G p) :
    ‖shiftP hp g f‖ = ‖f‖ := by
  rw [lp.norm_eq_tsum_rpow hp,lp.norm_eq_tsum_rpow hp]
  exact congrArg (fun x : ℝ => x^(1/p.toReal))
    ((Equiv.mulLeft g⁻¹).tsum_eq (fun x => ‖f x‖^p.toReal))

private theorem shift_smul (hp : 0 < p.toReal) (g : G) (f : Seq G p) (r : ℝ) :
    shiftP hp g (r • f) = r • shiftP hp g f := rfl

section
variable [Fact (1 ≤ p)]
private def unitP (f : Seq G p) := ‖f‖⁻¹ • f

omit [Group G] in
private theorem norm_unitP {f : Seq G p} (h : 0 < ‖f‖) : ‖unitP f‖ = 1 := by
  rw [unitP,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ h.ne']

omit [Group G] in
private theorem unitP_le (f : Seq G p) : ‖unitP f‖ ≤ 1 := by
  by_cases hf : f = 0
  · simp [hf,unitP]
  exact (norm_unitP (norm_pos_iff.mpr hf)).le

omit [Group G] in
private theorem unitP_scale (f : Seq G p) : ‖f‖ • unitP f = f := by
  by_cases hf : f = 0
  · simp [hf]
  exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hf) f

private theorem close_units (hp : 0 < p.toReal) {b : G → G → ℝ}
    (hb : RegularCocycle b) (hm : ∀ g, Memℓp (b g) p)
    (s g : G) :
    let v := fun h => (⟨b h,hm h⟩ : Seq G p)
    ‖v g‖ * ‖shiftP hp s (unitP (v g)) - unitP (v (s*g*s⁻¹))‖ ≤ 4 * ‖v s‖ := by
  intro v
  let h := s*g*s⁻¹
  have he : shiftP hp s (v g) - v h = shiftP hp h (v s) - v s := by
    refine lp.ext (funext fun x => ?_)
    change b g (s⁻¹*x) - b h x = b s (h⁻¹*x) - b s x
    have hh := hb h s x
    rw [show h * s = s * g by simp [h], hb s g] at hh
    linarith only [hh]
  have hb' : ‖shiftP hp s (v g) - v h‖ ≤ 2 * ‖v s‖ := by
    rw [he,two_mul]
    simpa only [norm_shift] using norm_sub_le (shiftP hp h (v s)) (v s)
  have he' : ‖v g‖ • (shiftP hp s (unitP (v g)) - unitP (v h)) =
      shiftP hp s (v g) - v h + (‖v h‖ - ‖v g‖) • unitP (v h) := by
    rw [smul_sub,← shift_smul,unitP_scale,sub_smul,unitP_scale]
    abel
  have hn := abs_norm_sub_norm_le (v h) (shiftP hp s (v g))
  rw [norm_shift,norm_sub_rev] at hn
  change ‖v g‖ * ‖shiftP hp s (unitP (v g)) - unitP (v h)‖ ≤ _
  rw [← Real.norm_of_nonneg (norm_nonneg (v g)),← norm_smul,he']
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs]
  have hbd := mul_le_mul_of_nonneg_left (unitP_le (v h)) (abs_nonneg (‖v h‖ - ‖v g‖))
  linarith only [hbd,hn,hb']
end

variable [DecidableEq G] {S : Finset G}
open Burnside

omit [Group G] [DecidableEq G] in
private theorem density_sum (hp : 0 < p.toReal) (A : Finset G) (v : G → Seq G p) :
    HasSum (fun x => ∑ g ∈ A, ‖v g x‖^p.toReal) (∑ g ∈ A, ‖v g‖^p.toReal) := by
  exact hasSum_sum (f := fun g x => ‖v g x‖^p.toReal) fun g _ => lp.hasSum_norm hp (v g)

private theorem density_point {δ M : ℝ} (hd : 0 < δ) (hM : 0 < M)
    (hscalar : ∀ x y : ℝ, ‖x‖^p.toReal ≤ (1+δ)*‖y‖^p.toReal + M*‖x-y‖^p.toReal) (A : Finset G) (u : G → Seq G p)
    (s : G) (hs : s ∈ S) (x : G) :
    (∑ g ∈ A, ‖u g x‖^p.toReal) ≤
      (1+δ) * (∑ h ∈ conjSet S A, ‖u h (s*x)‖^p.toReal) +
      M * ∑ r ∈ S, ∑ g ∈ A, ‖u g (r⁻¹*(s*x)) - u (r*g*r⁻¹) (s*x)‖^p.toReal := by
  let h := fun g => s*g*s⁻¹
  have hs' : A.image h ⊆ conjSet S A := subset_biUnion_of_mem (fun s => A.image fun g => s*g*s⁻¹) hs
  have hmain : ∑ g ∈ A, ‖u (h g) (s*x)‖^p.toReal ≤
      ∑ t ∈ conjSet S A, ‖u t (s*x)‖^p.toReal := by
    have hi : Function.Injective h := fun _ _ he => mul_left_cancel (mul_right_cancel he)
    rw [← sum_image (f := fun t => ‖u t (s*x)‖^p.toReal) hi.injOn]
    exact sum_le_sum_of_subset_of_nonneg hs' (fun _ _ _ => by positivity)
  have herror := single_le_sum
    (f := fun r => ∑ g ∈ A, ‖u g (r⁻¹*(s*x)) - u (r*g*r⁻¹) (s*x)‖^p.toReal)
    (fun _ _ => sum_nonneg fun _ _ => by positivity) hs
  rw [inv_mul_cancel_left] at herror
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hmain (by positivity))
    (mul_le_mul_of_nonneg_left herror (by positivity)))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun g _ => hscalar _ _

/-- Transfer a scalar expansion bound to the index set, with a penalty
for the equivariance defect of the family. -/
private theorem density_bound (hp : 0 < p.toReal) {δ M : ℝ} (hd : 0 < δ) (hM : 0 < M)
    (hscalar : ∀ x y : ℝ, ‖x‖^p.toReal ≤ (1+δ)*‖y‖^p.toReal + M*‖x-y‖^p.toReal)
    (he : ∀ F : Finset G, (1+3*δ) * (F.card : ℝ) ≤ ((S * F).card : ℝ))
    (A : Finset G) (u : G → Seq G p) :
    (1+3*δ) * (∑ g ∈ A, ‖u g‖^p.toReal) ≤
      (1+δ) * (∑ h ∈ conjSet S A, ‖u h‖^p.toReal) +
      M * ∑ s ∈ S, ∑ g ∈ A, ‖shiftP hp s (u g) - u (s*g*s⁻¹)‖^p.toReal := by
  let d := fun (s g : G) => shiftP hp s (u g) - u (s*g*s⁻¹)
  let f := fun x => ∑ g ∈ A, ‖u g x‖^p.toReal
  let F := fun x => (1+δ) * (∑ h ∈ conjSet S A, ‖u h x‖^p.toReal) +
      M * ∑ s ∈ S, ∑ g ∈ A, ‖d s g x‖^p.toReal
  have hf : HasSum f (∑ g ∈ A, ‖u g‖^p.toReal) := density_sum hp A u
  have hd' : HasSum (fun x => ∑ s ∈ S, ∑ g ∈ A, ‖d s g x‖^p.toReal)
      (∑ s ∈ S, ∑ g ∈ A, ‖d s g‖^p.toReal) :=
    hasSum_sum (f := fun s x => ∑ g ∈ A, ‖d s g x‖^p.toReal) (fun s _ => density_sum hp A (d s))
  have hF := ((density_sum hp (conjSet S A) u).mul_left (1+δ)).add (hd'.mul_left M)
  have ht : Tendsto (fun B : Finset G => (1+3*δ) * ∑ x ∈ B, f x)
      atTop (𝓝 ((1+3*δ) * (∑ g ∈ A, ‖u g‖^p.toReal))) :=
    (show Tendsto (fun B : Finset G => ∑ x ∈ B, f x) atTop
      (𝓝 (∑ g ∈ A, ‖u g‖^p.toReal)) from hf).const_mul _
  refine le_of_tendsto ht (Eventually.of_forall fun B => ?_)
  refine (layer_bound he B f F (fun _ _ => by unfold f; positivity)
    (fun s hs x _ => density_point hd hM hscalar A u s hs x)).trans ?_
  exact hF.summable.sum_le_tsum (S * B) (fun x _ => by dsimp; positivity) |>.trans_eq hF.tsum_eq

private theorem density_expansion [Fact (1 ≤ p)] (hp : 0 < p.toReal) {δ M : ℝ} (hd : 0 < δ) (hM : 0 < M)
    (hscalar : ∀ x y : ℝ, ‖x‖^p.toReal ≤ (1+δ)*‖y‖^p.toReal + M*‖x-y‖^p.toReal)
    (he : ∀ F : Finset G, (1+3*δ) * (F.card : ℝ) ≤ ((S * F).card : ℝ))
    (A : Finset G) (u : G → Seq G p)
    (hu : ∀ g, ‖u g‖ ≤ 1) (hu' : ∀ g ∈ A, ‖u g‖ = 1)
    {t : ℝ} (ht : M*S.card*t^p.toReal = δ)
    (ha : ∀ s ∈ S, ∀ g ∈ A, ‖shiftP hp s (u g) - u (s*g*s⁻¹)‖ ≤ t) :
    (1+δ/(1+δ)) * (A.card : ℝ) ≤ ((conjSet S A).card : ℝ) := by
  have hmain : (∑ h ∈ conjSet S A, ‖u h‖^p.toReal) ≤ ((conjSet S A).card : ℝ) := by
    simpa using sum_le_card_nsmul (conjSet S A) (fun h => ‖u h‖^p.toReal) 1
      (fun h _ => Real.rpow_le_one (norm_nonneg _) (hu h) hp.le)
  have herror : (∑ s ∈ S, ∑ g ∈ A, ‖shiftP hp s (u g) - u (s*g*s⁻¹)‖^p.toReal) ≤
      ∑ _ ∈ S, ∑ _ ∈ A, t^p.toReal :=
    sum_le_sum fun s hs => sum_le_sum fun g hg =>
      Real.rpow_le_rpow (norm_nonneg _) (ha s hs g hg) hp.le
  have hb := (density_bound hp hd hM hscalar he A u).trans (add_le_add
    (mul_le_mul_of_nonneg_left hmain (by positivity))
    (mul_le_mul_of_nonneg_left herror (by positivity)))
  rw [sum_congr rfl (fun g hg => show ‖u g‖^p.toReal = (1:ℝ) by rw [hu' g hg, Real.one_rpow])] at hb
  simp only [sum_const, nsmul_eq_mul, mul_one] at hb
  have hx := congrArg (fun y : ℝ => y * A.card) ht
  rw [add_mul, one_mul, div_mul_eq_mul_div, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  linarith only [hb,hx]

/-- Expansion outside a sublevel set for an arbitrary finite ℓᵖ cocycle. -/
theorem lp_conj_off_real (h1 : (1:G) ∈ S) (he : Burnside.Expands S)
    (hp : 1 ≤ p.toReal) {b : G → G → ℝ} (hb : MW.HeatTransfer.RegularCocycle b)
    (hm : ∀ g, Memℓp (b g) p) :
    ∃ C : ℝ, 0 < C ∧ Burnside.ConjExpands S (fun g =>
      C < ‖(⟨b g,hm g⟩ : Seq G p)‖) := by
  have hp0 : 0 < p.toReal := by linarith
  have : Fact (1 ≤ p) := ⟨(ENNReal.toReal_le_toReal ENNReal.one_ne_top
    (ENNReal.toReal_pos_iff.mp hp0).2.ne).mp (by rwa [ENNReal.toReal_one])⟩
  let v (g : G) := (⟨b g,hm g⟩ : Seq G p)
  obtain ⟨ε,hε,he⟩ := he
  let δ := ε/3
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨M,hM,hscalar⟩ := two_term hp0 hd
  have he' : ∀ F : Finset G, (1+3*δ) * (F.card : ℝ) ≤ ((S * F).card : ℝ) := by
    rwa [show 1+3*δ = 1+ε by dsimp [δ]; ring]
  have hc : (0 : ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr ⟨1,h1⟩)
  let t := (δ/(M*S.card))^p.toReal⁻¹
  have ht : 0 < t := by unfold t; positivity
  have ht' : M*S.card*t^p.toReal = δ := by
    rw [show t^p.toReal = δ/(M*S.card) from Real.rpow_inv_rpow (by positivity) hp0.ne',
      mul_div_cancel₀ _ (by positivity)]
  obtain ⟨r, _, hr⟩ := S.exists_max_image (fun s => ‖v s‖) ⟨1,h1⟩
  let C := 4 * ‖v r‖ / t
  refine ⟨C + 1, by unfold C; positivity, δ/(1+δ), by positivity, fun A hA => ?_⟩
  have ha (g : G) (hg : g ∈ A) : C < ‖v g‖ :=
    (lt_add_one C).trans (hA g hg)
  have hg' (g : G) (hg : g ∈ A) : 0 < ‖v g‖ :=
    lt_of_le_of_lt (by unfold C; positivity) (ha g hg)
  refine density_expansion hp0 hd hM hscalar he' A (fun g => unitP (v g))
    (fun g => unitP_le _) (fun g hg => norm_unitP (hg' g hg)) ht' ?_
  intro s hs g hg
  apply le_of_mul_le_mul_left _ (hg' g hg)
  exact (close_units hp0 hb hm s g).trans ((mul_le_mul_of_nonneg_left (hr s hs)
    (by norm_num : (0:ℝ) ≤ 4)).trans ((div_lt_iff₀ ht).mp (ha g hg)).le)

/-- The natural-exponent form, including q=1. -/
theorem lp_conj_off (h1 : (1:G) ∈ S) (he : Burnside.Expands S)
    {q : ℕ} (hq : 1 ≤ q) {b : G → G → ℝ} (hb : MW.HeatTransfer.RegularCocycle b)
    (hm : ∀ g, Memℓp (b g) (q:ℝ≥0∞)) :
    ∃ C : ℝ, 0 < C ∧ Burnside.ConjExpands S (fun g =>
      C < ‖(⟨b g,hm g⟩ : Seq G (q:ℝ≥0∞))‖) :=
  lp_conj_off_real h1 he (by simp [hq]) hb hm

end GroupBetti.MW.HeatTransfer
