-- group-betti/GroupBetti/HeatTransfer.lean
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Heat-kernel harmonic replacement for regular cohomology.
The hypothesis on transition probabilities is summability of one power
of the largest atom. There is no symmetry or laziness assumption.
-/

open Filter Finset
open scoped ENNReal Topology

noncomputable section
namespace GroupBetti.MW.HeatTransfer
variable {G : Type*} [Group G]

/-- A finitely supported probability law. -/
structure StepMeasure (G : Type*) where
  S : Finset G
  w : G → ℝ
  pos : ∀ s ∈ S, 0 ≤ w s
  mass : ∑ s ∈ S, w s = 1

variable (μ : StepMeasure G)

/-- One step in the regular representation. -/
def P (f : G → ℝ) (x : G) : ℝ := ∑ s ∈ μ.S, μ.w s * f (s⁻¹ * x)

/-- Atomic transition kernel. -/
def kernel (n : ℕ) (x y : G) : ℝ := by
  classical
  exact ((P μ)^[n] (fun z => if y = z then 1 else 0)) x

theorem kernel_formula (f : G → ℝ) (n : ℕ) (x : G) :
    HasSum (fun y => f y * kernel μ n x y) (((P μ)^[n] f) x) := by
  classical
  induction n generalizing x with
  | zero =>
    apply (hasSum_ite_eq x (f x)).congr_fun
    intro y
    by_cases h : y = x <;> simp [kernel, h]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine (hasSum_sum (s := μ.S) (f := fun s y => μ.w s * (f y * kernel μ n (s⁻¹ * x) y))
        (a := fun s => μ.w s * ((P μ)^[n] f) (s⁻¹ * x))
        (fun s _ => (ih (s⁻¹ * x)).mul_left (μ.w s))).congr_fun ?_
    intro y
    simp only [kernel, Function.iterate_succ_apply', P, mul_sum]
    exact Finset.sum_congr rfl fun s _ => mul_left_comm _ _ _

theorem mean_bound {n : ℕ} {a : ℝ} (ha : ∀ x y, kernel μ n x y ≤ a)
    {f : G → ℝ} (hf : Summable f) (hf' : ∀ x, 0 ≤ f x) (x : G) :
    ((P μ)^[n] f) x ≤ a * ∑' y, f y := by
  have h := kernel_formula μ f n x
  rw [← h.tsum_eq, ← hf.tsum_mul_left a] -- sum factor
  exact h.summable.tsum_le_tsum (fun y => by
    rw [mul_comm a]
    exact mul_le_mul_of_nonneg_left (ha x y) (hf' y)) (hf.mul_left a)

theorem mass_preserved (n : ℕ) {f : G → ℝ} (hf : Summable f) :
    HasSum ((P μ)^[n] f) (∑' x, f x) := by
  induction n with
  | zero => exact hf.hasSum
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h := hasSum_sum (s := μ.S)
      (f := fun s x => μ.w s * ((P μ)^[n] f) (s⁻¹ * x))
      (a := fun s => μ.w s * ∑' x, f x)
      (fun s _ => (((Equiv.mulLeft s⁻¹).hasSum_iff).mpr ih).mul_left (μ.w s))
    rw [← Finset.sum_mul, μ.mass, one_mul] at h
    exact h

theorem iterate_Jensen {p : ℝ} (hp : 1 ≤ p) (f : G → ℝ) (n : ℕ) (x : G) :
    ‖((P μ)^[n] f) x‖ ^ p ≤ ((P μ)^[n] (fun z => ‖f z‖ ^ p)) x := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    let u := (P μ)^[n] f
    have H : ‖P μ u x‖ ≤ ∑ s ∈ μ.S, μ.w s * ‖u (s⁻¹ * x)‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro s hs
      rw [norm_mul, Real.norm_of_nonneg (μ.pos s hs)]
    refine (Real.rpow_le_rpow (norm_nonneg _) H (by linarith)).trans ?_
    refine (Real.rpow_arith_mean_le_arith_mean_rpow μ.S μ.w (fun s => ‖u (s⁻¹ * x)‖)
      μ.pos μ.mass (fun _ _ => norm_nonneg _) hp).trans ?_
    exact Finset.sum_le_sum (fun s hs => mul_le_mul_of_nonneg_left (ih _) (μ.pos s hs))

private theorem scalar_interp {x a C p r : ℝ} (hx : 0 ≤ x)
    (hp : 0 < p) (hr : p < r) (h : x ^ p ≤ a * C) :
    x ^ r ≤ (a * C) ^ ((r - p) / p) * x ^ p := by
  have hpr : p * ((r-p) / p) = r-p := mul_div_cancel₀ _ hp.ne'
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hx p) h (div_nonneg (by linarith) hp.le :
    0 ≤ (r-p)/p)
  rw [← Real.rpow_mul hx, hpr] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hx p)
  rwa [← Real.rpow_add' hx (by linarith : r - p + p ≠ 0), sub_add_cancel] at h2

private theorem scale_interp {a C p r : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ C)
    (hp : 0 < p) (hr : p < r) :
    (a * C) ^ ((r - p) / p) * C =
    (a ^ (1 / p - 1 / r) * C ^ (1 / p)) ^ r := by
  have hr' : 0 < r := hp.trans hr
  have h1 : (1 / p - 1 / r) * r = (r - p) / p := by
    rw [sub_mul, one_div, one_div, inv_mul_cancel₀ hr'.ne', sub_div,
       div_self hp.ne', div_eq_mul_inv, mul_comm p⁻¹]
  have h2 : (1 / p) * r = (r - p) / p + 1 := by
    rw [sub_div, div_self hp.ne', sub_add_cancel, one_div, div_eq_mul_inv, mul_comm p⁻¹]
  rw [Real.mul_rpow ha hc, Real.mul_rpow (Real.rpow_nonneg ha _)
      (Real.rpow_nonneg hc _), ← Real.rpow_mul ha, ← Real.rpow_mul hc, h1, h2,
      Real.rpow_add' hc (by have := div_pos (sub_pos.mpr hr) hp; linarith :
        (r-p)/p + 1 ≠ 0), Real.rpow_one, mul_assoc]

variable {p r : ℝ≥0∞}

theorem iterate_mem (hp : 1 ≤ p.toReal) {f : G → ℝ} (hf : Memℓp f p) (n : ℕ) :
    Memℓp ((P μ)^[n] f) p := by
  have hp0 : 0 < p.toReal := by linarith
  exact memℓp_gen ((mass_preserved μ n (hf.summable hp0)).summable.of_nonneg_of_le
    (fun z => Real.rpow_nonneg (norm_nonneg _) _) (iterate_Jensen μ hp f n))

private theorem exponents (hp : 1 ≤ p.toReal) (hr : p.toReal < r.toReal) : p ≤ r := by
  exact ((ENNReal.toReal_lt_toReal
    (ENNReal.toReal_pos_iff.mp (by linarith : 0 < p.toReal)).2.ne
    (ENNReal.toReal_pos_iff.mp (by linarith : 0 < r.toReal)).2.ne).mp hr).le

abbrev Seq (G : Type*) (p : ℝ≥0∞) := lp (fun _ : G => ℝ) p

/-- The probability powers as elements of ℓ^r. -/
def heat (hp : 1 ≤ p.toReal) (hr : p.toReal < r.toReal) {f : G → ℝ}
    (hf : Memℓp f p) (n : ℕ) : Seq G r :=
  ⟨(P μ)^[n] f, (iterate_mem μ hp hf n).of_exponent_ge (exponents hp hr)⟩

theorem heat_norm (hp : 1 ≤ p.toReal) (hr : p.toReal < r.toReal) {f : G → ℝ}
    (hf : Memℓp f p) (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (hk : ∀ x y, kernel μ n x y ≤ a) :
    ‖heat μ hp hr hf n‖ ≤
    a ^ (1 / p.toReal - 1 / r.toReal) * (∑' x, ‖f x‖ ^ p.toReal) ^ (1 / p.toReal) := by
  let C := ∑' x, ‖f x‖ ^ p.toReal
  have hp0 : 0 < p.toReal := by linarith
  have hc : 0 ≤ C := tsum_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  let α := (r.toReal - p.toReal) / p.toReal
  have hn := Real.rpow_nonneg (mul_nonneg ha hc) α
  apply lp.norm_le_of_tsum_le (hp0.trans hr) (mul_nonneg (Real.rpow_nonneg ha _)
    (Real.rpow_nonneg hc _))
  rw [← scale_interp ha hc hp0 hr]
  have h := (mass_preserved μ n (hf.summable hp0)).mul_left ((a * C) ^ α)
  refine le_trans ?_ h.tsum_eq.le
  refine ((lp.memℓp (heat μ hp hr hf n)).summable (hp0.trans hr)).tsum_le_tsum ?_ h.summable
  intro x
  have hj := iterate_Jensen μ hp f n x
  have hB := hj.trans (mean_bound μ hk (hf.summable hp0)
    (fun _ => Real.rpow_nonneg (norm_nonneg _) _) x)
  exact (scalar_interp (norm_nonneg _) hp0 hr hB).trans (mul_le_mul_of_nonneg_left hj hn)

/-- Existence of the Green potential with exact Poisson equation. -/
theorem green (hp : 1 ≤ p.toReal) (hr : p.toReal < r.toReal) {a : ℕ → ℝ}
    (ha : ∀ n, 0 ≤ a n) (hk : ∀ n x y, kernel μ n x y ≤ a n)
    (hs : Summable fun n => a n ^ (1 / p.toReal - 1 / r.toReal))
    {f : G → ℝ} (hf : Memℓp f p) :
    ∃ v : G → ℝ, Memℓp v r ∧ ∀ x, v x = f x + P μ v x := by
  have hrr : 1 ≤ r := by
    refine (ENNReal.toReal_le_toReal ENNReal.one_ne_top
      (ENNReal.toReal_pos_iff.mp (by linarith : 0 < r.toReal)).2.ne).mp ?_
    rw [ENNReal.toReal_one]
    exact hp.trans hr.le
  let _ : Fact (1 ≤ r) := ⟨hrr⟩
  let F : ℕ → Seq G r := heat μ hp hr hf
  have hF : Summable F := Summable.of_norm_bounded
    (hs.mul_right ((∑' x, ‖f x‖ ^ p.toReal) ^ (1 / p.toReal)))
    (fun n => heat_norm μ hp hr hf n (ha n) (hk n))
  let v : Seq G r := ∑' n, F n
  have hv (x : G) : HasSum (fun n => (F n) x) (v x) := by
    let ev : Seq G r →+ ℝ := {
      toFun := fun g => g x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    exact hF.hasSum.map ev (lp.lipschitzWith_one_eval r x).continuous
  refine ⟨v, lp.memℓp v, fun x => ?_⟩
  have hd : HasSum (fun n => (F (n+1)) x) (P μ v x) := by
    refine (hasSum_sum (s := μ.S) (f := fun s n => μ.w s * (F n) (s⁻¹ * x))
      (a := fun s => μ.w s * v (s⁻¹ * x)) (fun s _ =>
        (hv (s⁻¹ * x)).mul_left _)).congr_fun ?_
    intro n
    change ((P μ)^[n+1] f) x = P μ ((P μ)^[n] f) x
    rw [Function.iterate_succ_apply']
  exact (hv x).tsum_eq.symm.trans ((hv x).summable.tsum_eq_zero_add.trans
    (congrArg (fun z => f x + z) hd.tsum_eq))

/-- Left regular 1-cocycle in coordinate form. -/
def RegularCocycle (b : G → G → ℝ) : Prop :=
  ∀ g h x : G, b (g * h) x = b g x + b h (g⁻¹ * x)

/-- Approximation on each finite set in the ℓ^p norm, expressed using pth powers. -/
def AlmostInner (p : ℝ≥0∞) (b : G → G → ℝ) : Prop :=
  ∀ K : Finset G, ∀ ε : ℝ, 0 < ε → ∃ v : G → ℝ, Memℓp v p ∧
    ∀ g ∈ K, (∑' x, ‖b g x - (v x - v (g⁻¹ * x))‖ ^ p.toReal) < ε ^ p.toReal

/-- The residual of soft thresholding is clipping. -/
def clip (e x : ℝ) := max (-e) (min e x)

def cut (e x : ℝ) := x - clip e x

theorem clip_sub_le (e x y : ℝ) : ‖clip e x - clip e y‖ ≤ ‖x - y‖ := by
  simp only [Real.norm_eq_abs, clip, max_def, min_def, abs_le]
  have h := le_abs_self (x - y)
  have h' := neg_le_abs (x - y)
  split_ifs <;> constructor <;> linarith

omit [Group G] in
theorem cut_mem {v : G → ℝ} (hv : Memℓp v r) (hr : 0 < r.toReal)
    {e : ℝ} (he : 0 < e) (p : ℝ≥0∞) : Memℓp (fun x => cut e (v x)) p := by
  have he' : 0 < e ^ r.toReal := Real.rpow_pos_of_pos he _
  have small : ∀ᶠ x in cofinite, ‖v x‖ ^ r.toReal < e ^ r.toReal :=
    (hv.summable hr).tendsto_cofinite_zero.eventually (gt_mem_nhds he')
  apply Memℓp.of_exponent_ge _ (show (0 : ℝ≥0∞) ≤ p from bot_le)
  apply memℓp_zero
  rw [← compl_compl {i | cut e (v i) ≠ 0}, ← Filter.mem_cofinite]
  filter_upwards [small] with x hx
  have hx' : |v x| ≤ e := by
    rw [← Real.norm_eq_abs]
    exact (Real.rpow_le_rpow_iff (norm_nonneg _) he.le hr).mp hx.le
  change ¬ cut e (v x) ≠ 0
  rw [cut, clip, min_eq_right (abs_le.mp hx').2, max_eq_right (abs_le.mp hx').1, sub_self]
  simp

theorem cut_error {v : G → ℝ} {b : G → G → ℝ}
    (hb : ∀ g x, b g x = v x - v (g⁻¹ * x)) (e : ℝ) (g x : G) :
    b g x - (cut e (v x) - cut e (v (g⁻¹ * x))) =
      clip e (v x) - clip e (v (g⁻¹ * x)) := by
  rw [hb, cut, cut]
  ring

/-- An ℓ^p cocycle inner over ℓ^r is reduced-trivial over ℓ^p. -/
theorem almostInner_of_potential {v : G → ℝ} {b : G → G → ℝ}
    (hp : 0 < p.toReal) (hr : 0 < r.toReal) (hv : Memℓp v r)
    (hb : ∀ g x, b g x = v x - v (g⁻¹ * x)) (hm : ∀ g, Memℓp (b g) p) :
    AlmostInner p b := by
  intro K ε hε
  let D := fun (e : ℝ) (g x : G) =>
    ‖b g x - (cut e (v x) - cut e (v (g⁻¹ * x)))‖ ^ p.toReal
  have ht (g : G) : Tendsto (fun e => ∑' x, D e g x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc (z : ℝ) : Tendsto (fun e => clip e z) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have hh : Continuous (fun e => clip e z) :=
        continuous_id.neg.max (continuous_id.min continuous_const)
      have hh' : clip 0 z = 0 := by
        rw [clip, neg_zero, max_eq_left (min_le_left _ _)]
      have h' : Tendsto (fun e => clip e z) (𝓝[>] (0:ℝ)) (𝓝 (clip 0 z)) := hh.continuousWithinAt
      rw [hh'] at h'
      exact h'
    have lim : Tendsto (fun e => ∑' x, D e g x) (𝓝[>] (0:ℝ)) (𝓝 (∑' _ : G, (0:ℝ))) := by
      refine tendsto_tsum_of_dominated_convergence (f := fun e => D e g)
        (g := fun _ => 0) ((hm g).summable hp) ?_ ?_
      · intro x
        simp only [D, cut_error hb]
        have h := (Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp
          ((hc (v x)).sub (hc (v (g⁻¹ * x)))).norm
        simpa [Function.comp_def, Real.zero_rpow hp.ne'] using h
      · filter_upwards with e x
        simp only [D]
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), cut_error hb, hb]
        exact Real.rpow_le_rpow (norm_nonneg _) (clip_sub_le _ _ _) hp.le
    simpa using lim
  have he : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e ∧ ∀ g ∈ K, (∑' x, D e g x) < ε ^ p.toReal := by
    exact (show ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e from self_mem_nhdsWithin).and
      ((Finset.eventually_all K).mpr fun g _ =>
        (ht g).eventually (gt_mem_nhds (Real.rpow_pos_of_pos hε _)))
  obtain ⟨e, he0, heK⟩ := he.exists
  exact ⟨_, cut_mem hv hr he0 p, heK⟩

/-- Weighted centering in the given step law. -/
def Harmonic (b : G → G → ℝ) : Prop :=
  ∀ x, ∑ s ∈ μ.S, μ.w s * b s x = 0

def center (b : G → G → ℝ) (v : G → ℝ) (g x : G) :=
  b g x - (v x - v (g⁻¹ * x))

theorem center_cocycle {b : G → G → ℝ} (hb : RegularCocycle b) (v : G → ℝ) :
    RegularCocycle (center b v) := by
  intro g h x
  simp only [center, hb g h x, mul_inv_rev, mul_assoc]
  ring

theorem center_harmonic {b : G → G → ℝ} {v : G → ℝ}
    (hv : ∀ x, v x = (∑ s ∈ μ.S, μ.w s * b s x) + P μ v x) :
    Harmonic μ (center b v) := by
  intro x
  simp only [center, mul_sub, sum_sub_distrib, ← Finset.sum_mul, μ.mass, one_mul]
  have h := hv x
  simp only [P] at h
  linarith

theorem center_mem {b : G → G → ℝ} {v : G → ℝ}
    (hp : 1 ≤ p.toReal) (hr : p.toReal < r.toReal)
    (hm : ∀ g, Memℓp (b g) p) (hv : Memℓp v r) (g : G) :
    Memℓp (center b v g) r := by
  have hr0 : 0 < r.toReal := by linarith
  have hvg : Memℓp (fun x => v (g⁻¹ * x)) r := by
    exact memℓp_gen ((hv.summable hr0).comp_injective (Equiv.mulLeft g⁻¹).injective)
  exact ((hm g).of_exponent_ge (exponents hp hr)).sub (hv.sub hvg)

/-- The harmonic replacement argument of Lemma 4, valid for every finite
exponent r>p with summable heat power. The output is cohomologous in
ℓ^r to the given cocycle. -/
theorem harmonic_replacement (hp : 1 ≤ p.toReal) (hr : p.toReal < r.toReal)
    {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hk : ∀ n x y, kernel μ n x y ≤ a n)
    (hs : Summable fun n => a n ^ (1 / p.toReal - 1 / r.toReal))
    {b : G → G → ℝ} (hb : RegularCocycle b) (hm : ∀ g, Memℓp (b g) p)
    (hn : ¬ AlmostInner p b) :
    ∃ v : G → ℝ, Memℓp v r ∧ RegularCocycle (center b v) ∧ Harmonic μ (center b v) ∧
      (∀ g, Memℓp (center b v g) r) ∧ ∃ g x, center b v g x ≠ 0 := by
  have hmean : Memℓp (fun x => ∑ s ∈ μ.S, μ.w s * b s x) p :=
    Memℓp.finsetSum μ.S (f := fun s x => μ.w s * b s x) (fun s _ =>
      (hm s).const_mul _)
  obtain ⟨v,hv,he⟩ := green μ hp hr ha hk hs hmean
  refine ⟨v, hv, center_cocycle hb v, center_harmonic μ he, center_mem hp hr hm hv, ?_⟩
  by_contra! h
  apply hn
  exact almostInner_of_potential (by linarith) (by linarith) hv
    (fun g x => sub_eq_zero.mp (h g x)) hm

end GroupBetti.MW.HeatTransfer
