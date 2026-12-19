-- group-betti/GroupBetti/HeatTransferExponential.lean
import GroupBetti.HeatTransferGrowth

/-!
Heat decay for walks on groups of exponential growth, including directed walks.
We use a single radius throughout the energy iteration, chosen at the end.
-/

open Filter Finset
open scoped ENNReal Topology Pointwise

noncomputable section
namespace GroupBetti.MW.HeatTransfer
variable {G : Type*} [Group G] (μ : StepMeasure G) [DecidableEq G]

def ExpGrowth (S : Finset G) : Prop :=
  ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ R : ℕ,
    c * Real.exp (d * R) ≤ ((S ∪ S⁻¹) ^ R).card

private theorem fixed_radius {u : ℕ → ℝ} (h0 : ∀ i, 0 ≤ u i)
    (hu : u 0 ≤ 1) (hle : Antitone u) {V C R : ℝ} (hv : 0 < V)
    (hc : 0 < C) (hr : 0 < R)
    (he : ∀ i, V * (u i - R^2 * (C * (u i - u (i+1)))) ≤ 2)
    (n : ℕ) :
    u n ≤ 4 / V + Real.exp (-(1/(2*C*R^2)) * n) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero]
    exact hu.trans (le_add_of_nonneg_left (by positivity))
  | succ n ih =>
    by_cases h : V * u n < 4
    · have h' : u n ≤ 4 / V := (le_div_iff₀ hv).mpr (by rw [mul_comm]; exact h.le)
      exact ((hle (Nat.le_succ n)).trans h').trans (le_add_of_nonneg_right (by positivity))
    have h' : u n ≤ 2*C*R^2 * (u n - u (n+1)) := by
      apply le_of_mul_le_mul_left _ hv
      linarith only [he n, h]
    let a := 1/(2*C*R^2)
    have ha : 0 < a := by dsimp [a]; positivity
    have hh : u (n+1) ≤ Real.exp (-a) * u n := by
      have hh : a * u n ≤ u n - u (n+1) := by
        dsimp [a]
        rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity), mul_comm _ (2*C*R^2)]
        exact h'
      have h' := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-a)) (h0 n)
      linarith
    refine hh.trans ((mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans ?_)
    rw [mul_add, ← Real.exp_add, Nat.cast_succ, mul_add, mul_one, add_comm _ (-a)]
    exact add_le_add_left (mul_le_of_le_one_left (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha.le))) _

private def rt (n : ℕ) := (n : ℝ) ^ ((3:ℝ)⁻¹)

private theorem rt_pow (n : ℕ) : rt n ^ 3 = n := by
  simpa only [rt,Nat.cast_ofNat] using Real.rpow_inv_natCast_pow (x := (n:ℝ))
    (Nat.cast_nonneg _) (n := 3) (by decide)

private theorem rt_nonneg (n : ℕ) : 0 ≤ rt n := by unfold rt; positivity

private theorem rt_mono : Monotone rt := fun _ _ h =>
  Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr h) (by positivity)

private theorem energy_exp (hw : ∀ s ∈ μ.S, 0 < μ.w s) (hg : ExpGrowth μ.S) :
    ∃ A k : ℝ, 0 < A ∧ 0 < k ∧ ∀ n : ℕ,
      energy μ n ≤ A * Real.exp (-(4*k) * rt n) := by
  obtain ⟨C,hC,hh⟩ := ball_energy μ hw
  obtain ⟨c,d,hc,hd,hvol⟩ := hg
  let k := min (d/4) (1/(32*C))
  have hk : 0 < k := by dsimp [k]; positivity
  have hk1 : 4*k ≤ d := by linarith only [show k ≤ d/4 from min_le_left _ _]
  have hk2 : k*(32*C) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨4/c+1, k, by positivity, hk, fun n => ?_⟩
  by_cases hn : n = 0
  · subst n
    rw [show rt 0 = 0 by simp [rt, Real.zero_rpow],mul_zero,Real.exp_zero,mul_one]
    exact (energy_unit μ 0).trans (le_add_of_nonneg_left (by positivity))
  have hr : 1 ≤ rt n := by
    have h := rt_mono (Nat.one_le_iff_ne_zero.mpr hn)
    simpa [rt] using h
  let R := ⌈rt n⌉₊
  have hR : rt n ≤ (R:ℝ) := Nat.le_ceil _
  have hR' : (R:ℝ) ≤ 2*rt n := by
    linarith only [show (R:ℝ) < rt n + 1 from Nat.ceil_lt_add_one (rt_nonneg n), hr]
  have hR0 : 0 < (R:ℝ) := by linarith
  let V : ℝ := ((μ.S ∪ μ.S⁻¹)^R).card
  have hV : 0 < V := lt_of_lt_of_le (by positivity) (hvol R)
  have he (i : ℕ) : V * (energy μ i - (R : ℝ)^2 *
      (C * (energy μ i - energy μ (i+1)))) ≤ 2 := by
    simpa only [V,energy,lazyHeat,Function.iterate_succ_apply'] using
      hh _ (lazy_sq μ i) (lazy_mass μ i) (lazy_nonneg μ i) R
  refine (fixed_radius (energy_nonneg μ) (energy_unit μ 0) (energy_antitone μ)
    hV hC hR0 he n).trans ?_
  rw [add_mul,one_mul]
  apply add_le_add
  · have h : 4*k * rt n ≤ d*(R:ℝ) := mul_le_mul hk1 hR (rt_nonneg n) hd.le
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) hc.le).trans (hvol R))
  · apply Real.exp_le_exp.mpr
    rw [neg_mul,neg_mul,neg_le_neg_iff,div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
    calc
      _ ≤ 4*k * rt n * (2*C*(2*rt n)^2) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR0.le hR' _) (by positivity))
        (by positivity)
      _ = k*(32*C) * (rt n)^3 := by ring
      _ ≤ 1 * (rt n)^3 := mul_le_mul_of_nonneg_right hk2 (by positivity)
      _ = _ := by rw [one_mul,rt_pow]

private theorem absorb (k : ℝ) (hk : 0 < k) (n : ℕ) :
    ((2*n+1 : ℕ) : ℝ) ≤ (2/(k/3)^3+1) * Real.exp (k * rt n) := by
  have hr := rt_nonneg n
  have hh : k/3 * rt n ≤ Real.exp (k/3 * rt n) :=
    (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)).trans (Real.add_one_le_exp _)
  have hc := pow_le_pow_left₀ (by positivity) hh 3
  rw [mul_pow,rt_pow,← Real.exp_nat_mul,show ((3:ℕ):ℝ) * (k / 3 * rt n) = k * rt n by
    push_cast; ring] at hc
  rw [add_mul,one_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  refine add_le_add ?_ (Real.one_le_exp_iff.mpr (by positivity))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [hc]

/-- Every finitely supported directed walk of exponential volume growth
has a uniform stretched exponential upper bound on its transition probabilities. -/
theorem stretched_exponential (hw : ∀ s ∈ μ.S, 0 < μ.w s) (hg : ExpGrowth μ.S) :
    ∃ B k : ℝ, 0 < B ∧ 0 < k ∧ ∀ (n : ℕ) (x y : G),
      kernel μ n x y ≤ B * Real.exp (-k * ((n:ℝ)^(1/3:ℝ))) := by
  obtain ⟨A,k,hA,hk,he⟩ := energy_exp μ hw hg
  refine ⟨(2/(k/3)^3+1)*Real.sqrt A,k, by positivity,hk, fun n x y => ?_⟩
  have hs : Real.sqrt (energy μ (2*n)) ≤ Real.sqrt A * Real.exp (-(2*k) * rt n) := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow, Real.sq_sqrt hA.le, ← Real.exp_nat_mul]
    refine ⟨by positivity, (he (2*n)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA.le)⟩
    push_cast
    have hh := mul_le_mul_of_nonpos_left (rt_mono (show n ≤ 2*n by omega))
      (show -(4*k) ≤ 0 by linarith)
    linarith only [hh]
  refine (atomic_bound μ n x y).trans ((mul_le_mul (absorb k hk n) hs
    (Real.sqrt_nonneg _) (by positivity)).trans ?_)
  rw [mul_mul_mul_comm, ← Real.exp_add, show k * rt n + -(2*k)*rt n = -k * rt n by ring]
  simp only [one_div,rt,le_refl]

/-- The volume condition for the Green series follows in particular
from exponential volume growth. -/
theorem ExpGrowth.fast {S : Finset G} (h : ExpGrowth S) : FastGrowth S := by
  obtain ⟨c,d,hc,hd,hvol⟩ := h
  intro b hb
  let m := ⌈b⌉₊
  have hm : b ≤ (m : ℝ) := Nat.le_ceil b
  have hm0 : 0 < (m : ℝ) := hb.trans_le hm
  let k := d / m
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨c * k^m, by positivity, fun R => ?_⟩
  have hh : (R:ℝ)^b ≤ (R:ℝ)^m := by
    by_cases hr : R = 0
    · simp [hr, Real.zero_rpow hb.ne',show m ≠ 0 from (Nat.ceil_pos.mpr hb).ne']
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr) hm
  have aux : k * R ≤ Real.exp (k * R) :=
    (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)).trans (Real.add_one_le_exp _)
  have hc' := pow_le_pow_left₀ (by positivity) aux m
  rw [mul_pow,← Real.exp_nat_mul,← mul_assoc, show (m:ℝ) * k = d by
    exact mul_div_cancel₀ _ hm0.ne'] at hc'
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ k^m)).trans hc') hc.le).trans (hvol R)

end GroupBetti.MW.HeatTransfer
