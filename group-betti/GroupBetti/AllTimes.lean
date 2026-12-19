-- group-betti/GroupBetti/AllTimes.lean
import GroupBetti.Statements
import GroupBetti.LpGlobal

/-! # The finite-dictionary estimate, including every initial time
The same constant bounds the leading factor and the exponent of the polynomial.
This file uses a genuine finite-support word metric bound for every coefficient.
-/
noncomputable section
namespace MW
open Burnside Finset Overlap Filter Real
open scoped ENNReal Classical
variable {G Ω : Type*} [Group G] [Fintype Ω] {μ : Law Ω} {step : Ω → G}
    {len : G → ℕ} {θ : ℝ} {p : ℝ≥0∞}

def DictionaryBound (μ : Law Ω) (step : Ω → G) (θ : ℝ) :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (n k M T : ℕ) (A : Finset G),
    (A : Set G) ⊆ wordBall step T →
    walkRisk μ step n (Fin k) A M ≤
      C * ((2+n+k+M+A.card+T : ℕ) : ℝ)^C * exp (-(c*(n:ℝ)^θ))

theorem PolynomialRisk.all_times (h : PolynomialRisk μ step len θ) (ht : 0 ≤ θ)
    (hl : Length len) (hs : ∀ a, len (step a) ≤ 1) : DictionaryBound μ step θ := by
  obtain ⟨C,c,d,hC,hc,h⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp h

  let L := C + d + exp (c * (N:ℝ)^θ)
  have he := exp_pos (c * (N:ℝ)^θ)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L,c,hL,hc,fun n k M T A ha => ?_⟩
  let B : ℝ := ((2+n+k+M+A.card+T : ℕ) : ℝ)
  have hB : 1 ≤ B := by unfold B; exact_mod_cast (show 1 ≤ 2+n+k+M+A.card+T by omega)
  by_cases hn : N ≤ n
  · have hh := hN n hn k M T A (fun x hx => hl.on_ball hs T (ha hx))
    refine hh.trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
    rw [← Real.rpow_natCast]
    exact mul_le_mul (by unfold L; linarith [(Nat.cast_nonneg (α:=ℝ) d)])
      (Real.rpow_le_rpow_of_exponent_le hB (by unfold L; linarith))
      (Real.rpow_nonneg (by positivity) _) hL.le
  · refine (probability_le_one _ _).trans ?_
    have hle : exp (c*(n:ℝ)^θ) ≤ L := by
      refine le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (le_of_not_ge hn)) ht) hc.le)) ?_
      unfold L
      linarith [(Nat.cast_nonneg (α:=ℝ) d)]
    rw [Real.exp_neg,← div_eq_mul_inv, le_div_iff₀ (exp_pos _),one_mul]
    exact hle.trans (le_mul_of_one_le_right hL.le (Real.one_le_rpow hB hL.le))


def UniformResult (μ : Law Ω) (step : Ω → G) (θ : ℝ) :=
  (FC.centre G : Set G).Finite ∧ (∀ x : FC.Q G, x ≠ 1 → (FC.orbit x).Infinite) ∧
  DictionaryBound μ (FC.proj G ∘ step) θ

theorem LpConclusion.uniform (h : LpConclusion μ step θ) (ht : 0 ≤ θ) :
    UniformResult μ step θ := by
  obtain ⟨hf,hi,_,_,hl,hs,_,hr⟩ := h
  exact ⟨hf,hi,hr.all_times ht hl hs⟩

variable [DecidableEq G] [Fact (1 ≤ p)]
open HeatTransfer (FastGrowth symmetric)

theorem all_times_lp (hp : 1 < p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hg : Generates μ step) (hw : ∀ a : Ω, 0 < μ.w a) : UniformResult μ step (1/3) :=
  (theorem_two ((hasLpClass_iff hp.le).mpr hne) hp hg hw).uniform (by norm_num)


theorem all_times_growth (hp : 1 ≤ p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hg : Generates μ step) (hw : ∀ a : Ω, 0 < μ.w a)
    (hv : FastGrowth (HeatTransfer.push μ step).S) : UniformResult μ step (1/3) :=
  (theorem_two_growth ((hasLpClass_iff hp).mpr hne) hp hg hw hv).uniform (by norm_num)

theorem all_times_expansion (hp : 1 ≤ p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hg : Generates μ step) (hw : ∀ a : Ω, 0 < μ.w a)
    (he : Burnside.Expands (symmetric (HeatTransfer.push μ step))) : UniformResult μ step 1 :=
  (theorem_two_expansion ((hasLpClass_iff hp).mpr hne) hp hg hw he).uniform zero_le_one

end MW
