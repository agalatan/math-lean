-- group-betti/GroupBetti/GrowthRatio.lean
import GroupBetti.HeatTransferExponential

/-! # Controlled volume increments when fast growth fails -/
namespace GroupBetti.MW.HeatTransfer
open Finset
open scoped Pointwise

private theorem adjacent_pow {x : ℝ} (hx : 1 ≤ x) (d : ℕ) :
    x * (x+1)^d ≤ (x+3^d) * x^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h : (1:ℝ) ≤ 3^d := one_le_pow₀ (by norm_num)
    have hx' : 0 ≤ x := by linarith
    have hu : (x+3^d)*(x+1) ≤ (x+3^(d+1))*x := by
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right h hx',mul_le_mul_of_nonneg_left hx
        (show (0:ℝ) ≤ 3^d by positivity)]
    calc
      _ = x*(x+1)^d * (x+1) := by rw [pow_succ,mul_assoc]
      _ ≤ ((x+3^d)*x^d)*(x+1) := mul_le_mul_of_nonneg_right ih (by positivity)
      _ = (x+3^d)*(x+1)*x^d := by ring
      _ ≤ (x+3^(d+1))*x*x^d := mul_le_mul_of_nonneg_right hu (by positivity)
      _ = _ := by rw [pow_succ' x,mul_assoc]

private theorem ratio_lower (v : ℕ → ℝ) (hv : ∀ n, 1 ≤ v n) (d N : ℕ)
    (h : ∀ n : ℕ, N ≤ n → (3:ℝ)^d * v n < ((n:ℝ)+1)*(v (n+1)-v n)) :
    ∀ n : ℕ, (((N:ℝ)+1)^d)⁻¹ * ((n:ℝ)+1)^d ≤ v n := by
  let c := (((N:ℝ)+1)^d)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hsmall (n : ℕ) (hn : n ≤ N) : c*((n:ℝ)+1)^d ≤ v n := by
    refine le_trans ?_ (hv n)
    unfold c
    rw [inv_mul_le_iff₀ (by positivity),mul_one]
    gcongr
  intro n
  induction n with
  | zero => exact hsmall _ (Nat.zero_le _)
  | succ n ih =>
    by_cases hn : n+1 ≤ N
    · exact hsmall _ hn
    let x := (n:ℝ)+1
    have hx : 1 ≤ x := by unfold x; simp
    have hx' : 0 < x := by linarith
    rw [Nat.cast_succ]
    change c*(x+1)^d ≤ _
    apply le_of_mul_le_mul_left _ hx'
    calc
      _ = c*(x*(x+1)^d) := by ring
      _ ≤ c*((x+3^d)*x^d) := mul_le_mul_of_nonneg_left (adjacent_pow hx d) hc.le
      _ = (x+3^d)*(c*x^d) := by ring
      _ ≤ (x+3^d)*v n := mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ _ := by unfold x; linarith [h n (by omega)]

theorem controlled_ratio {G : Type*} [Group G] [DecidableEq G] {S : Finset G}
    (h1 : (1:G) ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (h : ¬ FastGrowth S) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      ((n:ℝ)+1) * (((S^(n+1)).card:ℝ) - ((S^n).card:ℝ)) ≤ C * ((S^n).card:ℝ) := by
  by_contra! hbad
  apply h
  intro b hb
  let d := ⌈b⌉₊
  obtain ⟨N,hN⟩ := hbad (3^d) (by positivity)
  have he : S ∪ S⁻¹ = S := by
    apply union_eq_left.mpr
    intro x hx
    simpa using hsym x⁻¹ (by simpa using hx)
  have hv (n : ℕ) : (1:ℝ) ≤ (S^n).card := by
    have hh : (1:G) ∈ S^n := by simpa using (Finset.pow_mem_pow h1 : (1:G)^n ∈ S^n)
    exact_mod_cast (Finset.card_pos.mpr ⟨1,hh⟩ : 0 < (S^n).card)
  refine ⟨(((N:ℝ)+1)^d)⁻¹,by positivity,fun R => ?_⟩
  rw [he]
  refine le_trans ?_ (ratio_lower (fun n => ((S^n).card:ℝ)) hv d N hN R)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.rpow_natCast]
  exact (Real.rpow_le_rpow (by positivity) (show (R:ℝ) ≤ R + (1:ℝ) by simp) hb.le).trans
    (Real.rpow_le_rpow_of_exponent_le (by simp) (Nat.le_ceil b))

end GroupBetti.MW.HeatTransfer
