-- group-betti/GroupBetti/VisibleStretch.lean
import GroupBetti.VisibleRate
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Stretched exponential tilts and summable budgets -/
namespace GroupBetti.MW.Visible
open Finset Filter Real
noncomputable section

private theorem stretched_sum {θ t : ℝ} (hθ : 0 < θ) (ht : 0 < t) :
    Summable (fun i : ℕ => ((i:ℝ)+1) * exp (-t * (i:ℝ)^θ)) := by
  apply Summable.of_norm_bounded_eventually
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ))).mul_left 2)
  rw [Nat.cofinite_eq_atTop]
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3/θ) t ht).comp
    ((tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop)
  filter_upwards [h.eventually_le_const zero_lt_one, eventually_ge_atTop (1:ℕ)] with i hi hi'
  have hone : (1:ℝ) ≤ i := by exact_mod_cast hi'
  have hp : (0:ℝ) < i := by linarith
  change ((i:ℝ)^θ)^(3/θ) * exp (-t * (i:ℝ)^θ) ≤ 1 at hi
  rw [← rpow_mul hp.le, mul_div_cancel₀ _ hθ.ne', show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,
    rpow_natCast] at hi
  rw [Real.norm_of_nonneg (by positivity), mul_one_div, le_div_iff₀ (by positivity)]
  calc
    _ ≤ (2*i) * exp (-t * (i:ℝ)^θ) * (i:ℝ)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
        (exp_pos _).le) (sq_nonneg _)
    _ ≤ _ := by linarith

private theorem small_tail (m : ℕ) {g : ℕ → ℝ} {a : ℝ}
    (hg : ∀ i, 0 ≤ g i) (hs : Summable g) (ha : 0 < a) :
    ∃ k : ℕ, 0 < k ∧ m ≤ k ∧ ∀ n : ℕ, ∑ i ∈ Ico k n, g i ≤ a := by
  obtain ⟨k,hk,h⟩ := ((eventually_ge_atTop (m+1)).and
    (hs.hasSum.tendsto_sum_nat.eventually_const_le
      (show (∑' i, g i) - a < ∑' i, g i by linarith))).exists
  refine ⟨k,by omega,by omega,fun n => ?_⟩
  by_cases hn : k ≤ n
  · rw [sum_Ico_eq_sub _ hn]
    exact sub_le_comm.mp (by linarith [hs.sum_le_tsum (range n) (fun i _ => hg i)])
  · have hh : Ico k n = ∅ := by ext; simp; omega
    rw [hh, sum_empty]
    exact ha.le

private theorem tilt_dom {t θ : ℝ} (ht : 0 < t) (hθ1 : θ ≤ 1)
    {i n : ℕ} (hi : 0 < i) (hin : i < n) :
    t/2 * (n:ℝ)^(θ-1) * ((i+1:ℕ):ℝ) ≤ t * (i:ℝ)^θ := by
  have hone : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hp : (0:ℝ) < i := by linarith
  have h := rpow_le_rpow_of_nonpos hp (show (i:ℝ) ≤ n by exact_mod_cast hin.le)
      (sub_nonpos.mpr hθ1)
  push_cast
  calc
    _ ≤ t/2 * (i:ℝ)^(θ-1) * (2*i) := mul_le_mul
      (mul_le_mul_of_nonneg_left h (by positivity)) (by linarith) (by positivity) (by positivity)
    _ = _ := by rw [Real.rpow_sub_one hp.ne']; field_simp


private theorem stretch_gain {p D t θ : ℝ} (hD : 0 ≤ D)
    (ht : 0 < t) (hθ1 : θ ≤ 1) {k : ℕ} (hk : 0 < k)
    (hsmall : ∀ n : ℕ, ∑ i ∈ Ico k n, D * (((i:ℝ)+1) * exp (-t * (i:ℝ)^θ)) ≤ p/16)
    (n : ℕ) :
    gain (Ioc k n) (fun l => D * exp (-t * ((l-1:ℕ):ℝ)^θ)^2)
      (t/2 * (n:ℝ)^(θ-1)) ≤ (t/2 * (n:ℝ)^(θ-1)) * p / 16 := by
  let s := t/2 * (n:ℝ)^(θ-1)
  have hs : 0 ≤ s := by unfold s; positivity
  have key : Ioc k n = (Ico k n).image (fun i : ℕ => i+1) := by
    ext l
    simp only [mem_Ioc, mem_image, mem_Ico]
    constructor
    · intro h; exact ⟨l-1, by omega, by omega⟩
    · rintro ⟨i,hi,hl⟩; omega
  refine le_trans (gain_le hs (fun l _ => by positivity) (fun l => t * ((l-1:ℕ):ℝ)^θ) ?_) ?_
  · intro l hl
    have := mem_Ioc.mp hl
    have h := tilt_dom ht hθ1 (show 0 < l-1 by omega) (by omega : l-1 < n)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ l)] at h
  · rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (hsmall n)) hs
    rw [key, sum_image (fun x _ y _ heq => Nat.succ.inj heq)]
    apply sum_le_sum
    intro i _
    simp only [Nat.succ_sub_one, Nat.cast_succ]
    have h := show exp (-t * (i:ℝ)^θ) * exp (t * (i:ℝ)^θ) = 1 by
      rw [← exp_add,neg_mul,neg_add_cancel,exp_zero]
    exact le_of_eq (by
      calc
        _ = (D * (((i:ℝ)+1) * exp (-t * (i:ℝ)^θ))) *
            (exp (-t * (i:ℝ)^θ) * exp (t * (i:ℝ)^θ)) := by ring
        _ = _ := by rw [h,mul_one])

/-- All horizons, a single testing length and a single allocation of
the correction budget. Only the tilt changes with the horizon. -/
theorem stretched_parameters_from (m : ℕ) {a C A c θ : ℝ} {r : ℕ → ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hA : 0 ≤ A) (hc : 0 < c) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hr : ∀ i, r i ≤ A * exp (-c * (i:ℝ)^θ)) :
    ∃ k δ L p s e d, 0 < δ ∧ 0 < p ∧ 0 < s ∧ m ≤ k ∧
      ∀ n : ℕ, Parameters n k a (fun i => C * r i) δ L p (s * (n:ℝ)^(θ-1)) e d := by
  let t := min (c/4) 1
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t ≤ 1 := min_le_right _ _
  have ht4 : 4*t ≤ c := by linarith [show t ≤ c/4 from min_le_left _ _]
  let q := fun i : ℕ => exp (-t * (i:ℝ)^θ)
  have hq (i) : 0 < q i := exp_pos _
  have hq1 (i) : q i ≤ 1 := exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity))
  have hs := stretched_sum hθ ht
  have hsum : Summable q := Summable.of_nonneg_of_le (fun i => (hq i).le)
    (fun i => le_mul_of_one_le_left (hq i).le (by simp)) hs
  have htotal := hsum.tsum_pos (fun i => (hq i).le) 0 (hq 0)
  have hb (i : ℕ) : C * r i ≤ C*A*(q i)^4 := by
    refine le_trans (mul_le_mul_of_nonneg_left (hr i) hC) ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC hA)
    dsimp only [q]
    rw [← exp_nat_mul, exp_le_exp]
    push_cast
    linarith [mul_le_mul_of_nonneg_right ht4 (show 0 ≤ (i:ℝ)^θ by positivity)]
  obtain ⟨δ,L,p,hδ,hL,hp,hlow⟩ := choose_lower ha
    (show 0 ≤ C*A*(∑' i, q i) by positivity)
  let ε := δ / (∑' i, q i)
  let D := C*A / ε^2
  have hε : 0 < ε := by unfold ε; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  obtain ⟨k,hk,hm,hsmall⟩ := small_tail m (fun i => by positivity)
    (hs.mul_left D) (show 0 < p/16 by positivity)
  refine ⟨k,δ,L,p,t/2,(fun l => ε * q (l-1)),(fun l => D * (q (l-1))^2),
    hδ,hp,by positivity,hm,?_⟩
  intro n
  refine ⟨hk,hδ.le,hL,hp.le,?_,by positivity,?_,?_,?_,?_,?_,
    stretch_gain hD ht hθ1 hk hsmall n⟩
  · refine le_trans (add_le_add le_rfl ?_) hlow
    have hg := hsum.sum_le_tsum (range k) (fun i _ => (hq i).le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (mul_nonneg hC hA))
    rw [mul_sum]
    exact sum_le_sum fun i _ => (hb i).trans (mul_le_mul_of_nonneg_left
      (pow_le_of_le_one (hq i).le (hq1 i) (by decide)) (mul_nonneg hC hA))
  · by_cases hn : n = 0
    · by_cases he : θ = 1
      · simp [hn,he]; linarith
      · simp [hn, Real.zero_rpow (sub_ne_zero.mpr he)]
    · have h1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
      exact (mul_le_of_le_one_right (by positivity)
        (rpow_le_one_of_one_le_of_nonpos h1 (sub_nonpos.mpr hθ1))).trans (by linarith)
  · intro l _; exact mul_pos hε (hq _)
  · intro m _ _
    simp only [Nat.add_sub_cancel]
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ (fun i _ => (hq i).le)) hε.le).trans
      (le_of_eq (div_mul_cancel₀ _ htotal.ne'))
  · intro l _; exact mul_nonneg hD (sq_nonneg _)
  · intro l _
    refine (hb _).trans (le_of_eq ?_)
    rw [mul_pow, mul_mul_mul_comm, show ε^2 * D = C*A from mul_div_cancel₀ _ (by positivity)]
    ring

theorem stretched_parameters {a C A c θ : ℝ} {r : ℕ → ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hA : 0 ≤ A) (hc : 0 < c) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hr : ∀ i, r i ≤ A * exp (-c * (i:ℝ)^θ)) :
    ∃ k δ L p s e d, 0 < δ ∧ 0 < p ∧ 0 < s ∧
      ∀ n : ℕ, Parameters n k a (fun i => C * r i) δ L p (s * (n:ℝ)^(θ-1)) e d := by
  obtain ⟨k,δ,L,p,s,e,d,hδ,hp,hs,_,h⟩ := stretched_parameters_from 0 ha hC hA hc hθ hθ1 hr
  exact ⟨k,δ,L,p,s,e,d,hδ,hp,hs,h⟩

end
end GroupBetti.MW.Visible
