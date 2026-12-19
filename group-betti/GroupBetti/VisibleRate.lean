-- group-betti/GroupBetti/VisibleRate.lean
import GroupBetti.VisibleProcess
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Explicit uniform parameter choices for exponential atom bounds
An exponential allocation of the correction budget avoids the need for
polynomial-times-geometric series estimates. -/
namespace GroupBetti.MW.Visible
open Finset Real
open scoped Classical
noncomputable section

private theorem geom_budget {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    {k m : ℕ} (hm : k ≤ m) :
    ∑ i ∈ Ico k m, q^i ≤ q^k / (1-q) := by
  apply (le_div_iff₀ (by linarith : 0 < 1-q)).mpr
  rw [sum_mul]
  calc
    _ = -∑ i ∈ Ico k m, (q^(i+1)-q^i) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by rw [pow_succ]; ring
    _ = q^k - q^m := by rw [sum_Ico_sub (fun i => q^i) hm]; ring
    _ ≤ _ := sub_le_self _ (pow_nonneg hq _)

theorem choose_lower {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B) :
    ∃ δ L p : ℝ, 0 < δ ∧ 0 < L ∧ 0 < p ∧ L^2 * p + 4*δ*L + B ≤ L*a := by
  let L := 1 + (2*B)/a
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨p,hp,hpl⟩ := exists_pos_mul_lt (show 0 < L*a/4 by positivity) (L^2)
  refine ⟨a/16,L,p,by positivity,hL,hp,?_⟩
  have heq : L * a = a + 2 * B := by rw [show L = 1 + (2*B)/a from rfl, add_mul,
      one_mul, div_mul_cancel₀ _ ha.ne']
  linarith

private theorem choose_tail {q C ε : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hC : 0 ≤ C) (hε : 0 < ε) : ∃ k : ℕ, 0 < k ∧ C * (q^k / (1-q)) ≤ ε := by
  obtain ⟨u,hu,hu'⟩ := exists_pos_mul_lt hε (C / (1-q))
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hu hq1
  refine ⟨k+1, by omega, ?_⟩
  have ht := (pow_le_pow_of_le_one hq.le hq1.le (Nat.le_succ k)).trans hk.le
  calc
    _ = C / (1-q) * q^(k+1) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left ht (div_nonneg hC (by linarith))).trans hu'.le

private theorem exp_cancel (s : ℝ) (i : ℕ) :
    exp (s * ((i+1 : ℕ):ℝ)) * (exp (-s))^(2*i) = exp s * (exp (-s))^i := by
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add]
  push_cast
  ring_nf

private theorem geom_gain {D s : ℝ} (hD : 0 ≤ D) (hs : 0 < s) {k n : ℕ} :
    gain (Ioc k n) (fun l => D * (exp (-s))^(2*(l-1))) s ≤
      D * exp s * ((exp (-s))^k / (1-exp (-s))) := by
  have hq := exp_pos (-s)
  have hq1 : exp (-s) < 1 := exp_lt_one_iff.mpr (by linarith)
  have hn : 0 < 1 - exp (-s) := by linarith
  by_cases hkn : k ≤ n
  · have key : Ioc k n = (Ico k n).image (fun i : ℕ => i+1) := by
      ext l
      simp only [mem_Ioc, mem_image, mem_Ico]
      constructor
      · intro h; exact ⟨l-1, by omega, by omega⟩
      · rintro ⟨i,hi,hl⟩; omega
    unfold gain
    rw [key, sum_image (fun x _ y _ heq => Nat.succ.inj heq)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (geom_budget hq.le hq1 hkn)
      (mul_nonneg hD (exp_pos s).le))
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    simp only [Nat.succ_sub_one]
    calc
      _ ≤ exp (s * ((i+1 : ℕ):ℝ)) * (D * exp (-s)^(2*i)) :=
        mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity)
      _ = _ := by rw [mul_left_comm, exp_cancel, mul_assoc]
  · have hz : Ioc k n = ∅ := by ext; simp; omega
    rw [gain,hz,sum_empty]
    positivity

/-- Uniform in the horizon. For any positive first absolute moment and
exponentially decaying second moment envelope C*r, all of the scalar
inequalities of the main probability theorem are simultaneously feasible. -/
theorem exp_parameters {a C A c : ℝ} {r : ℕ → ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hA : 0 ≤ A) (hc : 0 < c) (hr : ∀ i, r i ≤ A * exp (-c * i)) :
    ∃ k δ L p s e d, 0 < δ ∧ 0 < p ∧ 0 < s ∧
      ∀ n, Parameters n k a (fun i => C * r i) δ L p s e d := by
  let s := min (c/4) 1
  have hs : 0 < s := by unfold s; positivity
  have hs1 : s ≤ 1 := min_le_right _ _
  have hs4 : 4*s ≤ c := by linarith [show s ≤ c/4 from min_le_left _ _]
  let q := exp (-s)
  have hq : 0 < q := exp_pos _
  have hq1 : q < 1 := exp_lt_one_iff.mpr (by linarith)
  have hden : 0 < 1-q := by linarith
  have hbound (i : ℕ) : C * r i ≤ (C*A)*q^(4*i) := by
    refine le_trans (mul_le_mul_of_nonneg_left (hr i) hC) ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC hA)
    dsimp only [q]
    rw [← exp_nat_mul, exp_le_exp]
    push_cast
    linarith [mul_le_mul_of_nonneg_right hs4 (Nat.cast_nonneg (α := ℝ) i)]
  obtain ⟨δ,L,p,hδ,hL,hp,hlow⟩ := choose_lower ha
    (show 0 ≤ C*A/(1-q) by positivity)
  let ε := δ * (1-q)
  let D := C*A / ε^2
  have hε : 0 < ε := mul_pos hδ hden
  have hD : 0 ≤ D := by unfold D; positivity
  obtain ⟨k,hk,htail⟩ := choose_tail hq hq1 (mul_nonneg hD (exp_pos s).le)
    (show 0 < s*p/16 by positivity)
  refine ⟨k,δ,L,p,s,(fun l => ε * q^(l-1)),(fun l => D * q^(2*(l-1))),hδ,hp,hs,?_⟩
  intro n
  refine ⟨hk,hδ.le,hL,hp.le,?_,hs.le,hs1,?_,?_,?_,?_,(geom_gain hD hs).trans htail⟩
  · refine le_trans (add_le_add le_rfl ?_) hlow
    have hg := geom_budget hq.le hq1 (Nat.zero_le k)
    rw [pow_zero, Nat.Ico_zero_eq_range] at hg
    calc
      _ ≤ ∑ i ∈ range k, (C*A)*q^i := sum_le_sum fun i _ =>
        (hbound i).trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.le hq1.le
          (by omega)) (mul_nonneg hC hA))
      _ = _ := by rw [← mul_sum]
      _ ≤ _ := by
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hg (mul_nonneg hC hA)
  · intro l _; exact mul_pos hε (pow_pos hq _)
  · intro m hkm _
    simp only [Nat.add_sub_cancel]
    rw [← mul_sum]
    have hg := (geom_budget hq.le hq1 hkm).trans
      (div_le_div_of_nonneg_right (pow_le_one₀ hq.le hq1.le) hden.le)
    exact (mul_le_mul_of_nonneg_left hg hε.le).trans (le_of_eq (by
      unfold ε; rw [mul_assoc, mul_div_cancel₀ _ hden.ne',mul_one]))
  · intro l _; exact mul_nonneg hD (pow_nonneg hq.le _)
  · intro l _
    refine (hbound _).trans (le_of_eq ?_)
    rw [mul_pow, ← mul_mul_mul_comm, show ε^2 * D = C*A from mul_div_cancel₀ _ (by positivity)]
    rw [← pow_mul, ← pow_add]
    congr 2
    omega

end
end GroupBetti.MW.Visible
