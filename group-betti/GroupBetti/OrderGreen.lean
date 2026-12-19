-- group-betti/GroupBetti/OrderGreen.lean
import GroupBetti.OrderBlocks

/-! # A positive series argument for the retained atom rate
For the lower bound on the original exponent, sum the binary recursion
at fixed conjugation input and output. This avoids interchanging a
supremum with a sum of the probabilities for different block counts. -/
namespace GroupBetti.MW.Order
open Finset Real Overlap Filter
open scoped Classical
noncomputable section

private theorem series {P : ℕ → ℕ → ℝ} {a s q D : ℝ} (ha : 0 ≤ a)
    (has : a < s) (ha' : a < 1) (hq : 0 ≤ q) (hqs : q < s)
    (hp : ∀ j n, 0 ≤ P j n) (hb : ∀ j n, P j n ≤ D*q^n)
    (he : ∀ j n, P j (n+1) = a*P j n + (1-a)*P (j+1) n) (j : ℕ) :
    P j 0 ≤ D * (1-q/s)⁻¹ * ((s-a)/(1-a))^j := by
  let v (k n : ℕ) := (s⁻¹)^n * P k n
  let T (k : ℕ) := ∑' n, v k n
  have hs : 0 < s := ha.trans_lt has
  have ht : 0 ≤ q/s := by positivity
  have ht' : q/s < 1 := (div_lt_one hs).mpr hqs
  have hsum := (summable_geometric_of_lt_one ht ht').mul_left D
  have hn (k n : ℕ) : 0 ≤ v k n := mul_nonneg (by positivity) (hp k n)
  have hc (k n : ℕ) : v k n ≤ D * (q/s)^n := by
    unfold v
    rw [div_eq_mul_inv,mul_pow,←mul_assoc,mul_comm (D * q^n)]
    exact mul_le_mul_of_nonneg_left (hb k n) (by positivity)
  have hm (k : ℕ) : Summable (v k) := Summable.of_nonneg_of_le (hn k) (hc k) hsum
  have hi (k : ℕ) : T (k+1) ≤ T k * ((s-a)/(1-a)) := by
    have hr (i : ℕ) :
        v k (i+1) = (a/s) * v k i + ((1-a)/s) * v (k+1) i := by
      unfold v
      rw [he,pow_succ]
      simp only [div_eq_mul_inv]
      ring
    have h : T k = P k 0 + (a/s) * T k + ((1-a)/s) * T (k+1) := by
      apply Eq.trans (hm k).tsum_eq_zero_add
      simp_rw [hr]
      rw [((hm k).mul_left (a/s)).tsum_add ((hm (k+1)).mul_left ((1-a)/s)),
        tsum_mul_left,tsum_mul_left,←add_assoc]
      simp [v,T]
    have h' : (1-a)*T (k+1) ≤ T k * (s-a) := by
      field_simp at h
      nlinarith [mul_nonneg hs.le (hp k 0)]
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
    exact h'
  have hu (k : ℕ) : T k ≤ D * (1-q/s)⁻¹ * ((s-a)/(1-a))^k := by
    induction k with
    | zero =>
      have h := (hm 0).tsum_le_tsum (hc 0) hsum
      rw [tsum_mul_left,tsum_geometric_of_lt_one ht ht'] at h
      simpa only [pow_zero,mul_one] using h
    | succ k ih =>
      rw [pow_succ,←mul_assoc]
      exact (hi k).trans (mul_le_mul_of_nonneg_right ih (by positivity))
  apply le_trans _ (hu j)
  have h := (hm j).sum_le_tsum {0} (fun n _ => hn j n)
  simpa only [sum_singleton,v,pow_zero,one_mul,T] using h

variable {G Ω Ξ : Type*} [Group G] [Fintype Ω] [Fintype Ξ]
    {μ : Law Ω} {ν : Law Ξ} {X : Ω → G} {Y : Ξ → G}
    {d : ℕ} {a r C v w : ℝ}

def Geometric (μ : Law Ω) (X : Ω → G) (D r : ℝ) :=
  ∀ n : ℕ, Atoms (μ.iid (Fin n)) (endpt X n) (D * r^n)

theorem Deleted.estimate (h : Deleted μ X ν Y d a) (ha : 0 ≤ a) (ha' : a < 1)
    (hr : 0 < r) (hX : Geometric μ X C r) {s : ℝ} (hs : a < s) (hq : r^d < s) :
    Geometric ν Y (C * (1-r^d/s)⁻¹) ((s-a)/(1-a)) := by
  intro j u z hu
  let F : G → ℝ := mark (fun x => x*u*x⁻¹ = z)
  let P (k n : ℕ) := mixed μ X ν Y k (d*n) F
  have hp (k n : ℕ) : 0 ≤ P k n := by
    unfold P mixed
    rw [← avg_const ν Y k 0]
    apply avg_mono
    intro x
    rw [← avg_const μ X (d*n) 0]
    apply avg_mono
    intro y
    unfold F mark
    split <;> norm_num
  have hb (k n : ℕ) : P k n ≤ C*(r^d)^n := by
    unfold P mixed
    rw [← pow_mul,←avg_const ν Y k (C * r^(d*n))]
    apply avg_mono
    intro y
    change avg μ X (d*n) (mark (fun x => y*x*u*(y*x)⁻¹ = z)) ≤ C*r^(d*n)
    rw [avg_mark]
    apply le_trans ((μ.iid _).mono ?_) (hX (d*n) u (y⁻¹*z*y) hu)
    intro ω e
    rw [←e]
    group
  have he (k n : ℕ) : P k (n+1) = a*P k n + (1-a)*P (k+1) n := by
    unfold P
    rw [show d*(n+1) = d+d*n by ring,h.recursion]
  have hh := series ha hs ha' (by positivity) hq hp hb he j
  have hm : P j 0 = avg ν Y j F := by simp [P,mixed,avg_zero]
  rw [hm, avg_mark] at hh
  exact hh

variable [Nontrivial G]

theorem kappa_unit (μ : Law Ω) (X : Ω → G) : kappa μ X ≤ 1 :=
  limsup_le_of_le
    ((isBoundedUnder_of_eventually_ge (a:=0) (u:=root μ X) (f:=atTop)
      (Eventually.of_forall fun i => rpow_nonneg (maximum_nonneg μ X i) _)).isCoboundedUnder_le)
    (Eventually.of_forall fun i =>
      rpow_le_one (maximum_nonneg μ X i) (maximum_le μ X i) (by positivity))

theorem geometric_of_kappa (h : kappa μ X < r) (hr : r < 1) :
    ∃ B, 0 < B ∧ Geometric μ X B r := by
  have hr' := (kappa_pos μ X).trans h
  obtain ⟨B,hB,hb⟩ := expAtoms_of_kappa (neg_pos.mpr (log_neg hr' hr))
    (show kappa μ X < exp (- -log r) by rwa [neg_neg,exp_log hr'])
  refine ⟨B,hB,fun n => ?_⟩
  have hh := hb n
  rwa [neg_neg,mul_comm (log r),exp_nat_mul,exp_log hr'] at hh

theorem Geometric.le (hg : Geometric μ X C r) (hC : 0 < C) (hr : 0 < r) :
    kappa μ X ≤ r := by
  have ha : ExpAtoms μ X C (-log r) := by
    intro n
    rw [neg_neg,mul_comm (log r),exp_nat_mul,exp_log hr]
    exact hg n
  simpa only [neg_neg,exp_log hr] using kappa_le hC ha

end
end GroupBetti.MW.Order
