-- group-betti/GroupBetti/ShiftCorollary.lean
import GroupBetti.VisibleShift

/-! # Conjugation atoms from shifted visibility

Averaging the number of detected coordinates instead of taking their union
removes the factor n. Conditioning on the prefix also removes the number of
sensors from the bound.
-/
namespace GroupBetti.MW.Visible
open Finset Real Overlap
open scoped ENNReal Classical
noncomputable section

variable {G Ω : Type*} [Group G] [Fintype Ω]

/-- On event E, each successful test is forced to be a rare event. -/
theorem counted_tests {X : Type*} (P : PathMeasure X) {n : ℕ} (hn : 0 < n)
    (J : Finset ℕ) (hj : J.card ≤ n)
    (E : X → Prop) (F : ℕ → X → Prop) {ρ b R : ℝ} (hρ : 0 < ρ) (hr : 0 ≤ R)
    (hbad : P.prob (fun x => ((J.filter (fun j => F j x)).card : ℝ) < ρ * n) ≤ b)
    (htest : ∀ j ∈ J, P.prob (fun x => E x ∧ F j x) ≤ R) :
    P.prob E ≤ b + R/ρ := by
  let Bad := fun x => ((J.filter (fun j => F j x)).card : ℝ) < ρ * n
  let Good := fun x => E x ∧ ¬ Bad x
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum : (ρ * n) * P.prob Good ≤ (n : ℝ) * R := by
    have hu : ∀ x, (ρ * n) * ind (Good x) ≤ ∑ j ∈ J, ind (E x ∧ F j x) := by
      intro x
      by_cases hg : Good x
      · have hb : ¬ Bad x := hg.2
        have h : E x := hg.1
        rw [show ind (Good x) = 1 from ite_eq_left hg, mul_one]
        simp only [h, true_and]
        change _ ≤ count J F x
        rw [count_eq_card]
        exact le_of_not_gt hb
      · rw [show ind (Good x) = 0 from ite_eq_right hg, mul_zero]
        exact sum_nonneg (fun _ _ => ind_nonneg _)
    rw [PathMeasure.prob, ← avg_scale]
    refine (avg_mono P hu).trans ?_
    rw [avg_sum P J (fun j x => ind (E x ∧ F j x))]
    calc
      _ ≤ ∑ _j ∈ J, R := sum_le_sum htest
      _ = (J.card : ℝ) * R := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hr
  have hgood : P.prob Good ≤ R/ρ := by
    rw [le_div_iff₀ hρ]
    apply (mul_le_mul_iff_right₀ hn').mp
    linarith only [hsum]
  refine le_trans ?_ (add_le_add hbad hgood)
  change P.prob E ≤ P.prob Bad + P.prob Good
  rw [PathMeasure.prob, PathMeasure.prob, PathMeasure.prob, ← avg_add]
  apply avg_mono
  intro x
  by_cases he : E x <;> by_cases hb : Bad x <;> simp [Good, ind, he, hb]

variable (μ : Overlap.Law Ω) (step : Ω → G)

/-- A bound for one successful suffix test, uniform in its centre. -/
theorem suffix_test {n j : ℕ} (hj : j ≤ n) {R : ℝ} (hR : 0 ≤ R)
    (hatom : ∀ z, (μ.iid (Fin (n-j))).pr (fun ω => walk step ω (n-j) = z) ≤ R)
    (v : G → ℝ) {r C δ : ℝ} (hr : 0 < r) (hd : 0 < δ)
    (hv : ∀ F : Finset G, ∑ x ∈ F, |v x| ^ r ≤ C) (y : G → G) :
    (μ.iid (Fin n)).pr (fun ω => δ <
      |v ((seg (walk step ω) j n)⁻¹ * y (walk step ω j))|) ≤ R * C / δ^r := by
  apply μ.condition (inside n j n)
  intro ω
  let ν := μ.iid (Fin n)
  let W := fun η : Fin n → Ω => seg (walk step η) j n
  let z := y (walk step ω j)
  have he (η) : walk step (splice (inside n j n) ω η) j = walk step ω j :=
    prefix_same step (fun i hi => by simp [splice, inside, not_le.mpr hi])
  simp_rw [he, walk_in step hj]
  let A := univ.image W
  let f := fun u : G => |v (u⁻¹*z)|^r
  have hp (u) : 0 ≤ f u := rpow_nonneg (abs_nonneg _) _
  have hsum : ∑ u ∈ A, f u ≤ C := by
    have hi : Function.Injective (fun u : G => u⁻¹*z) :=
      fun _ _ he => inv_injective (mul_right_cancel he)
    have h := hv (A.image (fun u => u⁻¹*z))
    rw [sum_image hi.injOn] at h
    exact h
  have hu : expect ν (fun η => f (W η)) ≤ R * C := by
    rw [expect_image ν W f A (fun η => mem_image_of_mem W (mem_univ η))]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum hR)
    rw [mul_sum]
    apply sum_le_sum
    intro u _
    apply mul_le_mul_of_nonneg_right _ (hp u)
    unfold ν W
    rw [block_law μ step hj le_rfl (fun x => x = u)]
    exact hatom u
  rw [le_div_iff₀ (rpow_pos_of_pos hd _)]
  refine le_trans ?_ hu
  unfold Overlap.Law.pr expect
  rw [sum_mul]
  apply sum_le_sum
  intro η _
  split
  · next h => exact mul_le_mul_of_nonneg_left (rpow_le_rpow hd.le h.le hr.le) (ν.pos η)
  · rw [zero_mul]; exact mul_nonneg (ν.pos η) (hp _)

omit [Fintype Ω] in
theorem conjugation_discrepancy {B : G → G → ℝ} (hB : HeatTransfer.RegularCocycle B)
    {g z h : G} (he : g * h * g⁻¹ = z) (x : G) :
    difference z (B g) x - B z x = -B h (g⁻¹ * x) := by
  have hh : g * h = z * g := by rw [← he, inv_mul_cancel_right]
  have hc := hB g h x
  rw [hh, hB] at hc
  unfold difference
  linarith

/-- Finite-horizon form of the conjugation atom estimate. -/
theorem conjugation_bound {B : G → G → ℝ} (hB : HeatTransfer.RegularCocycle B)
    {n : ℕ} (hn : 0 < n) {h z : G} (y : G → G)
    {r ρ δ b R C : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hd : 0 < δ) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hatom : ∀ j ≤ n/2, ∀ u, (μ.iid (Fin (n-j))).pr (fun ω => walk step ω (n-j) = u) ≤ R)
    (hv : ∀ F : Finset G, ∑ x ∈ F, |B h x| ^ r ≤ C)
    (hbad : (μ.iid (Fin n)).pr (fun ω =>
      (((Icc 1 (n/2)).filter (fun j =>
        δ < |difference z (B (walk step ω n)) (sensor y z (walk step ω j)) -
          B z (sensor y z (walk step ω j))|)).card : ℝ) < ρ * n) ≤ b) :
    (μ.iid (Fin n)).pr (fun ω => walk step ω n * h * (walk step ω n)⁻¹ = z) ≤
      b + R * C / δ^r / ρ := by
  let F := fun j (ω : Fin n → Ω) =>
    δ < |difference z (B (walk step ω n)) (sensor y z (walk step ω j)) -
      B z (sensor y z (walk step ω j))|
  let E := fun ω : Fin n → Ω => walk step ω n * h * (walk step ω n)⁻¹ = z
  have hj : (Icc 1 (n/2)).card ≤ n := by rw [Nat.card_Icc]; omega
  rw [← onPaths_prob]
  refine counted_tests _ hn _ hj E F hρ (by positivity) (by rwa [onPaths_prob]) ?_
  intro j hj
  have hj' := (mem_Icc.mp hj).2
  rw [onPaths_prob]
  refine le_trans ?_ (suffix_test μ step (by omega : j ≤ n) hR (hatom j hj')
    (B h) hr hd hv (fun g => y (shiftArg z g)))
  apply Overlap.Law.mono
  intro ω hω
  obtain ⟨he,hf⟩ := hω
  unfold F at hf
  rw [conjugation_discrepancy hB he, abs_neg] at hf
  simpa only [seg, mul_inv_rev, inv_inv, sensor, mul_assoc] using hf

/-- Corollary 7. Both constants are independent of the conjugating target
and the starting element. The factor involving the initial element only
uses its cocycle energy. -/
theorem conjugation_atoms (B : G → G → ℝ) (hB : HeatTransfer.RegularCocycle B)
    {θ A c : ℝ} (hshift : Shifted μ step B θ) (hθ : 0 < θ) (hA : 0 ≤ A) (hc : 0 < c)
    (hatom : ∀ i z, (μ.iid (Fin i)).pr (fun ω => walk step ω i = z) ≤
      A * exp (-c * (i:ℝ)^θ))
    (len : G → ℕ) {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    (hcontrol : ∀ h (F : Finset G), (∑ x ∈ F, |B h x| ^ r) ≤ (L * len h)^r) :
    ∃ K b : ℝ, 0 < K ∧ 0 < b ∧ ∀ (n : ℕ) (h z : G), h ≠ 1 →
      (μ.iid (Fin n)).pr (fun ω => walk step ω n * h * (walk step ω n)⁻¹ = z) ≤
        K * (1+(len h:ℝ))^r * exp (-b * (n:ℝ)^θ) := by
  obtain ⟨_, y, δ, ρ, b, K, _, hd, hρ, hb, hK, hs⟩ := hshift
  let β := min b (c * (1/2:ℝ)^θ)
  let D := A * L^r / δ^r / ρ
  have hD : 0 ≤ D := by unfold D; positivity
  have hβ : 0 < β := lt_min hb (by positivity)
  refine ⟨1 + K + D, β, by positivity, hβ, ?_⟩
  intro n h z hh
  have hlen : 1 ≤ (1+(len h:ℝ))^r :=
    one_le_rpow (le_add_of_nonneg_right (by positivity)) hr.le
  by_cases hn : n = 0
  · subst n
    rw [Nat.cast_zero, Real.zero_rpow hθ.ne', mul_zero, exp_zero, mul_one]
    have hunit : (μ.iid (Fin 0)).pr (fun ω => walk step ω 0 * h * (walk step ω 0)⁻¹ = z) ≤ 1 := by
      refine le_trans ((μ.iid (Fin 0)).mono (C := fun _ => True) (fun _ _ => trivial)) ?_
      simp only [Overlap.Law.pr, ite_true, Overlap.Law.total, le_refl]
    exact hunit.trans (one_le_mul_of_one_le_of_one_le (by linarith) hlen)
  by_cases hz : z = 1
  · subst z
    have hu (ω : Fin n → Ω) : ¬walk step ω n * h * (walk step ω n)⁻¹ = 1 := by
      intro he
      apply hh
      calc
        h = (walk step ω n)⁻¹ * (walk step ω n * h * (walk step ω n)⁻¹) * walk step ω n :=
          by group
        _ = 1 := by rw [he]; group
    simp only [Overlap.Law.pr, hu, ite_false, sum_const_zero]
    positivity
  let W := (1+(len h:ℝ))^r
  let E := exp (-β * (n:ℝ)^θ)
  have he : 0 < E := exp_pos _
  have hw : 0 < W := zero_lt_one.trans_le hlen
  have hregular (j : ℕ) (hj : j ≤ n/2) (u : G) :
      (μ.iid (Fin (n-j))).pr (fun ω => walk step ω (n-j) = u) ≤ A * E := by
    refine (hatom _ _).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hA)
    rw [neg_mul, neg_mul, neg_le_neg_iff]
    calc
      _ ≤ c * (1/2:ℝ)^θ * (n:ℝ)^θ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = c * ((1/2:ℝ)*n)^θ := by rw [Real.mul_rpow (by positivity) (by positivity), mul_assoc]
      _ ≤ _ := by
        have hnj : (n : ℝ) ≤ 2 * ((n-j : ℕ) : ℝ) := by
          exact_mod_cast (show n ≤ 2 * (n-j) by omega)
        exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) (by linarith) hθ.le) hc.le
  have hbad : K * exp (-(b * (n:ℝ)^θ)) ≤ K * W * E := by
    apply mul_le_mul (le_mul_of_one_le_right hK.le hlen) _ (exp_pos _).le (by positivity)
    apply exp_le_exp.mpr
    rw [neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  have hpow : (L*(len h:ℝ))^r ≤ L^r * W := by
    rw [Real.mul_rpow hL (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by positivity) (le_add_of_nonneg_left zero_le_one) hr.le) (by positivity)
  refine (conjugation_bound μ step hB (Nat.pos_of_ne_zero hn) y hr hρ hd (by positivity)
    (by positivity) hregular (hcontrol h) (hs z hz n (B z))).trans ?_
  have hsmall : A * E * (L * (len h:ℝ))^r / δ^r / ρ ≤ D * W * E := by
    calc
      _ ≤ A * E * (L^r * W) / δ^r / ρ :=
        div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
            (by positivity)) hρ.le
      _ = _ := by unfold D; ring
  change _ ≤ (1+K+D) * W * E
  linarith only [hbad, hsmall, mul_pos hw he]

end
end GroupBetti.MW.Visible
