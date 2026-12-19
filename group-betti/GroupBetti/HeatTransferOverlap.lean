-- group-betti/GroupBetti/HeatTransferOverlap.lean
import GroupBetti.Statement.Walk.Probability
import GroupBetti.HeatTransferExponential
import GroupBetti.OverlapHeat

/-!
The heat kernel is exactly the law of the endpoint of the independent walk.
Finite sample spaces may have repeated labels or zero probability atoms.
-/

open Filter Finset
open scoped ENNReal Topology Pointwise

noncomputable section
namespace GroupBetti.MW.HeatTransfer
variable {G Ω : Type*} [Group G] [Fintype Ω] (μ : Overlap.Law Ω) (step : Ω → G)
  [DecidableEq G]

omit [Group G] in
theorem active_sum (f : G → ℝ) :
    ∑ s ∈ (active μ).image step, (∑ a ∈ active μ with step a = s, μ.w a) * f s =
      ∑ a, μ.w a * f (step a) := by
  calc
    _ = ∑ s ∈ (active μ).image step, ∑ a ∈ active μ with step a = s, μ.w a * f (step a) := by
      refine sum_congr rfl fun s _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]
    _ = ∑ a ∈ active μ, μ.w a * f (step a) :=
      sum_fiberwise_of_maps_to (fun _ ha => mem_image_of_mem step ha) _
    _ = _ := by
      refine sum_subset (subset_univ _) ?_
      intro a _ ha
      simp only [active,mem_filter,mem_univ,true_and,not_lt] at ha
      simp [le_antisymm ha (μ.pos a)]

def push : StepMeasure G where
  S := (active μ).image step
  w s := ∑ a ∈ active μ with step a = s, μ.w a
  pos _ _ := sum_nonneg fun a _ => μ.pos a
  mass := by simpa [μ.total] using active_sum μ step (fun _ => 1)

omit [Group G] in
theorem push_pos : ∀ s ∈ (push μ step).S, 0 < (push μ step).w s := by
  intro s hs
  obtain ⟨a,ha,he⟩ := mem_image.mp hs
  exact lt_of_lt_of_le (mem_filter.mp ha).2
    (single_le_sum (f := μ.w) (fun b _ => μ.pos b) (mem_filter.mpr ⟨ha,he⟩))

omit [Group G] in
theorem push_harmonic (b : G → G → ℝ) :
    Harmonic (push μ step) b ↔ ∀ x, ∑ a, μ.w a * b (step a) x = 0 := by
  unfold Harmonic push
  simp only
  exact forall_congr' fun x => (active_sum μ step (fun s => b s x)).congr_left

theorem push_endpoint (n : ℕ) (x : G) :
    (μ.iid (Fin n)).pr (fun ω => Overlap.walk step ω n = x) =
      kernel (push μ step) n x 1 := by
  induction n generalizing x with
  | zero =>
    by_cases h : x = 1
    · subst x; simp [Overlap.Law.pr,Overlap.Law.iid,Overlap.walk,kernel]
    · simp [Ne.symm h,Overlap.Law.pr,Overlap.walk,kernel]
  | succ n ih =>
    rw [Overlap.endpoint_rec μ step n (fun z => z = x), kernel, Function.iterate_succ_apply',P]
    refine Eq.trans ?_ (active_sum μ step (fun s => kernel (push μ step) n (s⁻¹*x) 1)).symm
    apply sum_congr rfl
    intro a _
    rw [← ih]
    simp only [eq_inv_mul_iff_mul_eq]

/-- Heat and harmonic replacement for the same law on an arbitrary
finite alphabet, with the growth assumption only on its positive support. -/
theorem replacement_and_endpoint
    (hg : ExpGrowth ((active μ).image step)) {p r : ℝ≥0∞}
    (hp : 1 ≤ p.toReal) (hr : p.toReal < r.toReal)
    {b : G → G → ℝ} (hb : RegularCocycle b) (hm : ∀ g, Memℓp (b g) p)
    (hn : ¬ AlmostInner p b) :
    (∃ v : G → ℝ, Memℓp v r ∧ RegularCocycle (center b v) ∧
      (∀ x, ∑ a, μ.w a * center b v (step a) x = 0) ∧
      (∀ g, Memℓp (center b v g) r) ∧ ∃ g x, center b v g x ≠ 0) ∧
    ∃ B k : ℝ, 0 < B ∧ 0 < k ∧ ∀ (n : ℕ) (x : G),
      (μ.iid (Fin n)).pr (fun ω => Overlap.walk step ω n = x) ≤
        B * Real.exp (-k * ((n:ℝ)^(1/3:ℝ))) := by
  obtain ⟨v,hv,hb',ha,hm',hn'⟩ :=
    harmonic_replacement_of_growth (push μ step) (push_pos μ step) hg.fast hp hr hb hm hn
  obtain ⟨B,k,hB,hk,hat⟩ := stretched_exponential (push μ step) (push_pos μ step) hg
  refine ⟨⟨v,hv,hb',(push_harmonic μ step _).mp ha,hm',hn'⟩,B,k,hB,hk,fun n x => ?_⟩
  rw [push_endpoint μ step n x]
  exact hat n x 1

/-- View any finitely supported group law as a law on its support. -/
def alphabet (ν : StepMeasure G) : Overlap.Law ν.S where
  w a := ν.w a.val
  pos a := ν.pos a a.property
  total := by simpa only [sum_coe_sort] using ν.mass

omit [DecidableEq G] in
theorem alphabet_endpoint (ν : StepMeasure G) (n : ℕ) (x : G) :
    ((alphabet ν).iid (Fin n)).pr (fun ω => Overlap.walk Subtype.val ω n = x) =
      kernel ν n x 1 := by
  induction n generalizing x with
  | zero =>
    by_cases h : x = 1
    · subst x; simp [Overlap.Law.pr,Overlap.Law.iid,Overlap.walk,kernel]
    · simp [Ne.symm h,Overlap.Law.pr,Overlap.walk,kernel]
  | succ n ih =>
    rw [Overlap.endpoint_rec (alphabet ν) Subtype.val n (fun z => z = x),
      kernel, Function.iterate_succ_apply',P,← sum_coe_sort ν.S]
    apply sum_congr rfl
    intro a _
    simp only [← eq_inv_mul_iff_mul_eq,ih]
    rfl

end GroupBetti.MW.HeatTransfer
