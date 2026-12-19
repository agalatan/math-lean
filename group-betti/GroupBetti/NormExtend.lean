-- group-betti/GroupBetti/NormExtend.lean
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Tactic.Linarith

/-! # Extending joint norm convergence to limits of fixed coefficients

A pair records a sequence of evaluations and its proposed limit in another
algebra. An approximation must work simultaneously at the limit and on a
whole tail of the sequence. Pointwise approximation would not suffice.
-/
namespace GroupBetti.MW.VN
open Filter
open scoped Topology

variable {A B : Type*}
  [NormedRing A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [NormedRing B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
variable {S : StarSubalgebra ℂ ((ℕ → A) × B)}

private def ApproxPair (S : StarSubalgebra ℂ ((ℕ → A) × B)) (x : (ℕ → A) × B) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ y ∈ S, dist x.2 y.2 < ε ∧ ∀ᶠ n in atTop, dist (x.1 n) (y.1 n) < ε

private theorem approx_exact {x : (ℕ → A) × B} (hx : x ∈ S) : ApproxPair S x :=
  fun _ hε => ⟨x, hx, by simpa, Eventually.of_forall fun _ => by simpa⟩

private theorem approx_limit
    (h : ∀ z ∈ S, Tendsto (fun n => ‖z.1 n‖) atTop (𝓝 ‖z.2‖))
    {x : (ℕ → A) × B} (hx : ApproxPair S x) :
    Tendsto (fun n => ‖x.1 n‖) atTop (𝓝 ‖x.2‖) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hδ : 0 < ε / 3 := by linarith
  obtain ⟨y, hy, hx₂, hx₁⟩ := hx _ hδ
  filter_upwards [hx₁, Metric.tendsto_nhds.mp (h y hy) _ hδ] with n hn hm
  refine (dist_triangle4 _ ‖y.1 n‖ ‖y.2‖ _).trans_lt ?_
  rw [dist_eq_norm] at hn
  rw [dist_comm, dist_eq_norm] at hx₂
  have h₁ := (dist_norm_norm_le _ _).trans_lt hn
  have h₂ := (dist_norm_norm_le _ _).trans_lt hx₂
  linarith

private theorem approx_add {x y : (ℕ → A) × B} (hx : ApproxPair S x)
    (hy : ApproxPair S y) : ApproxPair S (x + y) := by
  intro ε hε
  obtain ⟨a, ha, hx₂, hx₁⟩ := hx _ (half_pos hε)
  obtain ⟨b, hb, hy₂, hy₁⟩ := hy _ (half_pos hε)
  refine ⟨a + b, add_mem ha hb, ?_, ?_⟩
  · exact (dist_add_add_le _ _ _ _).trans_lt ((add_lt_add hx₂ hy₂).trans_eq (add_halves ε))
  · filter_upwards [hx₁, hy₁] with n hn hm
    exact (dist_add_add_le _ _ _ _).trans_lt ((add_lt_add hn hm).trans_eq (add_halves ε))

private theorem mul_error {C : Type*} [NormedRing C] {x y a b : C}
    {X Y ε : ℝ} (hX : 0 < X) (hY : 0 < Y) (ha : ‖a‖ ≤ X) (hy : ‖y‖ ≤ Y)
    (hx : dist x a < ε / 2 / Y) (hb : dist y b < ε / 2 / X) :
    dist (x * y) (a * b) < ε := by
  refine (dist_triangle _ (a * y) _).trans_lt ?_
  rw [dist_eq_norm, dist_eq_norm, ← sub_mul, ← mul_sub]
  rw [dist_eq_norm] at hx hb
  refine (add_lt_add ?_ ?_).trans_eq (add_halves ε)
  · exact (norm_mul_le _ _).trans_lt ((mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans_lt
      ((lt_div_iff₀ hY).mp hx))
  · exact (norm_mul_le _ _).trans_lt ((mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans_lt
      ((lt_div_iff₀' hX).mp hb))

private theorem approx_mul
    (h : ∀ z ∈ S, Tendsto (fun n => ‖z.1 n‖) atTop (𝓝 ‖z.2‖))
    {x y : (ℕ → A) × B} (hx : ApproxPair S x) (hy : ApproxPair S y) :
    ApproxPair S (x * y) := by
  intro ε hε
  -- Approximate the left factor first. Its norm then controls the error
  -- allowed in the right factor on both sides of the limit.
  have hY := add_pos_of_nonneg_of_pos (norm_nonneg y.2) zero_lt_one
  obtain ⟨a, ha, hx₂, hx₁⟩ := hx _ (div_pos (half_pos hε) hY)
  have hX := add_pos_of_nonneg_of_pos (norm_nonneg a.2) zero_lt_one
  obtain ⟨b, hb, hy₂, hy₁⟩ := hy _ (div_pos (half_pos hε) hX)
  refine ⟨a * b, mul_mem ha hb,
    mul_error hX hY (lt_add_one _).le (lt_add_one _).le hx₂ hy₂, ?_⟩
  filter_upwards [hx₁, hy₁, (h a ha).eventually (gt_mem_nhds (lt_add_one _)),
    (approx_limit h hy).eventually (gt_mem_nhds (lt_add_one _))] with n hn hm han hyn
  exact mul_error hX hY han.le hyn.le hn hm

variable [NormedStarGroup A] [NormedStarGroup B]

private theorem approx_star {x : (ℕ → A) × B} (hx : ApproxPair S x) :
    ApproxPair S (star x) := by
  intro ε hε
  obtain ⟨a, ha, hx₂, hx₁⟩ := hx ε hε
  refine ⟨star a, star_mem ha, (dist_star_star _ _).trans_lt hx₂, ?_⟩
  filter_upwards [hx₁] with n hn
  exact (dist_star_star _ _).trans_lt hn

/-- A common algebra of evaluations with convergent norms extends to
include all simultaneous norm limits of its constant pairs. -/
theorem norm_extend (S : StarSubalgebra ℂ ((ℕ → A) × B))
    (h : ∀ z ∈ S, Tendsto (fun n => ‖z.1 n‖) atTop (𝓝 ‖z.2‖)) :
    ∃ T : StarSubalgebra ℂ ((ℕ → A) × B), S ≤ T ∧
      (∀ (a : A) (b : B), (∀ ε : ℝ, 0 < ε →
        ∃ a' b', ((fun _ : ℕ => a'), b') ∈ S ∧ ‖a - a'‖ < ε ∧ ‖b - b'‖ < ε) →
        ((fun _ => a), b) ∈ T) ∧
      (∀ z ∈ T, Tendsto (fun n => ‖z.1 n‖) atTop (𝓝 ‖z.2‖)) := by
  let T : StarSubalgebra ℂ ((ℕ → A) × B) :=
    { carrier := {x | ApproxPair S x}
      one_mem' := approx_exact S.one_mem
      zero_mem' := approx_exact S.zero_mem
      add_mem' := approx_add
      mul_mem' := approx_mul h
      algebraMap_mem' := fun c => approx_exact (S.algebraMap_mem c)
      star_mem' := approx_star }
  refine ⟨T, fun _ hx => approx_exact hx, ?_, fun _ hx => approx_limit h hx⟩
  intro a b hab ε hε
  obtain ⟨a', b', hp, ha, hb⟩ := hab ε hε
  exact ⟨_, hp, (dist_eq_norm _ _).trans_lt hb,
    Eventually.of_forall fun _ => (dist_eq_norm _ _).trans_lt ha⟩

end GroupBetti.MW.VN
