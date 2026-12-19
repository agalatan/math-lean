-- group-betti/GroupBetti/OverlapHeat.lean
import GroupBetti.OverlapWalk
import GroupBetti.BoundedExponent

/-! # The law of a path after conditioning on its first step -/
namespace GroupBetti.MW.Overlap
open Finset
open scoped Classical
noncomputable section

variable {G Ω : Type*} [Group G] [Fintype Ω]

theorem endpoint_rec (μ : Law Ω) (step : Ω → G) (k : ℕ) (C : G → Prop) :
    (μ.iid (Fin (k+1))).pr (fun ω => C (walk step ω (k+1))) =
      ∑ a, μ.w a * (μ.iid (Fin k)).pr (fun ω => C (step a * walk step ω k)) := by
  let i : Fin (k+1) := 0
  rw [μ.split i]
  apply sum_congr rfl
  intro a _
  let D := fun j : Fin (k+1) => j = i
  let A (ω : Fin (k+1) → Ω) := C (step a * seg (walk step ω) 1 (k+1))
  let F (ω : Fin (k+1) → Ω) := ω i = a
  have he : (fun ω : Fin (k+1) → Ω => C (walk step ω (k+1)) ∧ ω i = a)
      = fun ω => A ω ∧ F ω := by
    funext ω
    have e : walk step ω 1 = step (ω i) := by
      simp [walk,i]
    by_cases h : ω i = a <;> simp [A,F,h,seg,e]
  rw [he, μ.independent D A F]
  · unfold F A
    rw [μ.marginal i (fun x => x = a), μ.atom,
      block_law μ step (show 1 ≤ k+1 by omega) le_rfl (fun x => C (step a * x))]
    simp
  · intro ω η
    have hs : seg (walk step (splice D ω η)) 1 (k+1) = seg (walk step ω) 1 (k+1) := by
      apply seg_agree step (by omega)
      intro j hj _
      have h : ¬ D j := by
        intro hji
        change j = i at hji
        rw [hji] at hj
        simp [i] at hj
      simp [splice,h]
    unfold A
    rw [hs]
  · intro ω η
    simp [F,splice,D]

def uniform (S : Finset G) (hS : S.Nonempty) : Law S where
  w _ := (S.card : ℝ)⁻¹
  pos _ := by positivity
  total := by
    have h : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hS
    simp [h.ne']

end
end GroupBetti.MW.Overlap
