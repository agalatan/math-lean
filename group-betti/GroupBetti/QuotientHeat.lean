-- group-betti/GroupBetti/QuotientHeat.lean
import GroupBetti.OverlapHeat
import GroupBetti.FCDescent

/-! # Endpoint atoms and walks under projection

The projected walk keeps its original alphabet, so repeated images of
generators have the correct weights. Each endpoint event downstairs is
covered by at most |FC(G)| endpoint events upstairs.
-/
noncomputable section
namespace GroupBetti.MW.Overlap
open Finset
open scoped Classical

variable {G Ω : Type*} [Group G] [Fintype Ω]

/-- Uniform atom bounds push through the FC projection with loss at most
the cardinality of its kernel. -/
theorem proj_atom (hf : (FC.centre G : Set G).Finite) (μ : Law Ω)
    (X : Ω → G) (Y : Ω → FC.Q G) (hy : ∀ ω, FC.proj G (X ω) = Y ω)
    (r : ℝ) (h : ∀ z, μ.pr (fun ω => X ω = z) ≤ r) (y : FC.Q G) :
    μ.pr (fun ω => Y ω = y) ≤ (hf.toFinset.card:ℝ) * r := by
  obtain ⟨z,rfl⟩ := FC.onto y
  refine μ.cover hf.toFinset (fun i ω => X ω = z*i) ?_ r (fun i _ => h (z*i))
  intro ω hω
  have he : FC.proj G z = FC.proj G (X ω) := by rw [hy,hω]
  refine ⟨z⁻¹ * X ω, ?_, by simp⟩
  rw [Set.Finite.mem_toFinset]
  exact QuotientGroup.eq.mp he

omit [Fintype Ω] in
theorem map_walk {H : Type*} [Group H] (f : G →* H) (step : Ω → G) {n : ℕ}
    (ω : Fin n → Ω) (k : ℕ) :
    f (walk step ω k) = walk (fun s => f (step s)) ω k := by
  induction k with
  | zero => simp [walk]
  | succ j ih =>
    rw [walk,walk,map_mul,ih]
    by_cases h : j < n <;> simp [h]

end GroupBetti.MW.Overlap
