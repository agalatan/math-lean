-- group-betti/GroupBetti/StrongLimit.lean
import GroupBetti.Statement.StrongLimit
import GroupBetti.NormExtend
import GroupBetti.Paired
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-! # From the group ring to the reduced group C*-algebra -/
noncomputable section
namespace GroupBetti.MW.VN
open Monoid.Coprod Mixed
variable {G H : Type*} [Group G]

private theorem span_pairs (j : Op G →⋆ₐ[ℂ] Op H)
    (S : StarSubalgebra ℂ ((ℕ → Op G) × Op H))
    (h : ∀ g : G, ((fun _ : ℕ => lhs g), j (lhs g)) ∈ S)
    (a : Op G) (ha : a ∈ Submodule.span ℂ (Set.range (lhs (G := G)))) :
    ((fun _ : ℕ => a), j a) ∈ S := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    exact h g
  | zero =>
    rw [map_zero]
    exact S.zero_mem
  | add x y _ _ hx hy =>
    rw [map_add]
    exact S.add_mem hx hy
  | smul c x _ hx =>
    rw [map_smul]
    exact S.smul_mem hx c

/-- All fixed reduced coefficients can be adjoined on the very same event
as the original group-ring estimates. -/
theorem strong_of_joint {k : ℕ} {X : ℕ → Fin k → G} (hm : FreeMoments X)
    (h : Joint X) : StrongLimit X := by
  obtain ⟨j, hj⟩ := hm
  obtain ⟨S, hg, hx, hn⟩ := paired_algebra h
  obtain ⟨T, hST, hT, ht⟩ := norm_extend S hn
  suffices hs : evaluations X j ≤ T from ⟨j, hj, fun z hz => ht z (hs hz)⟩
  apply StarAlgebra.adjoin_le
  rintro z (⟨i, rfl⟩ | ⟨a, ha, rfl⟩)
  · exact hST (hx i)
  apply hT
  intro ε hε
  obtain ⟨b, hb, he⟩ := Metric.mem_closure_iff.mp ha ε hε
  rw [dist_eq_norm] at he
  refine ⟨b, j b, span_pairs j S ?_ b hb, he, ?_⟩
  · intro g
    rw [hj.1.2.1]
    exact hg g
  · rw [← map_sub]
    exact (NonUnitalStarAlgHom.norm_apply_le j _).trans_lt he

end GroupBetti.MW.VN
