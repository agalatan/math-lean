-- BurnsideCocycles/Rank.lean
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # A rank bound for matrices with prescribed diagonal and bounded columns -/

namespace Burnside

open Module

private theorem sum_sq_euclidean {I : Type*} [Fintype I] (x : EuclideanSpace ℝ I) :
    (∑ i, (x i)^2) = ‖x‖^2 := by
  simp [EuclideanSpace.norm_sq_eq]

/-- Evaluate each column at its own coordinate in an orthonormal basis of the
column space. Summing the resulting Cauchy–Schwarz bounds counts each basis
vector once. -/
private theorem diagonal_basis {I : Type*} [Fintype I]
    (V : Submodule ℝ (EuclideanSpace ℝ I)) (x : I → V)
    {c C : ℝ} (hd : ∀ i, (x i).val i = c) (hs : ∀ i, ‖x i‖^2 ≤ C) :
    c^2 * (Fintype.card I : ℝ) ≤ C * finrank ℝ V := by
  let e := stdOrthonormalBasis ℝ V
  have he (k : Fin (finrank ℝ V)) : ∑ i, ((e k).val i)^2 = 1 := by
    rw [sum_sq_euclidean, Submodule.norm_coe, e.orthonormal.norm_eq_one, one_pow]
  have hi (i : I) : c^2 ≤ C * ∑ k, ((e k).val i)^2 := by
    let L : V →ₗ[ℝ] ℝ :=
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : I => ℝ) i).toLinearMap.comp V.subtype
    have hc : (∑ k, e.repr (x i) k * (e k).val i) = c := by
      have h := congrArg L (e.sum_repr (x i))
      simp only [map_sum, map_smul, smul_eq_mul] at h
      exact h.trans (hd i)
    rw [← hc]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [sum_sq_euclidean, LinearIsometryEquiv.norm_map]
    exact hs i
  calc
    _ = ∑ _ : I, c^2 := by simp [mul_comm]
    _ ≤ ∑ i : I, C * ∑ k, ((e k).val i)^2 := Finset.sum_le_sum (fun i _ => hi i)
    _ = C * finrank ℝ V := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp [he]

/-- A lower bound on the dimension of the span of the columns restricted to
a finite square. No sign hypothesis on the common diagonal is necessary. -/
theorem diagonal_rank {G : Type*} (A : G → G → ℝ) (E : Finset G) {c C : ℝ}
    (hd : ∀ i ∈ E, A i i = c)
    (hs : ∀ j ∈ E, ∑ i ∈ E, (A i j)^2 ≤ C) :
    c^2 * (E.card : ℝ) ≤ C * finrank ℝ
      (Submodule.span ℝ (Set.range (fun j : E => (fun i : E => A i j)))) := by
  let col : E → E → ℝ := fun j i => A i j
  let S := Submodule.span ℝ (Set.range col)
  let e : (E → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ E := (WithLp.linearEquiv 2 ℝ (E → ℝ)).symm
  let V := Submodule.map e.toLinearMap S
  let x : E → V := fun j => ⟨e (col j),
    Submodule.mem_map.mpr ⟨col j, Submodule.subset_span (Set.mem_range_self _), rfl⟩⟩
  have hdim : finrank ℝ S = finrank ℝ V := (e.submoduleMap S).finrank_eq
  change c^2 * (E.card : ℝ) ≤ C * finrank ℝ S
  rw [hdim, ← Fintype.card_coe]
  refine diagonal_basis V x (fun i => hd i i.property) ?_
  intro j
  rw [← Submodule.norm_coe, ← sum_sq_euclidean]
  have h := hs j j.property
  rw [Finset.sum_subtype E (p := fun i => i ∈ E) (fun _ => Iff.rfl)] at h
  exact h

end Burnside
