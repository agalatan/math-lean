-- group-betti/GroupBetti/Hilbert/Folner.lean
import GroupBetti.Hilbert.Cohomology
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Rank and boundary estimates for harmonic functions -/

noncomputable section

/-! ## A rank bound for matrices with prescribed diagonal and bounded columns -/

namespace GroupBetti.Hilbert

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

end GroupBetti.Hilbert

/-! ## Harmonic functions of finite energy on a group without uniform expansion

The values on the outer boundary of a finite set determine all first differences
inside it. Comparing this upper rank bound with the diagonal lower bound for
translates of a single first difference gives an explicit expansion coefficient.
-/

namespace GroupBetti.Hilbert
open scoped Pointwise
open Finset
variable {G : Type*} [Group G] [DecidableEq G]

/-- A harmonic function vanishing on the outer boundary has zero first
differences on the set itself. No connectivity of the finite set is needed. -/
theorem boundary_gradient (S E : Finset G)
    (h1 : 1 ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (f : G → ℝ) (hf : ∀ x, (∑ s ∈ S, f (s⁻¹ * x)) = (S.card : ℝ) * f x)
    (hzero : ∀ x ∈ ((S * E) \ E), f x = 0) :
    ∀ x ∈ E, ∀ s ∈ S, f (s⁻¹ * x) = f x := by
  have hsub : E ⊆ S * E := fun x hx => mem_mul.mpr ⟨1, h1, x, hx, one_mul x⟩
  have hnorm (s : G) (hs : s ∈ S) :
      ∑ x ∈ E, f (s⁻¹ * x) ^ 2 ≤ ∑ x ∈ E, f x ^ 2 := by
    have hsub' : E.image (fun x => s⁻¹ * x) ⊆ S * E := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact mem_mul.mpr ⟨_, hsym s hs, x, hx, rfl⟩
    calc
      _ = ∑ x ∈ E.image (fun x => s⁻¹ * x), f x ^ 2 :=
        (sum_image (f := fun x => f x ^ 2)
          (fun _ _ _ _ h => mul_left_cancel h)).symm
      _ ≤ ∑ x ∈ S * E, f x ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub' (fun x _ _ => sq_nonneg _)
      _ = _ := (sum_subset hsub fun y hy hn => by
        rw [hzero y (mem_sdiff.mpr ⟨hy, hn⟩)]
        norm_num).symm
  have hlocal (x : G) :
      (∑ s ∈ S, (f (s⁻¹ * x) - f x) ^ 2) =
      (∑ s ∈ S, (f (s⁻¹ * x) ^ 2 - f x ^ 2)) := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul,
      ← mul_sum, hf, sum_const, nsmul_eq_mul]
    ring
  have htotal : (∑ x ∈ E, ∑ s ∈ S, (f (s⁻¹ * x) - f x) ^ 2) ≤ 0 := by
    simp_rw [hlocal]
    rw [sum_comm]
    apply sum_nonpos
    intro s hs
    rw [sum_sub_distrib]
    exact sub_nonpos.mpr (hnorm s hs)
  have heq := le_antisymm htotal
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  intro x hx s hs
  have hxzero := (sum_eq_zero_iff_of_nonneg
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)).mp heq x hx
  have hszero := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hxzero s hs
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hszero)

/-- Rank of the first differences of any family of harmonic functions on a
finite set is at most the size of its outer boundary. -/
theorem boundary_rank (S E : Finset G)
    (h1 : 1 ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (f : E → G → ℝ) (hf : ∀ j x, (∑ s ∈ S, f j (s⁻¹ * x)) = (S.card : ℝ) * f j x)
    (s : G) (hs : s ∈ S) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range
      (fun j : E => (fun i : E => f j (s⁻¹ * i) - f j i)))) ≤ ((S * E) \ E).card := by
  let D := (S * E) \ E
  let F : (E → ℝ) →ₗ[ℝ] (G → ℝ) :=
    { toFun := fun w x => ∑ j : E, w j * f j x
      map_add' := by
        intro u v
        ext x
        simp [add_mul, sum_add_distrib]
      map_smul' := by
        intro c u
        ext x
        simp [mul_assoc, mul_sum] }
  have hF (w : E → ℝ) (x : G) :
      (∑ t ∈ S, F w (t⁻¹ * x)) = (S.card : ℝ) * F w x := by
    change (∑ t ∈ S, ∑ j : E, w j * f j (t⁻¹ * x)) =
      (S.card : ℝ) * ∑ j : E, w j * f j x
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [← mul_sum, hf]
    ring
  let B : (E → ℝ) →ₗ[ℝ] (D → ℝ) :=
    { toFun := fun w x => F w x
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  let L : (E → ℝ) →ₗ[ℝ] (E → ℝ) :=
    { toFun := fun w i => F w (s⁻¹ * i) - F w i
      map_add' := by intros; ext; simp; ring
      map_smul' := by intros; ext; simp [mul_sub] }
  have hker : LinearMap.ker B ≤ LinearMap.ker L := by
    intro w hw
    have hBw := LinearMap.mem_ker.mp hw
    have hz : ∀ x ∈ D, F w x = 0 := fun x hx => congrFun hBw ⟨x, hx⟩
    apply LinearMap.mem_ker.mpr
    ext x
    exact sub_eq_zero.mpr (boundary_gradient S E h1 hsym (F w) (hF w) hz x x.property s hs)
  have hr : Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ (LinearMap.range B) := by
    have hi := Submodule.finrank_mono hker
    have hL := LinearMap.finrank_range_add_finrank_ker L
    have hB := LinearMap.finrank_range_add_finrank_ker B
    omega
  have hr' : Module.finrank ℝ (LinearMap.range B) ≤ D.card := by
    simpa [Module.finrank_pi] using Submodule.finrank_mono
      (show LinearMap.range B ≤ ⊤ from le_top)
  refine le_trans (Submodule.finrank_mono ?_) (hr.trans hr')
  rw [Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  refine ⟨fun i : E => if i = j then 1 else 0, ?_⟩
  ext i
  simp [L, F]

/-- The diagonal of the translate matrix forces a quantitative lower bound
on the boundary size whenever a first difference of a harmonic function
is nonzero and square summable. -/
theorem gradient_expansion (S E : Finset G)
    (h1 : 1 ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (f : G → ℝ) (hf : ∀ x, (∑ s ∈ S, f (s⁻¹ * x)) = (S.card : ℝ) * f x)
    (s : G) (hs : s ∈ S) (z : G) {C : ℝ}
    (hb : ∀ A : Finset G, ∑ x ∈ A, (f (s⁻¹ * x) - f x)^2 ≤ C) :
    (f (s⁻¹ * z) - f z)^2 * E.card ≤ C * (((S * E).card : ℝ) - E.card) := by
  let F : G → G → ℝ := fun j x => f (x * (j⁻¹ * z))
  let A : G → G → ℝ := fun i j => F j (s⁻¹ * i) - F j i
  have ha (i : G) (_ : i ∈ E) : A i i = f (s⁻¹ * z) - f z := by
    simp [A, F, mul_assoc]
  have hb' (j : G) (_ : j ∈ E) : ∑ i ∈ E, (A i j)^2 ≤ C := by
    have hh := hb (E.image fun i => i * (j⁻¹ * z))
    rw [sum_image (fun _ _ _ _ h => mul_right_cancel h)] at hh
    simpa [A, F, mul_assoc] using hh
  have hh (j : E) (x : G) :
      ∑ t ∈ S, F j (t⁻¹ * x) = (S.card : ℝ) * F j x := by
    simpa only [F, mul_assoc] using hf (x * ((j : G)⁻¹ * z))
  have hr := boundary_rank S E h1 hsym (fun j => F j) hh s hs
  have hsub : E ⊆ S * E := fun x hx => mem_mul.mpr ⟨1, h1, x, hx, one_mul x⟩
  have hc : 0 ≤ C := by simpa using hb ∅
  refine (diagonal_rank A E ha hb').trans (mul_le_mul_of_nonneg_left ?_ hc)
  rw [← Nat.cast_sub (card_le_card hsub), ← card_sdiff_of_subset hsub]
  exact_mod_cast hr

/-- Absence of uniform expansion forces every harmonic function with
square-summable first differences to be constant. -/
theorem folner_constant (S : Finset G) (h1 : 1 ∈ S)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hno : ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ A : Finset G,
      (1+ε) * (A.card : ℝ) ≤ ((S * A).card : ℝ))
    (f : G → ℝ) (hf : ∀ x, (∑ s ∈ S, f (s⁻¹ * x)) = (S.card : ℝ) * f x)
    (hb : ∀ s ∈ S, ∃ C : ℝ, ∀ A : Finset G, ∑ x ∈ A, (f (s⁻¹*x)-f x)^2 ≤ C) :
    ∀ x : G, f x = f 1 := by
  have hstep (s : G) (hs : s ∈ S) (z : G) : f (s⁻¹ * z) = f z := by
    by_contra hn
    obtain ⟨C, hC⟩ := hb s hs
    have hpos : 0 < (f (s⁻¹ * z) - f z)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
    have hc : 0 < C := hpos.trans_le (by simpa using hC {z})
    apply hno
    refine ⟨_, div_pos hpos hc, fun E => ?_⟩
    rw [add_mul, one_mul, div_mul_eq_mul_div, ← le_sub_iff_add_le', div_le_iff₀ hc, mul_comm _ C]
    exact gradient_expansion S E h1 hsym f hf s hs z hC
  have hinv (g : G) (hg : g ∈ Subgroup.closure (S : Set G)) :
      ∀ z, f (g * z) = f z := by
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      intro z
      simpa using hstep _ (hsym g hg) z
    | one => simp
    | mul x y _ _ hx hy =>
      intro z
      rw [mul_assoc, hx, hy]
    | inv g _ hg =>
      intro z
      simpa using (hg (g⁻¹ * z)).symm
  intro x
  simpa using hinv x (by rw [hgen]; exact Subgroup.mem_top _) 1

end GroupBetti.Hilbert

end
