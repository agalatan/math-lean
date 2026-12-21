-- codex-2f29
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Group.Subgroup.Lattice

/-! Exact phase constraints. A local three-point test suffices to produce a
full positive semidefinite kernel preserving entries on the unit circle.
All other entries may be set to zero. -/
open scoped ComplexOrder Matrix
open Matrix
noncomputable section
namespace StarPhase

variable {ι : Type*}

/-- Every ordered triple, repetitions allowed, has a positive semidefinite matrix. -/
def Tri (M : Matrix ι ι ℂ) : Prop :=
  ∀ t : Fin 3 → ι, (M.submatrix t t).PosSemidef

/-- The equality case on two of the three points determines the third entry. -/
theorem propagate {M : Matrix ι ι ℂ} (h : Tri M) (diag : ∀ i, M i i = 1)
    (i j k : ι) (u : star (M i j) * M i j = 1) :
    M k j = M k i * M i j := by
  let t : Fin 3 → ι := ![i,j,k]
  let z : Fin 3 → ℂ := ![-M i j,1,0]
  have rev : M j i * M i j = 1 := by
    have e : star (M i j) = M j i := (h t).isHermitian.apply 1 0
    rwa [e] at u
  have hz : star z ⬝ᵥ ((M.submatrix t t) *ᵥ z) = 0 := by
    simp [dotProduct, mulVec, Fin.sum_univ_three, t, z, diag, rev]
  have e := congrFun ((h t).dotProduct_mulVec_zero_iff.mp hz) 2
  simp [mulVec, dotProduct, Fin.sum_univ_three, t, z] at e
  exact eq_neg_of_add_eq_zero_right e |>.trans (neg_neg _)

theorem hermitian {M : Matrix ι ι ℂ} (h : Tri M) (i j : ι) :
    star (M i j) = M j i :=
  (h ![i,j,i]).isHermitian.apply 1 0

/-- Normalized kernels for which a nonzero edge propagates to every row. -/
structure Blocks (K : Matrix ι ι ℂ) : Prop where
  diag : ∀ i, K i i = 1
  rev : ∀ i j, star (K i j) = K j i
  edge : ∀ i j, K i j ≠ 0 → ∀ k, K k j = K k i * K i j

theorem Blocks.psd {K : Matrix ι ι ℂ} (b : Blocks K) : K.PosSemidef := by
  classical
  let r : Setoid ι := {
    r := fun i j => K i j ≠ 0
    iseqv := {
      refl := fun i => by simp [b.diag]
      symm := fun {i j} e => by rw [← b.rev]; exact star_ne_zero.mpr e
      trans := fun {i j k} e f => by rw [b.edge j k f]; exact mul_ne_zero e f } }
  let q := Quotient.mk r
  let p := fun i => (q i).out
  have hp (i : ι) : K (p i) i ≠ 0 := Quotient.exact (Quotient.out_eq (q i))
  refine posSemidef_iff_submatrix_finset.mpr fun s => ?_
  let f : s → Quotient r := fun i => q i
  let D : Matrix s s ℂ := diagonal fun i => K (p i) i
  have h : (1 : Matrix (Quotient r) (Quotient r) ℂ).PosSemidef := PosSemidef.one
  have e : K.submatrix (↑) (↑) = Dᴴ * ((1 : Matrix (Quotient r) (Quotient r) ℂ).submatrix f f) * D := by
    ext i j
    rw [show Dᴴ = diagonal (fun i : s => star (K (p i) i)) by simp [D, diagonal_conjTranspose],
        show D = diagonal (fun i : s => K (p i) i) from rfl,
        Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [Matrix.submatrix_apply, Matrix.one_apply, f, b.rev]
    by_cases eq : q i = q j
    · have ep : p i = p j := congrArg Quotient.out eq
      rw [ite_eq_left eq, ep, mul_one]
      exact b.edge _ _ (hp j) i
    · rw [ite_eq_right eq, mul_zero, zero_mul]
      exact of_not_not fun hne => eq (Quotient.sound hne)
  rw [e]
  exact (h.submatrix f).conjTranspose_mul_mul_same D

/-- Keep exactly the entries of modulus one. -/
def cut (z : ℂ) : ℂ := by classical exact if star z * z = 1 then z else 0

theorem cut_eq {z : ℂ} (h : star z * z = 1) : cut z = z := by unfold cut; exact ite_eq_left h

theorem cut_zero {z : ℂ} (h : star z * z ≠ 1) : cut z = 0 := by unfold cut; exact ite_eq_right h

theorem cut_blocks {M : Matrix ι ι ℂ} (h : Tri M) (diag : ∀ i, M i i = 1) :
    Blocks (M.map cut) := by
  constructor
  · intro i
    simp [diag, cut]
  · intro i j
    simp only [Matrix.map_apply, ← hermitian h i j]
    simp [cut, mul_comm, apply_ite (star : ℂ → ℂ)]
  · intro i j hn k
    simp only [Matrix.map_apply] at *
    have u : star (M i j) * M i j = 1 := by
      by_contra ht
      exact hn (cut_zero ht)
    rw [propagate h diag i j k u, cut_eq u]
    have eq : star (M k i * M i j) * (M k i * M i j) = star (M k i) * M k i := by
      rw [star_mul, show star (M i j) * star (M k i) * (M k i * M i j) =
        star (M k i) * M k i * (star (M i j) * M i j) by ac_rfl, u, mul_one]
    by_cases w : star (M k i) * M k i = 1
    · rw [cut_eq (eq.trans w), cut_eq w]
    · rw [cut_zero (eq ▸ w), cut_zero w, zero_mul]

/-- Entry identifications and exact unit phases survive this rounding. -/
theorem round_psd {M : Matrix ι ι ℂ} (h : Tri M) (diag : ∀ i, M i i = 1) :
    (M.map cut).PosSemidef := (cut_blocks h diag).psd

end StarPhase
