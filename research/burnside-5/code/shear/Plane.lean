-- codex-8e3d, #125
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
The tensor and simple quotient steps in the plane norm test.
S and T below stand for norm operators, R and Q for the two coefficients.
-/
open scoped TensorProduct

namespace BurnsidePlane

variable {k M V : Type*} [Field k] [AddCommGroup M] [Module k M]
    [AddCommGroup V] [Module k V]

theorem pure_ne_zero {v : M} {u : V} (hv : v ≠ 0) (hu : u ≠ 0) :
    v ⊗ₜ[k] u ≠ 0 := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one k hv
  intro e
  have he := congrArg (TensorProduct.lift (f.smulRight (LinearMap.id : V →ₗ[k] V))) e
  exact hu (by simpa [hf] using he)

/-- A sum of diagonal actions with the second vector fixed. -/
theorem sum_left {ι : Type*} (I : Finset ι) (v : M) (u : V)
    (a : ι → k) (f : ι → M → M) (g : ι → V → V) (fixed : ∀ i, g i u = u) :
    (∑ i ∈ I, a i • (f i v ⊗ₜ[k] g i u)) =
      (∑ i ∈ I, a i • f i v) ⊗ₜ[k] u := by
  simp only [fixed, TensorProduct.sum_tmul, TensorProduct.smul_tmul']

/-- The version with the first vector fixed. -/
theorem sum_right {ι : Type*} (I : Finset ι) (v : M) (u : V)
    (a : ι → k) (f : ι → M → M) (g : ι → V → V) (fixed : ∀ i, f i v = v) :
    (∑ i ∈ I, a i • (f i v ⊗ₜ[k] g i u)) =
      v ⊗ₜ[k] (∑ i ∈ I, a i • g i u) := by
  simp only [fixed, TensorProduct.tmul_sum, TensorProduct.tmul_smul]

theorem tensor_fix (S T R Q : Module.End k (M ⊗[k] V)) (v w : M) (u b : V)
    (hv : v ≠ 0) (hu : u ≠ 0)
    (first : R (v ⊗ₜ[k] u) = w ⊗ₜ[k] u)
    (back : T (w ⊗ₜ[k] u) = v ⊗ₜ[k] u)
    (second : Q (v ⊗ₜ[k] u) = v ⊗ₜ[k] b)
    (again : S (v ⊗ₜ[k] b) = v ⊗ₜ[k] u)
    (comm : ∀ z, T (Q z) = Q (T z)) :
    v ⊗ₜ[k] u ≠ 0 ∧ S (T (Q (R (v ⊗ₜ[k] u)))) = v ⊗ₜ[k] u := by
  exact ⟨pure_ne_zero hv hu, by rw [first, comm, back, second, again]⟩

/-- After passage to a simple quotient, the first coefficient is scalar
on the image of S. The other norm kills the surviving vector. -/
theorem quotient_zero (S T R Q : Module.End k M) (z : M)
    (fix : S (T (Q (R z))) = z)
    (scalar : ∀ v, ∃ c : k, R (S v) = c • S v)
    (kill : T z = 0) (comm : ∀ v, T (Q v) = Q (T v)) : z = 0 := by
  obtain ⟨c, hc⟩ := scalar (T (Q (R z)))
  rw [fix] at hc
  rw [hc, comm, map_smul, kill, smul_zero, map_zero, map_zero] at fix
  exact fix.symm

#print axioms pure_ne_zero
#print axioms sum_left
#print axioms sum_right
#print axioms tensor_fix
#print axioms quotient_zero

end BurnsidePlane
