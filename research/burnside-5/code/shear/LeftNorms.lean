-- codex-8e3d, #121
import Mathlib.RingTheory.Ideal.Operations

/-!
Products of a fixed set of left generators and normalization of left inverses.
The two-sidedness and containment hypotheses are checked separately in the note.
-/
open scoped Pointwise

namespace BurnsideLeftNorms

variable {A : Type*} [Ring A]

theorem products (S : Set A) [(Ideal.span S).IsTwoSided] (n : ℕ) :
    Ideal.span (S ^ n) = (Ideal.span S) ^ n := by
  induction n with
  | zero => simp [Submodule.pow_zero]
  | succ n ih =>
    rw [pow_succ', ← Ideal.span_mul_span, ih, Ideal.IsTwoSided.pow_succ]

theorem idempotent_power (U : Ideal A) (e : U * U = U) (n : ℕ) :
    U ^ (n + 1) = U := by
  induction n with
  | zero => exact Submodule.pow_one _
  | succ n ih => rw [Submodule.pow_succ, ih, e]

theorem residual (S : Set A) [(Ideal.span S).IsTwoSided]
    (U : Ideal A) (e : U * U = U) (sub : U ≤ Ideal.span S)
    (n : ℕ) (bound : Ideal.span S ^ (n + 1) ≤ U) :
    Ideal.span (S ^ (n + 1)) = U := by
  rw [products]
  exact le_antisymm bound ((idempotent_power U e n) ▸ Ideal.pow_right_mono sub (n + 1))

theorem vanish_iff (S : Set A) [(Ideal.span S).IsTwoSided]
    (U : Ideal A) (e : U * U = U) (sub : U ≤ Ideal.span S)
    (n : ℕ) (bound : Ideal.span S ^ (n + 1) ≤ U) :
    U = ⊥ ↔ ∀ z ∈ S ^ (n + 1), z = 0 := by
  rw [← Ideal.span_eq_bot, residual S U e sub n bound]

variable {M : Type*} [AddCommGroup M] [Module A M]

/-- At each step some generator sends the vector outside the submodule W.
In the application W is the fixed space for the finite residual. -/
theorem step (S : Set A) (U : Ideal A) (e : U * U = U)
    (sub : U ≤ Ideal.span S) (W : Submodule A M)
    (kill : ∀ a ∈ U, ∀ w ∈ W, a • w = (0 : M)) (v : M)
    (moves : ∃ a ∈ U, a • v ≠ (0 : M)) :
    ∃ z ∈ S, z • v ∉ W := by
  by_contra! h
  have act : ∀ b ∈ Ideal.span S, b • v ∈ W := by
    intro b hb
    induction hb using Submodule.span_induction with
    | mem a ha => exact h a ha
    | zero => rw [zero_smul]; exact W.zero_mem
    | add a b _ _ ha hb => rw [add_smul]; exact W.add_mem ha hb
    | smul a b _ ih => rw [smul_assoc]; exact W.smul_mem a ih
  obtain ⟨a, ha, ne⟩ := moves
  have ha' : a ∈ U * U := e.symm ▸ ha
  apply ne
  exact Submodule.mul_induction_on ha'
    (fun x hx y hy => by rw [mul_smul]; exact kill x hx _ (act y (sub hy)))
    (fun x y hx hy => by rw [add_smul, hx, hy, zero_add])

/-- T is the additive trace in the application. The hypothesis on T
uses only its compatibility with right multiplication by a fixed element. -/
theorem normalize (T : A → A) (r b : A)
    (fixed : ∀ a, T (a * (1 - T r)) = T a * (1 - T r))
    (inverse : b * (1 - T r) = 1) :
    (1 + T (r * b)) * (1 - T r) = 1 := by
  rw [add_mul, one_mul, ← fixed, mul_assoc, inverse, mul_one, sub_add_cancel]

#print axioms products
#print axioms idempotent_power
#print axioms residual
#print axioms vanish_iff
#print axioms step
#print axioms normalize

end BurnsideLeftNorms
