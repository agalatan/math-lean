-- codex-8e3d, #115
import Mathlib.GroupTheory.Index

/-!
A finite-quotient implication can detect infinitude of the exponent-five
quotient by a character of its kernel. The implication itself (the
finite presentation check in the application) remains a hypothesis.
-/
namespace BurnsideKernelTest

variable {F B C : Type} [Group F] [Group B] [Group C]

/-- Every homomorphism to a finite group of exponent dividing 25
killing the tests also kills the target. -/
def Forced (tests : Set F) (w : F) : Prop :=
  ∀ (Q : Type) [Group Q] [Finite Q], (∀ q : Q, q ^ 25 = 1) →
    ∀ f : F →* Q, (∀ s ∈ tests, f s = 1) → f w = 1

variable (π : F →* B) (χ : π.ker →* C)

/-- View the kernel of the character as a subgroup of the ambient group. -/
def vanishing : Subgroup F := χ.ker.map π.ker.subtype

theorem mem_vanishing (w : π.ker) :
    (w : F) ∈ vanishing π χ ↔ χ w = 1 := by
  constructor
  · rintro ⟨v,hv,he⟩
    have e : v = w := Subtype.ext he
    exact e ▸ (show χ v = 1 from hv)
  · intro h
    exact ⟨w,h,rfl⟩

theorem finite_core [Finite B] [Finite C] :
    Finite (F ⧸ (vanishing π χ).normalCore) := by
  have : (vanishing π χ).FiniteIndex := by
    constructor
    unfold vanishing
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero (Subgroup.index_ne_zero (H := χ.ker))
      (Subgroup.index_ne_zero (H := π.ker))
  infer_instance

theorem core_exponent (b5 : ∀ b : B, b ^ 5 = 1) (c5 : ∀ c : C, c ^ 5 = 1)
    (q : F ⧸ (vanishing π χ).normalCore) : q ^ 25 = 1 := by
  obtain ⟨w,rfl⟩ := QuotientGroup.mk'_surjective (vanishing π χ).normalCore q
  rw [← map_pow]
  apply (QuotientGroup.eq_one_iff _).mpr
  intro g
  let v : π.ker := ⟨(g * w * g⁻¹)^5, by
    rw [MonoidHom.mem_ker, map_pow, b5]⟩
  have h : ((v ^ 5 : π.ker) : F) ∈ vanishing π χ :=
    (mem_vanishing π χ (v ^ 5)).mpr (by rw [map_pow, c5])
  simpa only [Subgroup.coe_pow, v, ← pow_mul, show (5:ℕ) * 5 = 25 from rfl, conj_pow] using h

/-- This needs only vanishing on the conjugates of the specified tests. -/
theorem infinite_of_character [Finite C]
    (b5 : ∀ b : B, b ^ 5 = 1) (c5 : ∀ c : C, c ^ 5 = 1)
    (tests : Set F) (w : π.ker) (force : Forced tests (w : F))
    (kill : ∀ s ∈ tests, ∀ g : F, g * s * g⁻¹ ∈ vanishing π χ)
    (detect : χ w ≠ 1) : Infinite B := by
  constructor
  intro h
  let N := (vanishing π χ).normalCore
  have : Finite (F ⧸ N) := finite_core π χ
  have step := force (F ⧸ N) (core_exponent π χ b5 c5) (QuotientGroup.mk' N)
    (fun s hs => (QuotientGroup.eq_one_iff _).mpr (kill s hs))
  exact detect ((mem_vanishing π χ w).mp
    ((vanishing π χ).normalCore_le ((QuotientGroup.eq_one_iff _).mp step)))

#print axioms mem_vanishing
#print axioms finite_core
#print axioms core_exponent
#print axioms infinite_of_character

end BurnsideKernelTest
