-- codex-2f29
import Four

/-! Exact phase extension on the generated subgroup, without a trace condition. -/
namespace StarPhase
open Matrix
open scoped ComplexOrder
noncomputable section
variable {G : Type*} [Group G]

/-- We store the character as a function on G to avoid coercions.
No condition is imposed outside S. -/
structure CharacterOn (S : Subgroup G) (f : G → ℂ) : Prop where
  one : f 1 = 1
  unit : ∀ x ∈ S, star (f x) * f x = 1
  product : ∀ x ∈ S, ∀ y ∈ S, f (x*y) = f x * f y

theorem restrict {φ : G → ℂ} (h : LocalPD φ) (s : Set G)
    (u : ∀ x ∈ s, star (φ x) * φ x = 1) :
    CharacterOn (Subgroup.closure s) φ := by
  have norm (x : G) (hx : x ∈ Subgroup.closure s) : star (φ x) * φ x = 1 := by
    induction hx using Subgroup.closure_induction with
    | mem a ha => exact u a ha
    | one => rw [h.1, star_one, one_mul]
    | mul a b _ _ ha hb =>
      rw [h.left hb, star_mul, ← mul_assoc, mul_assoc (star (φ b)), ha, mul_one, hb]
    | inv a _ ha =>
      have e : star (φ a) = φ a⁻¹ := by simpa [gram] using hermitian h.2 1 a
      rw [← e, star_star, mul_comm, ha]
  exact ⟨h.1, norm, fun a _ b hb => h.left (norm b hb) a⟩

def extend (S : Subgroup G) (f : G → ℂ) (x : G) : ℂ :=
  by classical exact if x ∈ S then f x else 0

theorem CharacterOn.extend_pd {S : Subgroup G} {f : G → ℂ}
    (h : CharacterOn S f) : PD (extend S f) := by
  classical
  have inS {x} (hx : x ∈ S) : extend S f x = f x := by unfold extend; exact ite_eq_left hx
  have outS {x} (hx : x ∉ S) : extend S f x = 0 := by unfold extend; exact ite_eq_right hx
  refine ⟨(inS S.one_mem).trans h.one, Blocks.psd ?_⟩
  constructor
  · intro i
    simp [gram, inS S.one_mem, h.one]
  · intro i j
    simp only [gram, Matrix.of_apply, show j⁻¹ * i = (i⁻¹ * j)⁻¹ by simp]
    by_cases ij : i⁻¹ * j ∈ S
    · rw [inS ij, inS (S.inv_mem ij)]
      have a := h.product _ (S.inv_mem ij) _ ij
      rw [inv_mul_cancel, h.one] at a
      exact mul_right_cancel₀ (show f (i⁻¹ * j) ≠ 0 from fun e => by
        have hn := h.unit _ ij
        rw [e, mul_zero] at hn
        exact zero_ne_one hn) ((h.unit _ ij).trans a)
    · rw [outS ij, outS (mt S.inv_mem_iff.mp ij), star_zero]
  · intro i j pos k
    simp only [gram, Matrix.of_apply] at *
    have ij : i⁻¹ * j ∈ S := by
      by_contra hn
      exact pos (outS hn)
    by_cases ki : k⁻¹ * i ∈ S
    · have kj : k⁻¹ * j ∈ S := by simpa [mul_assoc] using S.mul_mem ki ij
      rw [inS kj, inS ki, inS ij]
      simpa [mul_assoc] using h.product _ ki _ ij
    · have kj : k⁻¹ * j ∉ S := fun q => ki (by simpa [mul_assoc] using S.mul_mem q (S.inv_mem ij))
      rw [outS kj, outS ki, zero_mul]

/-- The extension is required on the whole group, the phase data only on s. -/
theorem character_iff (s : Set G) (z : G → ℂ) (u : ∀ x ∈ s, star (z x) * z x = 1) :
    (∃ f, CharacterOn (Subgroup.closure s) f ∧ ∀ x ∈ s, f x = z x) ↔
      ∃ φ, PD φ ∧ ∀ x ∈ s, φ x = z x := by
  constructor
  · rintro ⟨f,h,e⟩
    refine ⟨extend (Subgroup.closure s) f, h.extend_pd, fun x hx => ?_⟩
    unfold extend
    rw [ite_eq_left (show x ∈ Subgroup.closure s from Subgroup.subset_closure hx), e x hx]
  · rintro ⟨φ,h,e⟩
    exact ⟨φ, restrict h.localPD s (fun x hx => by rw [e x hx]; exact u x hx), e⟩

#print axioms StarPhase.character_iff
end
end StarPhase
