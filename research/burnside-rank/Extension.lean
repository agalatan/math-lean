import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Abel

/-!
# Extending a prescribed binary character modulo an invariant difference

codex-2f29.  The spaces can be the two binary abelianizations modulo the
reflection norm, with i the transition and T conjugation by the marked word.
-/

namespace Wheel125.Extension

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod 2) V] [Module (ZMod 2) W]

private theorem factor (f : V →ₗ[ZMod 2] W) (u : V →ₗ[ZMod 2] ZMod 2)
    (h : LinearMap.ker f ≤ LinearMap.ker u) :
    ∃ v : W →ₗ[ZMod 2] ZMod 2, ∀ x, v (f x) = u x := by
  let k := LinearMap.ker f
  let j : (V ⧸ k) →ₗ[ZMod 2] W := k.liftQ f le_rfl
  obtain ⟨r, hr⟩ := j.exists_leftInverse_of_injective
    (k.ker_liftQ_eq_bot f le_rfl le_rfl)
  refine ⟨(k.liftQ u h).comp r, fun x ↦ ?_⟩
  have e : r (f x) = k.mkQ x :=
    DFunLike.congr_fun hr (k.mkQ x)
  rw [LinearMap.comp_apply, e]
  rfl

private theorem twice (x : V) : x + x = 0 := by
  simpa only [add_smul, one_smul, zero_smul] using
    congrArg (fun c : ZMod 2 ↦ c • x) (show (1 : ZMod 2) + 1 = 0 by decide)

/-- If a difference is lost, it is the difference of a lost vector.
The preimage can be taken to be Tz + T³z for z = Tx − x. -/
theorem move_into_kernel (T : Module.End (ZMod 2) V) (i : V →ₗ[ZMod 2] W)
    (period : ∀ x, T (T (T (T (T x)))) = x)
    (stable : ∀ x, i x = 0 → i (T x) = 0)
    (x : V) (lost : i (T x - x) = 0) :
    ∃ w, i w = 0 ∧ T w - w = T x - x := by
  let z := T x - x
  have hz : z + T z + T (T z) + T (T (T z)) + T (T (T (T z))) = 0 := by
    simp only [z, map_sub, period]
    abel
  refine ⟨T z + T (T (T z)), ?_, ?_⟩
  · rw [map_add, stable z lost, stable _ (stable _ (stable z lost)), zero_add]
  · change T (T z + T (T (T z))) - (T z + T (T (T z))) = z
    rw [map_add]
    calc
      _ = (z + T z + T (T z) + T (T (T z)) + T (T (T (T z)))) -
        (T z + T z) - (T (T (T z)) + T (T (T z))) - z := by abel
      _ = z := by
        rw [hz, twice, twice, sub_zero, sub_zero, sub_eq_iff_eq_add, twice]

/-- Exactly the old differences of lost vectors constrain the extension.
A new label need not agree pointwise on the old space. -/
theorem extension_iff (T : Module.End (ZMod 2) V) (i : V →ₗ[ZMod 2] W)
    (period : ∀ x, T (T (T (T (T x)))) = x)
    (stable : ∀ x, i x = 0 → i (T x) = 0)
    (u : V →ₗ[ZMod 2] ZMod 2) :
    (∃ v : W →ₗ[ZMod 2] ZMod 2, ∀ x, v (i (T x)) - u (T x) = v (i x) - u x) ↔
      ∀ x, i x = 0 → u (T x) = u x := by
  constructor
  · rintro ⟨v,hv⟩ x hx
    simpa [hx, stable x hx] using hv x
  · intro hu
    let d := T - LinearMap.id
    have ker : LinearMap.ker (i.comp d) ≤ LinearMap.ker (u.comp d) := by
      intro x hx
      change i (T x - x) = 0 at hx
      change u (T x - x) = 0
      obtain ⟨w, hw, e⟩ := move_into_kernel T i period stable x hx
      rw [← e, map_sub, hu w hw, sub_self]
    obtain ⟨v,hv⟩ := factor _ _ ker
    refine ⟨v, fun x ↦ ?_⟩
    have e : v (i (T x - x)) = u (T x - x) := hv x
    rw [map_sub, map_sub, map_sub] at e
    calc
      _ = (v (i (T x)) - v (i x)) - u (T x) + v (i x) := by abel
      _ = _ := by rw [e]; abel

end Wheel125.Extension

#print axioms Wheel125.Extension.move_into_kernel
#print axioms Wheel125.Extension.extension_iff
