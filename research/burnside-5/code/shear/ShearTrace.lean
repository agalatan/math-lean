-- codex-8e3d, #123
import Mathlib.RingTheory.SimpleModule.Basic

/-!
Norm actions in the two cases for a simple module. The group-theoretic
and induction arguments giving the indicated maps are in SHEARTRACE.md.
-/
namespace BurnsideShearTrace

variable {k M V : Type*} [Field k] [AddCommGroup M] [Module k M]
    [AddCommGroup V] [Module k V]

def norm (T : Module.End k M) (v : M) : M :=
  v + T v + T (T v) + T (T (T v)) + T (T (T (T v)))

theorem intertwine (X Y : Module.End k M) (f : M ≃ₗ[k] M)
    (action : ∀ v, f (X v) = Y (f v)) (v : M) :
    f (norm X v) = norm Y (f v) := by
  simp only [norm, map_add, action]

/-- Twisting preserves the size of the image of a norm. -/
def rangeEquiv (X Y : Module.End k M) (f : M ≃ₗ[k] M)
    (action : ∀ v, f (X v) = Y (f v)) :
    Set.range (norm X) ≃ Set.range (norm Y) :=
  f.toEquiv.subtypeEquiv (by
    intro w
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨f v, (intertwine X Y f action v).symm⟩
    · rintro ⟨v, hv⟩
      obtain ⟨u, rfl⟩ := f.surjective v
      exact ⟨u, f.injective ((intertwine X Y f action u).trans hv)⟩)

/-- The projection onto the initial inducing summand is a left inverse
on its norm image, regardless of the four other components. -/
theorem moving (T : Module.End k V) (incl : M →ₗ[k] V) (proj : V →ₗ[k] M)
    (base : ∀ v, proj (incl v) = v)
    (other : ∀ v, proj (T (incl v)) = 0 ∧ proj (T (T (incl v))) = 0 ∧
      proj (T (T (T (incl v)))) = 0 ∧ proj (T (T (T (T (incl v))))) = 0) :
    Function.Injective (fun v => norm T (incl v)) := by
  have inv : Function.LeftInverse proj (fun v => norm T (incl v)) := by
    intro v
    obtain ⟨a,b,c,d⟩ := other v
    simp only [norm, map_add, base, a, b, c, d, add_zero]
  exact inv.injective

/-- Extend trivially across s. The norm on that copy is the original
norm as soon as the remaining coordinate is a nonzero power of y. -/
theorem fixed (Y T : Module.End k V) (incl : M →ₗ[k] V) (A : Module.End k M)
    (action : ∀ v, Y (incl v) = incl (A v)) (trivial : ∀ v, T (incl v) = incl v)
    (v : M) : norm (T * Y) (incl v) = incl (norm A v) := by
  simp only [norm, mul_apply_eq_comp, action, trivial, map_add]

#print axioms intertwine
#print axioms rangeEquiv
#print axioms moving
#print axioms fixed

end BurnsideShearTrace
