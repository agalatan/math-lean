-- codex-2f29. The finite-index obstruction in #642 with no extra inputs.
import Audit.Table
import Audit.Bridge

namespace Wheel125
open BurnsideFrontier Subgroup

/-- Missing the omitted Adian word even without assuming descent of a
character would imply infinitude. More generally the same holds for any
element of the 125-vertex Schreier subgroup outside the first four marks. -/
theorem missing {G : Type*} [Group G] (x y : G) (five : ∀ g : G, g ^ 5 = 1)
    (gap : ¬ net.T x y ≤ net.initial x y) :
    ¬ (net.initial x y).FiniteIndex ∧ Infinite G := by
  have bad : ¬ (net.initial x y).FiniteIndex := by
    intro fi
    apply gap
    apply net.inside x y five origin verified (fun j hj => based j (by omega))
    intro j hj
    exact subset_closure ⟨j,hj,rfl⟩
  refine ⟨bad,?_⟩
  rw [← not_finite_iff_infinite]
  intro fin
  exact bad inferInstance

theorem omitted (gap : embLevel2B25 (FreeGroup.of 1) ∉ net.initial b25A b25B) :
    Burnside25Infinite := by
  apply (missing b25A b25B burnside25_exponent_five ?_).2
  intro le
  have w := le (net.markMem b25A b25B origin 4 (based 4 (by decide)))
  rw [aligned 4 (by decide)] at w
  exact gap w

/-- The non-extension and infinitude implications of
BurnsideFrontier.burnside25_s123_chi_no_finiteIndex_extension.
No hypothesis about the finite residual or the restricted Burnside group. -/
theorem ordinary :
    s123Chi s123RelationWordF5 = Multiplicative.ofAdd (1 : ZMod 5) ∧
    (∀ (M : Subgroup Burnside25) (hle : level2SubgroupB25 ≤ M), M.FiniteIndex →
      ¬ ∃ ψ : ↥M →* Multiplicative (ZMod 5),
          ∀ h : FreeGroup (Fin 5),
            ψ ⟨embLevel2B25 h, hle ⟨h, trivial, rfl⟩⟩ = s123Chi h) ∧
    ((∃ ψB : ↥level2SubgroupB25 →* Multiplicative (ZMod 5),
        ∀ h : FreeGroup (Fin 5), ψB ⟨embLevel2B25 h, ⟨h, trivial, rfl⟩⟩ = s123Chi h) →
      ¬ level2SubgroupB25.FiniteIndex ∧ Burnside25Infinite) := by
  refine ⟨?_,noExtension verified,?_⟩
  · simp [s123RelationWordF5,s123Chi]
  intro lifts
  have no : ¬ level2SubgroupB25.FiniteIndex :=
    fun fi => noExtension verified level2SubgroupB25 le_rfl fi lifts
  refine ⟨no,?_⟩
  rw [burnside25Infinite_iff_not_finite]
  intro fin
  exact no inferInstance

#print axioms missing
#print axioms omitted
#print axioms ordinary
end Wheel125
