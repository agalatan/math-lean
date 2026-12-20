-- codex-2f29
import Power
import Kernel
import Labels

namespace Six
open Frontier
def covered := rules.all fun p => decide (p.2 ∈ values)
theorem cover : covered = true := by native_decide
theorem label_ok {p : W × Code} (h : p ∈ rules) : good p.2 := by
  have t : p.2 ∈ values := of_decide_eq_true (List.all_eq_true.mp cover _ h)
  exact central_img (comm_mem t)

/-- Impose every listed fifth power whose label belongs to the given span. -/
def laws (S : AddSubgroup Code) : Set F :=
  {g | ∃ p ∈ rules, p.2 ∈ S ∧ g = (term p.1)^5}

theorem separate (S : AddSubgroup Code) (ht : target ∉ S) :
    term u * (term v)⁻¹ ∉ Subgroup.normalClosure (laws S) := by
  have sub : Subgroup.normalClosure (laws S) ≤ tracking S := by
    apply Subgroup.normalClosure_le_normal
    rintro g ⟨p,hp,hs,rfl⟩
    refine ⟨p.2,hs,label_ok hp,?_⟩
    rw [←map_pow,img_term,root hp]
  intro bad
  have h := (inferInstance : (tracking S).Normal).conj_mem _ (sub bad) (term v)⁻¹
  apply outside ht
  simpa only [inv_inv,mul_assoc,inv_mul_cancel,mul_one] using h

theorem four {x y z : Code} (hx : x ∈ lines) (hy : y ∈ lines) (hz : z ∈ lines) :
    term u * (term v)⁻¹ ∉ Subgroup.normalClosure (laws (three x y z)) :=
  separate _ (noThree hx hy hz)
#print axioms separate
#print axioms four
end Six
