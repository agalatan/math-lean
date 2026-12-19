-- Burnside5/Core/LocalProof.lean
import Burnside5.Core.TraceInput
import Burnside5.Core.TCheck
import Burnside5.Core.TLocal
import Burnside5.Core.LocalRow

namespace Burnside5

namespace Burnside.TC
open Subgroup

def localTrace := decode true (tcTrace% "local")

def testLocal (D : Data) : Bool :=
  fetch D.reps 0 == [] && localOK D.rels D.sub (targets D)

theorem endpoints_of_test {G : Type*} [Group G] {D : Data}
    (ok : testLocal D = true) : Local.EndpointCheck G := by
  intro x a five h₁ h₂ i j
  obtain ⟨hb, ht⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hr,hs,z⟩ := localOK_sound ht five x a h₁ h₂
  have p : Premises D (localMap x a) (closure ({Local.firstGen x a,Local.secondGen x a} : Set G)) :=
    ⟨beq_iff_eq.mp hb,hr,hs⟩
  obtain ⟨t,tm,te⟩ := z i j
  rw [← te]
  exact targets_sound p t tm

theorem local_pass : testLocal localTrace = true := by native_decide

theorem endpoints (G : Type*) [Group G] : Local.EndpointCheck G :=
  endpoints_of_test local_pass

end Burnside.TC

end Burnside5
