-- Burnside5/Core/AxisTrace.lean
import Burnside5.Core.TraceInput
import Burnside5.Core.LocalProof

namespace Burnside5

namespace Burnside.Axis
open TC TC.Validation Subgroup

def word : Bool → Word
  | false => [0,0,2,0,3,3,1,1,3,1,2,2]
  | true => [0,2,0,2,1,2,1,3,1,3,0,3]

def w {G : Type*} [Group G] (i : Bool) (x y : G) := eval (localMap x y) (word i)

def both : List Word := [[0],[2]]
def endpoints : List Word :=
  both.flatMap fun a => both.flatMap fun b => both.map fun c =>
    compress false (commW (commW (commW (commW [0] [2]) a) b) c)

def check (i : Bool) (D : Data) : Bool :=
  fetch D.reps 0 == [] && D.rels.toList.all (allowed (allRels false [word i]))
    && D.sub == [] && targets D == endpoints

def traceA := decode true (tcTrace% "axis")
def traceB := decode true (tcTrace% "axis2")

theorem passA : check false traceA = true := by native_decide
theorem passB : check true traceB = true := by native_decide

theorem cert (i : Bool) : ∃ D, check i D = true := by
  cases i
  · exact ⟨_,passA⟩
  · exact ⟨_,passB⟩

end Burnside.Axis

end Burnside5
