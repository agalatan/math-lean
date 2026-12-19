-- Burnside5/Core/SquareProof.lean
import Burnside5.Core.TraceInput
import Burnside5.Core.TCheck
import Burnside5.Core.TCover
import Burnside5.Core.TValidate
import Burnside5.Core.DConclusion

namespace Burnside5

namespace Burnside.TC
open Subgroup

def cap (k : ℕ) : ℕ := if k = 2 then 125 else 625

def testSquare (k : ℕ) (D : Data) : Bool :=
  fetch D.reps 0 == [] && squareOK k D.rels D.sub && cover D.live (edgeList D) && D.live.length == cap k

theorem index_of_test {G : Type*} [Group G] {D : Data} {k : ℕ}
    (ok : testSquare k D = true) (five : Five G) {a b d e : G}
    (gen : closure ({a,b,d,e} : Set G) = ⊤) (sq : Triangle.Square a b d e) :
    (squareSub k a b d e).FiniteIndex ∧ (squareSub k a b d e).index ≤ cap k := by
  simp only [testSquare,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨hb,ho⟩,hc⟩,hL⟩ := ok
  obtain ⟨hr,hs⟩ := squareOK_sound ho five a b d e sq
  have p : Premises D (squareMap a b d e) (squareSub k a b d e) := ⟨hb,hr,hs⟩
  have t := cover_bound _ _ _ _ _ hb (edges_sound p) hc five
  change (squareSub k a b d e).IsFiniteRelIndex (closure ({a,b,d,e} : Set G)) ∧
    (squareSub k a b d e).relIndex (closure ({a,b,d,e} : Set G)) ≤ D.live.length at t
  rwa [gen,isFiniteRelIndex_top_iff,relIndex_top_right,hL] at t

def bData := decode false (tcTrace% "b")
def dData := decode false (tcTrace% "d")
def eData := decode false (tcTrace% "e")
theorem b_pass : testSquare 0 bData = true := by native_decide
theorem d_pass : testSquare 1 dData = true := by native_decide
theorem e_pass : testSquare 2 eData = true := by native_decide

universe u
theorem indices : Square.ThreeIndices.{u} := by
  intro G inst a b d e five gen sq
  exact ⟨(index_of_test b_pass five gen sq).1,(index_of_test d_pass five gen sq).1,
    (index_of_test e_pass five gen sq).1⟩
end Burnside.TC

end Burnside5
