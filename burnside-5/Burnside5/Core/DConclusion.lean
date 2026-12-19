-- Burnside5/Core/DConclusion.lean
import Burnside5.Core.SquareFinite
import Burnside5.Core.SquareNil
import Burnside5.Core.DIndex

namespace Burnside5

/-!
The finite-index hypotheses concern the four-generator subgroup, even
when its ambient exponent-five group is infinite.
-/
namespace Burnside.Square
open Subgroup

universe u

def ThreeIndices : Prop :=
  ∀ {H : Type u} [Group H] {a b d e : H}, Five H →
    closure ({a,b,d,e} : Set H) = ⊤ → Triangle.Square a b d e → Triangle.Tables a b d e

variable {G : Type u} [Group G] {a b d e x y : G}

theorem finite_from_tables (five : Five G)
    (gen : closure ({a,b,d,e} : Set G) = ⊤) (sq : Triangle.Square a b d e)
    (idx : Triangle.Tables a b d e) : Finite G := by
  obtain ⟨hb,hd,he⟩ := sq.centralizer_indices idx
  exact finite_of_edges five gen sq.fde hb hd he

theorem finite_subsquare (idx : ThreeIndices.{u}) (five : Five G)
    (sq : Triangle.Square a b d e) : Finite (closure ({a,b,d,e} : Set G)) := by
  let S := closure ({a,b,d,e} : Set G)
  let r : S := ⟨a,subset_closure (by simp)⟩
  let v : S := ⟨b,subset_closure (by simp)⟩
  let w : S := ⟨d,subset_closure (by simp)⟩
  let t : S := ⟨e,subset_closure (by simp)⟩
  have gen : closure ({r,v,w,t} : Set S) = ⊤ := by
    apply map_subtype_inj.mp
    rw [MonoidHom.map_closure, Set.image_insert_eq, Set.image_insert_eq, Set.image_pair,
      Subgroup.map_top, range_subtype]
    rfl
  have hs : Triangle.Square r v w t := sub_square sq
  have five' : Five S := fun z => Subtype.ext (five (z:G))
  exact finite_from_tables five' gen hs (idx five' gen hs)

theorem class_of_tables (idx : ThreeIndices.{u}) (five : Five G)
    (orb : Triangle.Orbit x y) : (squareSubgroup x y).lowerCentralSeries 3 = ⊥ := by
  have sq := orb.square .start
  exact marked_class five sq (finite_subsquare idx five sq)

end Burnside.Square

end Burnside5
