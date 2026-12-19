-- burnside-5/Burnside5/Core/SmallPair.lean
import Burnside5.Core.Free
import Mathlib.Algebra.Group.Shrink

namespace Burnside5.Burnside

theorem small_pair {G : Type*} [Group G] (h : Five G) {x y : G}
    (fin : Finite (Subgroup.closure ({x,y} : Set G))) :
    ∃ (H : Type) (_ : Group H), Five H ∧ Finite H ∧
        ∃ (f : H →* G) (a b : H), f a = x ∧ f b = y := by
  let L := Subgroup.closure ({x,y} : Set G)
  have : Finite L := fin
  let e : Shrink.{0} L ≃* L := Shrink.mulEquiv
  have five (z : Shrink.{0} L) : z^5 = 1 := by
    apply e.injective
    rw [map_pow, map_one]
    exact Subtype.ext (h _)
  let a : L := ⟨x,Subgroup.subset_closure (by simp)⟩
  let b : L := ⟨y,Subgroup.subset_closure (by simp)⟩
  exact ⟨_,inferInstance,five,Finite.of_injective _ e.injective,
    L.subtype.comp e.toMonoidHom,e.symm a,e.symm b,
    congrArg L.subtype (e.apply_symm_apply a),congrArg L.subtype (e.apply_symm_apply b)⟩

end Burnside5.Burnside
