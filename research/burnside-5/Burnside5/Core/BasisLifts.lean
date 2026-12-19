-- Burnside5/Core/BasisLifts.lean
import Burnside5.Core.LiftGenerating

namespace Burnside5

/-!
Only the generating-pair universal property is required in the original group
to obtain the lifts of the changes of basis and of the additional shear.
-/

namespace Burnside.Residual

open Subgroup
variable {B D : Type*} [Group B] [Group D] {x y : B}

/-- Changes of basis in a quotient are images of changes of basis upstairs.
The arbitrary conjugating element lifts by surjectivity. -/
theorem basis_preimage (π : B →* D) (sur : Function.Surjective π)
    {u v : D} (h : Triangle.Basis (π x) (π y) u v) :
    ∃ a b : B, Triangle.Basis x y a b ∧ π a = u ∧ π b = v := by
  induction h with
  | start => exact ⟨x, y, .start, rfl, rfl⟩
  | swap _ ih =>
    obtain ⟨a,b,p,rfl,rfl⟩ := ih
    exact ⟨b,a,p.swap,rfl,rfl⟩
  | reverse _ ih =>
    obtain ⟨a,b,p,rfl,rfl⟩ := ih
    exact ⟨a⁻¹,b,p.reverse,map_inv π a,rfl⟩
  | shear _ ih =>
    obtain ⟨a,b,p,rfl,rfl⟩ := ih
    exact ⟨a,a*b,p.shear,rfl,map_mul π a b⟩
  | square _ ih =>
    obtain ⟨a,b,p,rfl,rfl⟩ := ih
    exact ⟨a^2,b,p.square,map_pow π a 2,rfl⟩
  | inner _ g ih =>
    obtain ⟨a,b,p,rfl,rfl⟩ := ih
    obtain ⟨z,rfl⟩ := sur g
    exact ⟨cj a z,cj b z,p.inner z,by simp [cj],by simp [cj]⟩

variable [Group.FG B] [(K B).FiniteIndex]

local notation "π" => QuotientGroup.mk' (C B)

theorem PairLifts.quotient_image (lift : PairLifts x y) (five : Five B)
    {a b : B} (gen : closure ({a,b} : Set B) = ⊤) :
    ∃ f : B ⧸ C B →* B ⧸ C B, f (π x) = π a ∧ f (π y) = π b := by
  obtain ⟨α,hx,hy⟩ := lift a b gen
  have sur : Function.Surjective α := by
    apply MonoidHom.range_eq_top.mp
    exact top_of_contains_pair gen _ ⟨x,hx⟩ ⟨y,hy⟩
  have h := (QuotientGroup.mk'_surjective (C B)).comp sur
  exact ⟨descend five α h, by rw [descend_mk, hx], by rw [descend_mk, hy]⟩

theorem PairLifts.quotient_basis (lift : PairLifts x y) (five : Five B)
    (gen : closure ({x,y} : Set B) = ⊤)
    {u v : B ⧸ C B} (h : Triangle.Basis (π x) (π y) u v) :
    ∃ f : B ⧸ C B →* B ⧸ C B, f (π x) = u ∧ f (π y) = v := by
  obtain ⟨a,b,p,rfl,rfl⟩ := basis_preimage π (QuotientGroup.mk'_surjective _) h
  exact lift.quotient_image five (basis_generates five gen p)

theorem PairLifts.quotient_modified (lift : PairLifts x y) (five : Five B)
    (gen : closure ({x,y} : Set B) = ⊤)
    (hy : Commute (V (π x) (π y)) (π y))
    (hc : Commute (V (π x) (π y)) (Words.c (π x) (π y))) :
    ∃ f : B ⧸ C B →* B ⧸ C B, f (π x) = π x * V (π x) (π y) ∧ f (π y) = π y := by
  obtain ⟨f,hx,hy'⟩ := lift.quotient_image five (modified_generates_lift five gen hy hc)
  exact ⟨f,by simpa only [V, Words.c, cm, cj, map_inv, map_mul] using hx,hy'⟩

end Burnside.Residual

end Burnside5
