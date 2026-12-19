-- Burnside5/Core/DiagonalFC.lean
import Burnside5.Core.Diagonal

namespace Burnside5

/-!
The diagonal construction also transports a law modulo the centralizer
of the finite residual. This yields a criterion using finite conjugacy
classes of the marked word, without requiring its actual vanishing.
-/
namespace Burnside.GenLaw
open Subgroup Residual

universe u

def PairCriterionC (G : Type*) [Group G] : Prop :=
  ∀ a b : G, Five G → (K G).FiniteIndex → closure ({a,b} : Set G) = ⊤ →
    PairLifts a b → Words.omega a b ∈ C G → Finite G

variable {G : Type u} [Group G]

theorem coordinate_C_iff (z : diagonal G) (hK : (K (diagonal G)).FiniteIndex) :
    z ∈ C (diagonal G) ↔ ∀ p : Index G, coordinate p z ∈ C G := by
  constructor
  · intro hz p
    have hs : ((K (diagonal G)).map (coordinate p)).FiniteIndex :=
      FiniteIndex.map_of_surjective _ (onto p)
    apply mem_centralizer_iff.mpr
    intro w hw
    obtain ⟨v,hv,rfl⟩ := Subgroup.mem_map.mp (K_le ((K (diagonal G)).map (coordinate p)) hw)
    simpa only [map_mul] using congrArg (coordinate p) (mem_centralizer_iff.mp hz v hv)
  · intro h
    apply mem_centralizer_iff.mpr
    intro w hw
    apply Subtype.ext
    funext p
    exact mem_centralizer_iff.mp (h p) (coordinate p w) (K_le_comap (coordinate p) hw)

theorem diagonal_C (law : ∀ a b : G, closure ({a,b} : Set G) = ⊤ → Words.omega a b ∈ C G) :
    Words.omega (X G) (Y G) ∈ C (diagonal G) := by
  apply mem_centralizer_iff.mpr
  intro w hw
  apply Subtype.ext
  funext p
  change coordinate p (w * Words.omega (X G) (Y G)) =
    coordinate p (Words.omega (X G) (Y G) * w)
  rw [map_mul,map_mul,Law.map_omega]
  exact mem_centralizer_iff.mp (law p.val.1 p.val.2 p.property)
    (coordinate p w) (K_le_comap (coordinate p) hw)

theorem generated_C {x y : G} (hK : (K Free.B).FiniteIndex)
    (criterion : ∀ (D : Type u) [Group D], PairCriterionC D)
    (five : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (law : ∀ a b : G, closure ({a,b} : Set G) = ⊤ → Words.omega a b ∈ C G) : Finite G := by
  have h := five_diagonal five
  have : Finite (diagonal G) :=
    criterion (diagonal G) (X G) (Y G) h (residual_index hK h (generated G))
      (generated G) (pair_lifts G) (diagonal_C law)
  let p : Index G := ⟨(x,y),gen⟩
  exact Finite.of_surjective (coordinate p) (onto p)

theorem generated_FC_iff {x y : G} (hK : (K Free.B).FiniteIndex)
    (criterion : ∀ (D : Type u) [Group D], PairCriterionC D)
    (five : Five G) (gen : closure ({x,y} : Set G) = ⊤) :
    Finite G ↔ ∀ a b : G, closure ({a,b} : Set G) = ⊤ →
      (centralizer ({Words.omega a b} : Set G)).FiniteIndex := by
  constructor
  · intro fin _ _ _
    infer_instance
  · intro h
    apply generated_C hK criterion five gen
    intro a b hab
    have := h a b hab
    apply mem_centralizer_iff.mpr
    intro z hz
    exact (mem_centralizer_singleton_iff.mp
      (K_le (centralizer ({Words.omega a b} : Set G)) hz)).eq

end Burnside.GenLaw

end Burnside5
