-- Burnside5/Core/OldConclusion.lean
import Burnside5.Core.OldBridge
import Burnside5.Core.OldThree
import Burnside5.Core.OldTwo
import Burnside5.Core.OldLossless
import Burnside5.Core.OldTransfer
import Burnside5.Core.OldFinite
import Burnside5.Core.OldSamples

namespace Burnside5

namespace Burnside.Old
open Free Residual Subgroup

theorem sufficient (e : Two x y ∨ Three x y) : Finite B := by
  apply lift_test _ e
  intro H _ a b h gen lift rig test
  apply finish h gen lift rig
  rcases test with test|test
  · exact lossless h gen lift (two h gen lift rig test)
  · exact three h gen lift rig test

theorem two_iff : Finite B ↔ Two x y :=
  ⟨fun _ => (PC.Short.finite five x y).2,fun e => sufficient (.inl e)⟩

theorem three_iff : Finite B ↔ Three x y :=
  ⟨fun _ => (PC.Short.finite five x y).1,fun e => sufficient (.inr e)⟩

theorem finite_iff_W : Finite B ↔ (conjugatesOf (W x y)).Finite := by
  refine ⟨fun _ => Set.toFinite _,fun orb => ?_⟩
  let f := QuotientGroup.mk' (FC.radical B)
  have gen := generated_of_surjective generated f (QuotientGroup.mk'_surjective _)
  have h := five_of_surjective five f (QuotientGroup.mk'_surjective _)
  have rig := FC.rigid five
  have lift := FC.pairLifts five rig free
  have eq : f (W x y) = 1 := (QuotientGroup.eq_one_iff _).mpr
    ((FC.radical_iff_finiteIndex five _).mpr ((FC.finiteIndex_iff_finite_conjugates _).mpr orb))
  have he : W (f x) (f y) = 1 := by
    simpa only [W,Words.T,Words.D,Words.c,cm,cj,map_mul,map_inv] using eq
  exact FC.finite_of_trivial (FC.trivial_of_commute rig gen (finish h gen lift rig he))
end Burnside.Old

end Burnside5
