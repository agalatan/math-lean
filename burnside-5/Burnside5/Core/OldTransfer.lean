-- Burnside5/Core/OldTransfer.lean
import Burnside5.Core.Main
import Burnside5.Core.OldWords

namespace Burnside5

namespace Burnside.Old
open Subgroup Free Residual
variable {G D' : Type*} [Group G] [Group D'] {u v : G}

theorem three_image (f : G →* D') (e : Three u v) : Three (f u) (f v) := by
  obtain ⟨e₁,e₂,e₃⟩ := e
  have ha := congrArg f e₁
  have hb := congrArg f e₂
  have hc := congrArg f e₃
  simp only [U,D,A,W,p,q,r,t,ell,Words.T,Words.D,Words.c,cj,cm,map_mul,map_inv,map_pow] at ha hb hc
  exact ⟨ha,hb,hc⟩

theorem two_image (f : G →* D') (e : Two u v) : Two (f u) (f v) := by
  have ha := congrArg f e.1
  have hb := congrArg f e.2
  simp only [M,Q,map_L,cj,cm,map_mul,map_inv,map_pow] at ha hb
  exact ⟨ha,hb⟩

theorem lift_test (s : ∀ {H : Type} [Group H] {a b : H}, Five H →
      closure ({a,b} : Set H) = ⊤ → PairLifts a b → Recover.Rigid H →
      (Two a b ∨ Three a b) → cm a b = 1)
    (e : Two x y ∨ Three x y) : Finite B := by
  let f := QuotientGroup.mk' (FC.radical B)
  have gen := generated_of_surjective generated f (QuotientGroup.mk'_surjective _)
  have h := five_of_surjective five f (QuotientGroup.mk'_surjective _)
  have rig := FC.rigid five
  have lift := FC.pairLifts five rig free
  exact FC.finite_of_trivial (FC.trivial_of_commute rig gen
    (s h gen lift rig (e.imp (two_image f) (three_image f))))

end Burnside.Old

end Burnside5
