-- Burnside5/Core/OldForty.lean
import Burnside5.Core.OldSixty
import Burnside5.Core.OldAxes

namespace Burnside5

namespace Burnside.Old
open Subgroup Residual

variable {G : Type*} [Group G] {x y : G}

def Forty (P : G → Prop) (x y : G) : Prop :=
  Twenty P x y ∧ Twenty P y x

theorem forty_suffice (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (rig : Recover.Rigid G) (test : Forty (· = 1) x y) : cm x y = 1 := by
  obtain ⟨ta,tb⟩ := test
  have ha : Commute (cm x y) (cj (cm x y) x) := twenty_suffice h gen rig ta
  have hb := twenty_suffice h (basis_generates h gen (.swap .start)) rig tb
  unfold Words.D at hb
  rw [show Words.c y x = (cm x y)⁻¹ by unfold Words.c cm cj; group] at hb
  have hd := flip_edge hb
  let H := centralizer ({cm x y} : Set G)
  have incl {z : G} (hz : Commute (cm x y) z) : z ∈ H :=
    mem_centralizer_singleton_iff.mpr hz.symm
  have := (axes h gen H (incl (Commute.refl _)) (incl ha) (incl (back_edge ha))
    (incl hd) (incl (back_edge hd))).1
  exact rig H _ (fun _ hz => Square.cm_eq_one.mpr (mem_centralizer_singleton_iff.mp hz).symm)

/-- Test both orientations (x,y) and (y,x). At (u,v) use all sign choices
in W(a,(aᵐv)^{±1}) with a = u^{±1}, m = 0,...,4. -/
theorem finite_iff_forty (h : Five G) (gen : closure ({x,y} : Set G) = ⊤) :
    Finite G ↔ Forty (fun z => (conjugatesOf z).Finite) x y := by
  constructor
  · intro _
    have all (a b : G) : Twenty (fun z => (conjugatesOf z).Finite) a b :=
      fun _ _ _ => Set.toFinite _
    exact ⟨all _ _,all _ _⟩
  rintro ⟨ta,tb⟩
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  let q := QuotientGroup.mk' (FC.radical G)
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective _
  have gq := generated_of_surjective gen q sur
  have rig := FC.rigid h
  apply FC.finite_of_trivial
  apply FC.trivial_of_commute rig gq
  apply forty_suffice (five_of_surjective h q sur) gq rig
  exact ⟨pass_samples h ta,pass_samples h tb⟩

end Burnside.Old

end Burnside5
