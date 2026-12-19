-- Burnside5/Core/OldSixty.lean
import Burnside5.Core.OldSamples
import Burnside5.Core.OldCorner

namespace Burnside5

namespace Burnside.Old
open Subgroup Residual

variable {G : Type*} [Group G] {x y : G}

def Sixty (P : G → Prop) (x y : G) : Prop :=
  Twenty P x y ∧ Twenty P y x ∧ Twenty P (x*y) x

theorem flip_edge {a b : G} (h : Commute a⁻¹ (cj a⁻¹ b)) :
    Commute a (cj a b) := by
  rw [show cj a⁻¹ b = (cj a b)⁻¹ by unfold cj; group,
    Commute.inv_left_iff,Commute.inv_right_iff] at h
  exact h

theorem back_edge {a b : G} (h : Commute a (cj a b)) : Commute a (cj a b⁻¹) := by
  have t := Triangle.cj_comm h.symm b⁻¹
  rw [show cj (cj a b) b⁻¹ = a by unfold cj; group] at t
  exact t

theorem sixty_suffice (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (rig : Recover.Rigid G) (test : Sixty (· = 1) x y) : cm x y = 1 := by
  obtain ⟨ta,tb,tc⟩ := test
  have ha : Commute (cm x y) (cj (cm x y) x) := twenty_suffice h gen rig ta
  have hb := twenty_suffice h (basis_generates h gen (.swap .start)) rig tb
  have hc := twenty_suffice h (basis_generates h gen (.swap (.shear .start))) rig tc
  unfold Words.D at hb hc
  rw [show Words.c y x = (cm x y)⁻¹ by unfold Words.c cm cj; group] at hb
  rw [show Words.c (x*y) x = (cm x y)⁻¹ by unfold Words.c cm cj; group] at hc
  have hd := flip_edge hb
  have he := flip_edge hc
  let H := centralizer ({cm x y} : Set G)
  have incl {z : G} (hz : Commute (cm x y) z) : z ∈ H :=
    mem_centralizer_singleton_iff.mpr hz.symm
  have hm := corner h H (incl (Commute.refl _)) (incl ha) (incl (back_edge ha))
    (incl hd) (incl (back_edge hd)) (incl he)
  have hq := (mem_centralizer_singleton_iff.mp hm).symm
  have := (Square.six_index h gen).1
  apply rig (closure (Square.six x y))
  refine Square.six_centralize (Commute.refl _) ha hd he hq ?_
  simpa only [mul_inv_rev,inv_inv] using back_edge hq

theorem pass_samples {a b : G} (h : Five G)
    (t : Twenty (fun z => (conjugatesOf z).Finite) a b) :
    Twenty (· = 1) (QuotientGroup.mk' (FC.radical G) a)
      (QuotientGroup.mk' (FC.radical G) b) := by
  intro m i j
  rw [← map_sample]
  apply (QuotientGroup.eq_one_iff _).mpr
  rw [FC.radical_iff_finiteIndex h,FC.finiteIndex_iff_finite_conjugates]
  exact t m i j

theorem finite_iff_sixty (h : Five G) (gen : closure ({x,y} : Set G) = ⊤) :
    Finite G ↔ Sixty (fun z => (conjugatesOf z).Finite) x y := by
  constructor
  · intro _
    have all (a b : G) : Twenty (fun z => (conjugatesOf z).Finite) a b :=
      fun _ _ _ => Set.toFinite _
    exact ⟨all _ _,all _ _,all _ _⟩
  rintro ⟨ta,tb,tc⟩
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  let q := QuotientGroup.mk' (FC.radical G)
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective _
  have gq := generated_of_surjective gen q sur
  have rig := FC.rigid h
  apply FC.finite_of_trivial
  apply FC.trivial_of_commute rig gq
  apply sixty_suffice (five_of_surjective h q sur) gq rig
  exact ⟨pass_samples h ta,pass_samples h tb,by simpa only [map_mul] using pass_samples h tc⟩

end Burnside.Old

end Burnside5
