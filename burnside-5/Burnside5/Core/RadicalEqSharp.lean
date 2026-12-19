-- Burnside5/Core/RadicalEqSharp.lean
import Burnside5.Core.RadicalEqBound

namespace Burnside5

/-!
Sharp comparisons when the residual has trivial centre.
The locally finite radical comparison reduces exactly to the residual.
-/
namespace Burnside.RadicalEq
open Subgroup Residual
open scoped commutatorElement
variable {G : Type*} [Group G]

theorem local_intersection (N : Subgroup G) [N.Normal] :
    LF.radical N = (LF.radical G).subgroupOf N := by
  apply le_antisymm
  · exact map_le_iff_le_comap.mp (LF.radical_subgroup_le N)
  · apply LF.le_radical
    exact (LF.local_radical G).comap N.subtype (by
      rw [(MonoidHom.ker_eq_bot_iff _).mpr N.subtype_injective]
      exact LF.local_of_finite _)

theorem center_restriction : center (K G) = (C G).subgroupOf (K G) := by
  ext z
  change z ∈ center (K G) ↔ z.val ∈ centralizer (K G : Set G)
  rw [mem_center_iff,mem_centralizer_iff]
  exact ⟨fun h a ha => congrArg Subtype.val (h ⟨a,ha⟩),
    fun h a => Subtype.ext (h _ a.property)⟩

theorem local_eq_iff [Group.FG G] [(K G).FiniteIndex] (h : Five G) :
    LF.radical G = C G ↔ LF.radical (K G) = center (K G) := by
  rw [local_intersection,center_restriction]
  refine ⟨fun e => by rw [e],fun e => le_antisymm ?_ (centralizer_le_local h)⟩
  have : Group.IsPerfect (K G) := perfect h
  apply centralizer_lift
  intro z hz
  have hk := commutator_le_right (LF.radical G) (K G) hz
  have hz' : (⟨z,hk⟩ : K G) ∈ (LF.radical G).subgroupOf (K G) :=
    commutator_le_left (LF.radical G) (K G) hz
  rw [e] at hz'
  exact hz'

theorem sharp_of_centerless [Group.FG G] [(K G).FiniteIndex] (h : Five G)
    {n : ℕ} (eq : K G = (⊤ : Subgroup G).lowerCentralSeries n)
    (cen : center (K G) = ⊥) : C G = upperCentralSeries G n := by
  refine le_antisymm ?_ (upper_le_centralizer h _)
  rw [← Nat.zero_add n]
  apply lift_upper
  rw [← eq,upperCentralSeries_zero]
  rw [center_restriction] at cen
  intro z hz
  have hz' : (⟨z,hz.2⟩ : K G) ∈ (C G).subgroupOf (K G) := hz.1
  rw [cen,mem_bot] at hz'
  exact mem_bot.mpr (congrArg Subtype.val hz')

theorem sharp_of_simple [Group.FG G] [(K G).FiniteIndex] [IsSimpleGroup (K G)]
    (h : Five G) {n : ℕ} (eq : K G = (⊤ : Subgroup G).lowerCentralSeries n) :
    LF.radical G = C G ∧ C G = FC.radical G ∧ C G = upperCentralSeries G n := by
  have : Group.IsPerfect (K G) := perfect h
  have cen : center (K G) = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center (K G)) with e|e
    · exact e
    · have hc : _root_.commutator (K G) = ⊥ :=
        commutator_top_right_eq_bot_iff_le_center.mpr e.symm.le
      rw [Group.IsPerfect.commutator_eq_top] at hc
      exact False.elim (top_ne_bot hc)
  refine ⟨(local_eq_iff h).mpr ?_,centralizer_eq_fc h,sharp_of_centerless h eq cen⟩
  rw [cen]
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (LF.radical (K G)) with e|e
  · exact e
  have hl := LF.local_radical (K G)
  rw [e] at hl
  have hf : Finite (⊤ : Subgroup (K G)) := hl.finite
  have : Finite (K G) := Finite.of_injective
    (fun z : K G => (⟨z,mem_top _⟩ : (⊤ : Subgroup (K G))))
    (fun _ _ he => congrArg Subtype.val he)
  exact False.elim (bot_ne_top (finiteIndex_eq_top (⊥ : Subgroup (K G))))

theorem two_generator_of_simple {D : Type} [Group D] [IsSimpleGroup (K D)] {x y : D}
    (h : Five D) (gen : closure ({x,y} : Set D) = ⊤) :
    LF.radical D = C D ∧ C D = FC.radical D ∧ C D = upperCentralSeries D 12 := by
  have : Group.FG D := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have := (PC.residual_bound_of_step PC.step h gen).1
  exact sharp_of_simple h (residual_gamma h gen)

end Burnside.RadicalEq

end Burnside5
