-- Burnside5/Core/Basepoint.lean
import Burnside5.Core.FiniteColoring

namespace Burnside5

namespace Burnside.Fibers
open Residual Subgroup

/-- Measuring every difference from one point suffices for normal generation.
The chosen point itself contributes the identity and may be dropped. -/
theorem basepoint {G I : Type} [Group G] {E : Set G}
    (e : ∀ p ∈ E, ∀ q ∈ E, p⁻¹*q ∈ K G) {c : G → I} {i : I}
    (gen : normalClosure (pairs E c i) = ⊤)
    (s : Finset G) (eq : ∀ z, z ∈ s ↔ z ∈ E ∧ c z = i) (nt : K G ≠ ⊥) :
    ∃ t : Finset (K G), normalClosure (t : Set (K G)) = ⊤ ∧ t.card < s.card := by
  classical
  have ne : s.Nonempty := by
    by_contra empty
    have le : normalClosure (pairs E c i) ≤ (⊥ : Subgroup (K G)) := by
      apply normalClosure_le_normal
      rintro _ ⟨p,hp,q,hq,cp,cq,h⟩
      exact False.elim (empty ⟨p,(eq p).mpr ⟨hp,cp⟩⟩)
    rw [gen] at le
    apply nt
    apply bot_unique
    intro z hz
    have hz' : (⟨z,hz⟩ : K G) = 1 := mem_bot.mp (le (mem_top _))
    exact mem_bot.mpr (congrArg Subtype.val hz')
  obtain ⟨r,hr⟩ := ne
  let f : G → K G := fun z => if h : r⁻¹*z ∈ K G then ⟨r⁻¹*z,h⟩ else 1
  have val (z : G) (hz : z ∈ E) : (f z).val = r⁻¹*z := by
    simp only [f,dite_eq_left (e r ((eq r).mp hr).1 z hz)]
  let t := (s.erase r).image f
  refine ⟨t,?_,Finset.card_image_le.trans_lt (Finset.card_erase_lt_of_mem hr)⟩
  have mem (z : G) (hz : z ∈ s) : f z ∈ normalClosure (t : Set (K G)) := by
    by_cases h : z = r
    · subst z
      have fr : f r = 1 := Subtype.ext ((val r ((eq r).mp hr).1).trans (inv_mul_cancel r))
      rw [fr]
      exact one_mem _
    exact subset_normalClosure (Finset.mem_image.mpr ⟨z,Finset.mem_erase.mpr ⟨h,hz⟩,rfl⟩)
  apply top_unique
  refine gen.ge.trans (normalClosure_le_normal ?_)
  rintro z ⟨p,hp,q,hq,cp,cq,h⟩
  have rep : z = (f p)⁻¹ * f q := by
    apply Subtype.ext
    change z.val = (f p).val⁻¹ * (f q).val
    rw [← h,val p hp,val q hq]
    group
  rw [rep]
  exact mul_mem (inv_mem (mem p ((eq p).mpr ⟨hp,cp⟩))) (mem q ((eq q).mpr ⟨hq,cq⟩))

end Burnside.Fibers

end Burnside5
