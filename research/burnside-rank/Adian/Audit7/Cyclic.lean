import Audit7.LawCut

namespace Wheel125.LawCut
open BurnsideFrontier Subgroup

variable {P : Type*} [Group P]

def marked (f : P →* Burnside25) (t : P) :=
  closure (insert t (f.ker : Set P))

theorem image (f : P →* Burnside25) (t : P) :
    marked f t ≤ (zpowers (f t)).comap f := by
  rw [marked,closure_le]
  rintro a (rfl|ha)
  · exact mem_zpowers _
  · have e : f a = 1 := ha
    rw [SetLike.mem_coe,mem_comap,e]
    exact one_mem _

theorem finite_mark (f : P →* Burnside25) (t : P)
    (test : f t = Fifty.test b25A b25B)
    (full : marked f t ≤ cut true (marked f t)) : Finite Burnside25 := by
  have le : cut true (marked f t) ≤ f.ker := by
    rw [cut,closure_le]
    rintro _ (⟨a,ha,b,hb,rfl⟩|⟨_,a,_,rfl⟩)
    · obtain ⟨i,hi⟩ := (show f a ∈ zpowers (f t) from image f t ha)
      obtain ⟨j,hj⟩ := (show f b ∈ zpowers (f t) from image f t hb)
      change f (a*b*a⁻¹*b⁻¹) = 1
      rw [map_mul,map_mul,map_mul,map_inv,map_inv,← hi,← hj]
      group
    · change f (a^5) = 1
      rw [map_pow,burnside25_exponent_five]
  apply Fifty.ordinary
  rw [← test]
  exact le (full (subset_closure (Set.mem_insert _ _)))

/-- The host assumptions concern only its finite quotient kernel
and the indicated map to B. The forward implication uses the kernel
assumptions. The converse only needs the image of the marked word. -/
theorem detection (K : Subgroup P) (perfect : K ≤ cut true K)
    (f : P →* Burnside25) (le : f.ker ≤ K) (t : P) (mem : t ∈ K)
    (test : f t = Fifty.test b25A b25B) :
    Infinite Burnside25 ↔ ¬ marked f t ≤ cut true (marked f t) := by
  constructor
  · intro hinf h
    have : Finite Burnside25 := finite_mark f t test h
    exact hinf.false
  · intro h
    refine ⟨fun _ => ?_⟩
    have d := finite_kills true K perfect f burnside25_exponent_five
    have e : marked f t = K := by
      apply le_antisymm
      · rw [marked,closure_le]
        rintro a (rfl|ha)
        · exact mem
        · exact le ha
      · intro a ha
        exact subset_closure (Or.inr (show a ∈ (f.ker : Set P) from d ha))
    exact h (by rw [e]; exact perfect)

#print axioms finite_mark
#print axioms detection
end Wheel125.LawCut
