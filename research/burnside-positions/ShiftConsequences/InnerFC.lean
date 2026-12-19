-- codex-2f29. Two differences in any group, one in the ordinary free group.
import InnerMatches
import Burnside5.Core.FCNormal

namespace Burnside5.Burnside.InnerMatches
open Subgroup
variable {G : Type*} [Group G]

def diff (m n : G) (j h : ℕ) := (inner m n j)⁻¹ * inner m n (j+h)

theorem natural {H : Type*} [Group H] (f : G →* H) (m n : G) (j h : ℕ) :
    f (diff m n j h) = diff (f m) (f n) j h := by
  simp only [diff,inner,cm,cj,q,map_mul,map_inv,map_pow]

theorem translate (m n : G) (j k h : ℕ) :
    diff m (m^k * n) j h = diff m n (j+k) h := by
  have he : cj m (m^k * n) = cj m n := by unfold cj; group
  have e (i : ℕ) : q m (m^k * n) i = q m n (i+k) := by
    rw [q,q,pow_add,mul_assoc]
  simp only [diff,inner,he,e,show j+h+k = j+k+h by omega]

/-- The two differences normally generate a finite-index subgroup. -/
theorem finite_quotient (five : Five G) {m n : G} (gen : closure ({m,n} : Set G) = ⊤)
    (j k h : ℕ) (hk : k % 5 ≠ 0) (hh : h % 5 ≠ 0) :
    Finite (G ⧸ normalClosure ({diff m n j h,diff m n (j+k) h} : Set G)) := by
  let L := normalClosure ({diff m n j h,diff m n (j+k) h} : Set G)
  let f := QuotientGroup.mk' L
  have sur : Function.Surjective f := QuotientGroup.mk'_surjective L
  have eq (i : ℕ) (hi : diff m n i h ∈ L) :
      inner (f m) (f n) i = inner (f m) (f n) (i+h) := by
    have e : f (diff m n i h) = 1 := (QuotientGroup.eq_one_iff _).mpr hi
    rwa [natural,diff,inv_mul_eq_one] at e
  have fin := finite_of_matches (Residual.five_of_surjective five f sur) (f m) (f n) j k h hk hh
    (eq _ (subset_normalClosure (by simp))) (eq _ (subset_normalClosure (by simp)))
  rw [Residual.generated_of_surjective gen f sur] at fin
  exact Finite.of_surjective (⊤ : Subgroup (G ⧸ L)).subtype
    (fun z => ⟨⟨z,mem_top z⟩,rfl⟩)

/-- No restricted Burnside input or assumption on the FC-center. -/
theorem finite_of_fc (five : Five G) {m n : G} (gen : closure ({m,n} : Set G) = ⊤)
    (j k h : ℕ) (hk : k % 5 ≠ 0) (hh : h % 5 ≠ 0)
    (a : (conjugatesOf (diff m n j h)).Finite)
    (b : (conjugatesOf (diff m n (j+k) h)).Finite) : Finite G := by
  let s : Set G := {diff m n j h,diff m n (j+k) h}
  have e : Finite (normalClosure s) := by
    apply FC.finite_normalClosure (Residual.torsion_of_five five) (by simp [s])
    intro g hg
    rw [FC.finiteIndex_iff_finite_conjugates]
    simp only [s,Set.mem_insert_iff,Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact a
    · exact b
  exact (finite_iff_finite_and_finiteIndex (normalClosure s)).mpr
    ⟨e,finiteIndex_iff_finite_quotient.mpr (finite_quotient five gen j k h hk hh)⟩

private theorem image_fc (f : G →* G) (sur : Function.Surjective f) (z : G)
    (fc : (conjugatesOf z).Finite) : (conjugatesOf (f z)).Finite := by
  apply (fc.image f).subset
  intro b hb
  obtain ⟨a,rfl⟩ := isConj_iff.mp hb
  obtain ⟨g,rfl⟩ := sur a
  exact ⟨g*z*g⁻¹,isConj_iff.mpr ⟨g,rfl⟩,by simp only [map_mul,map_inv]⟩

/-- Only one difference of inner values is needed for the free pair. -/
theorem free_iff (j h : ℕ) (hh : h % 5 ≠ 0) :
    Finite Free.B ↔ (conjugatesOf (diff Free.x Free.y j h)).Finite := by
  constructor
  · intro _
    exact Set.toFinite _
  intro fc
  let f := Free.lift Free.five Free.x (Free.x * Free.y)
  have fx : f Free.x = Free.x := Free.lift_x _ _ _
  have fy : f Free.y = Free.x * Free.y := Free.lift_y _ _ _
  have sur : Function.Surjective f := by
    apply MonoidHom.range_eq_top.mp
    apply top_unique
    rw [← Free.generated]
    apply (closure_le _).mpr
    exact Set.pair_subset_iff.mpr
      ⟨⟨Free.x,fx⟩,⟨Free.x⁻¹ * Free.y,by rw [map_mul,map_inv,fx,fy,inv_mul_cancel_left]⟩⟩
  have g := image_fc f sur _ fc
  rw [natural,fx,fy,show Free.x * Free.y = Free.x^1 * Free.y by rw [pow_one],translate] at g
  exact finite_of_fc Free.five Free.generated j 1 h (by decide) hh fc g

#print axioms natural
#print axioms translate
#print axioms finite_quotient
#print axioms finite_of_fc
#print axioms free_iff
end Burnside5.Burnside.InnerMatches
