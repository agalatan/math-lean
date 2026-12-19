-- Burnside5/Core/GenDirect.lean
import Burnside5.Core.DiagonalLift
import Burnside5.Core.GenLaw
import Burnside5.Core.GenFinish

namespace Burnside5

/-! A direct proof needing only the modified lift through the FC quotient. -/
namespace Burnside.GenLaw
open Subgroup Residual FC
variable {G : Type*} [Group G] {x y : G}

section
variable [Group.FG G]

private theorem pair_projection (five : Five G) (lift : PairLifts x y)
    {a b : G} (gen : closure ({a,b} : Set G) = ⊤) :
    let π := QuotientGroup.mk' (radical G)
    ∃ f : (G ⧸ radical G) →* (G ⧸ radical G), f (π x) = π a ∧ f (π y) = π b := by
  let π := QuotientGroup.mk' (radical G)
  obtain ⟨α,hx,hy⟩ := lift a b gen
  have sur : Function.Surjective α := by
    apply MonoidHom.range_eq_top.mp
    exact top_of_contains_pair gen _ ⟨x,hx⟩ ⟨y,hy⟩
  have h := (QuotientGroup.mk'_surjective (radical G)).comp sur
  have hk := radical_le_ker (five_of_surjective five π (QuotientGroup.mk'_surjective _))
    (FC.rigid five) (π.comp α) h
  exact ⟨QuotientGroup.lift (radical G) (π.comp α) hk,congrArg π hx,congrArg π hy⟩

private theorem modified_projection (five : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (lift : PairLifts x y) :
    let π := QuotientGroup.mk' (radical G)
    Commute (V (π x) (π y)) (π y) →
    Commute (V (π x) (π y)) (Words.c (π x) (π y)) →
      ∃ f : (G ⧸ radical G) →* (G ⧸ radical G),
        f (π x) = π x * V (π x) (π y) ∧ f (π y) = π y := by
  intro π hy hc
  have shift : π (V x y) = V (π x) (π y) := by
    simp only [V, Words.c, cm, cj, map_inv, map_mul]
  have zero : Group.Abelianization.of (V x y) = 1 := by
    simp [V,cm,cj]
  have hg : closure ({x * V x y,y} : Set G) = ⊤ := by
    apply FC.lift_subgroup five
    · rw [MonoidHom.map_closure, Set.image_pair]
      change closure ({π (x * V x y),π y} : Set (G ⧸ radical G)) = ⊤
      rw [map_mul,shift]
      exact modified_generates (generated_of_surjective gen π (QuotientGroup.mk'_surjective _)) hy hc
    · have h : (closure ({x * V x y,y} : Set G)).map Group.Abelianization.of = ⊤ := by
        rw [MonoidHom.map_closure, Set.image_pair,map_mul,zero,mul_one]
        exact generated_of_surjective gen _ (Group.Abelianization.surjective_of G)
      rw [← Group.Abelianization.ker_of, ← Subgroup.comap_map_eq, h, Subgroup.comap_top]
  obtain ⟨f,hx,hf⟩ := pair_projection five lift hg
  exact ⟨f, hx.trans ((map_mul π x _).trans (congrArg (π x * ·) shift)), hf⟩
end

theorem finite_marked_FC (five : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (lift : PairLifts x y) (law : Words.omega x y ∈ radical G) : Finite G := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  let π := QuotientGroup.mk' (radical G)
  have gen' := generated_of_surjective gen π (QuotientGroup.mk'_surjective _)
  have five' := five_of_surjective five π (QuotientGroup.mk'_surjective _)
  have rig := FC.rigid five
  have basis : BasisMaps (π x) (π y) := by
    intro a b p
    obtain ⟨i,j,h,rfl,rfl⟩ := basis_preimage π (QuotientGroup.mk'_surjective _) p
    exact pair_projection five lift (basis_generates five gen h)
  have hw : Words.omega (π x) (π y) = 1 := by
    rw [← Law.map_omega]
    exact (QuotientGroup.eq_one_iff _).mpr law
  obtain ⟨ha,ht⟩ := row_pair five' gen' basis rig hw
  have orb := orbit_of_basis basis (modified_projection five gen lift) ha ht
  have sq := Square.class_of_tables TC.indices five' orb
  have := (Square.six_index five' gen').1
  exact FC.finite_of_trivial (FC.trivial_of_commute rig gen'
    (Square.finish basis.square sq ha (rig (closure (Square.six (π x) (π y))))))

theorem generated_law_direct (five : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (law : ∀ a b : G, closure ({a,b} : Set G) = ⊤ → Words.omega a b = 1) : Finite G := by
  have : Finite (diagonal G) := finite_marked_FC (five_diagonal five) (generated G)
    (pair_lifts G) (by rw [diagonal_law law]; exact Subgroup.one_mem _)
  let p : Index G := ⟨(x,y),gen⟩
  exact Finite.of_surjective (coordinate p) (onto p)

end Burnside.GenLaw

end Burnside5
