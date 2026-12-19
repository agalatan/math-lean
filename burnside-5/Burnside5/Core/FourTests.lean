-- Burnside5/Core/FourTests.lean
import Burnside5.Core.Escape

/-! No assumption that the shear descends to a marked quotient. -/
namespace Burnside.Edge
open Residual Subgroup Engel
variable {G : Type} [Group G] {x y : G}

def rel (x y : G) (i : ℕ) := cm (seq y x 5) (cj (cj (cj x y) y) ((cj x y)^i))
def four (x y : G) : Set G := Set.range (fun i : Fin 4 => rel x y i.val)

theorem norm4 (h : Five G) (p t u : G)
    (e : ∀ i : Fin 4, Commute u (cj p (t^i.val))) (k : ℤ) :
    Commute u (cj p (t^k)) := by
  have n : p*cj p t*cj p (t^2)*cj p (t^3)*cj p (t^4) = 1 := by
    calc
      _ = (p*t⁻¹)^5*t^5 := by
        unfold cj
        simp only [pow_succ,pow_zero,one_mul]
        group
      _ = 1 := by rw [h,h,one_mul]
  have e0 : Commute u p := by simpa [cj] using e 0
  have e1 : Commute u (cj p t) := by simpa using e 1
  have e2 : Commute u (cj p (t^2)) := e 2
  have e3 : Commute u (cj p (t^3)) := e 3
  have e4 := ((e0.mul_right e1).mul_right e2).mul_right e3
  rw [eq_inv_of_mul_eq_one_left n] at e4
  have hk : t^k = t^((k%5).toNat) := by
    rw [← zpow_natCast,Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (5:ℤ) ≠ 0))]
    conv => lhs; arg 2; rw [← Int.emod_add_mul_ediv k 5]
    rw [zpow_add,zpow_mul,show t^(5:ℤ) = 1 by exact_mod_cast h t,one_zpow,mul_one]
  rw [hk]
  have b : (k%5).toNat < 5 := by omega
  generalize (k%5).toNat = i at b ⊢
  interval_cases i
  · simpa [cj] using e0
  · simpa using e1
  · exact e2
  · exact e3
  · simpa only [inv_inv] using e4.inv_right

theorem finite_four (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (e : ∀ i : Fin 4, rel x y i.val = 1) : Finite G := by
  apply finite_from_orbit h gen (r:=0) (n:=4)
  apply C_iff.mpr
  rw [zpow_zero,mul_one]
  exact norm4 h _ _ _ (fun i => (cm_eq_one_iff.mp (e i)).symm)

theorem rel_map {D : Type} [Group D] (q : G →* D) (x y : G) (i : ℕ) :
    q (rel x y i) = rel (q x) (q y) i := by
  simp only [rel,cm,cj,map_mul,map_inv,map_pow,Engel.naturality]

theorem finite_rel [Finite G] (h : Five G) (x y : G) (i : ℕ) :
    rel x y i = 1 := by
  have e := (finite_data h x (twist x y i)).2.1
  have z : seq (twist x y i) x 5 = seq y x 5 := by
    have d : cm (twist x y i) x = cm y x := by unfold twist cm cj; group
    simp only [seq,d]
  rw [z,fix1,fix2,zpow_natCast] at e
  exact cm_eq_one_iff.mpr e.symm.eq

theorem inK (h : Five G) (x y : G) : four x y ⊆ K G := by
  rintro _ ⟨i,rfl⟩
  apply mem_K_iff_normal.mpr
  intro N _ _
  let q := QuotientGroup.mk' N
  have e := finite_rel (five_of_surjective h q (QuotientGroup.mk'_surjective N))
    (q x) (q y) i.val
  rw [← rel_map] at e
  exact (QuotientGroup.eq_one_iff _).mp e

theorem quotient_four (h : Five G) (gen : closure ({x,y} : Set G) = ⊤) :
    Finite (G ⧸ normalClosure (four x y)) := by
  let L := normalClosure (four x y)
  let q := QuotientGroup.mk' L
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective L
  apply finite_four (five_of_surjective h q sur) (generated_of_surjective gen q sur)
  intro i
  rw [← rel_map]
  exact (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (show rel x y i.val ∈ four x y from ⟨i,rfl⟩))

theorem ordinary_four (h : Five G) (gen : closure ({x,y} : Set G) = ⊤) :
    normalClosure (four x y) = K G := by
  have := finiteIndex_iff_finite_quotient.mpr (quotient_four h gen)
  exact le_antisymm (normalClosure_le_normal (inK h x y)) (K_le _)

theorem internal_four (h : Five G) (gen : closure ({x,y} : Set G) = ⊤) :
    normalClosure ((K G).subtype ⁻¹' four x y) = ⊤ := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have := (PC.residual_bound_of_step PC.step h gen).1
  apply (JI.ambient_iff_internal h _).mp
  have e : (K G).subtype '' ((K G).subtype ⁻¹' four x y) = four x y := by
    refine Set.image_preimage_eq_of_subset ?_
    intro z hz
    exact ⟨⟨z,inK h x y hz⟩,rfl⟩
  rw [e]
  exact quotient_four h gen

end Burnside.Edge
#print axioms Burnside.Edge.finite_four
#print axioms Burnside.Edge.ordinary_four
#print axioms Burnside.Edge.internal_four
