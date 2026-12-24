import Position
import Bridge

namespace Burnside5.Burnside.Last.Compression
open Subgroup Triangle Residual FortyTwo PC
variable {G : Type} [Group G]

def test (a b : G) := cm (cm (near a b) b) (near a b)

theorem test_iff (a b : G) : test a b = 1 ↔ Commute (cj (near a b) b) (near a b) := by
  rw [test,cm_one_iff]
  generalize near a b = u
  constructor
  · intro h
    simpa only [cm,mul_inv_cancel_left] using (Commute.refl u).mul_left h
  · intro h
    exact (Commute.refl u).inv_left.mul_left h

private theorem close_r {a b k : G} (ha : Commute k a) (hb : Commute k b) :
    Commute k (r a b) := by
  unfold r
  repeat' first | exact ha | exact hb | exact ha.inv_right | exact hb.inv_right | apply Commute.mul_right

set_option maxHeartbeats 3500000 in
/-- Only under finiteness. No marked table supplied by the caller. -/
theorem finite_test [Finite G] (h : Five G) (a b : G) : test a b = 1 := by
  obtain ⟨_,_,tw,sq⟩ := finite_near h a b
  have aux : cm (near a b) (b^2) = (cm (near a b) b)^2 * cm (cm (near a b) b) b := by
    simp only [pow_two,cm,cj]
    group
  rw [tw,sq] at aux
  have e : (cm (near a b) b)^2 = (z32 a b)^3 * (z a b ^ 3)⁻¹ := by
    rw [aux,mul_inv_cancel_right]
  obtain ⟨g,rfl,rfl,_,_,m⟩ := Good.of_finite PC.step G h a b
  obtain ⟨e32,_,ez⟩ := chain m
  have cc (i j : ℕ) (lt : j < i) (empty : entry i j = []) : Commute (g i) (g j) := by
    rw [← cm_one_iff,m i j lt,empty]
    rfl
  have s (i j k : ℕ) (lt : j < i) (row : entry i j = [k]) : cm (g i) (g j) = g k := by
    rw [m i j lt,row,vcons,show value g [] = 1 from rfl,mul_one]
  have c2 : Commute ((cm (near (g 1) (g 2)) (g 2))^2) (near (g 1) (g 2)) := by
    rw [e,e32,ez,near,s 2 1 3 (by decide) (by decide +kernel),
        s 3 1 4 (by decide) (by decide +kernel)]
    exact ((close_r (cc 32 3 (by decide) (by decide +kernel))
      (cc 32 4 (by decide) (by decide +kernel))).pow_left 3).mul_left
      ((close_r (cc 34 3 (by decide) (by decide +kernel))
      (cc 34 4 (by decide) (by decide +kernel))).pow_left 3).inv_left
  have c := c2.pow_left 3
  rw [← pow_mul,show 2*3=5+1 by decide,pow_succ,h,one_mul] at c
  exact cm_one_iff.mpr c

theorem finite_short [Finite G] (h : Five G) (a b : G) : cm (near a b) (short a b) = 1 := by
  obtain ⟨f,g,_⟩ := finite_near h a b
  have c := f.mul_right g
  simp only [cm,mul_inv_cancel_left] at c
  exact cm_one_iff.mpr ((f.mul_right c.inv_right).mul_right f)

open Free

theorem indexed_near : (normalClosure ({near x y} : Set B)).FiniteIndex := by
  let L := normalClosure ({near x y} : Set B)
  let f := QuotientGroup.mk' L
  have sur : Function.Surjective f := QuotientGroup.mk'_surjective L
  have hz : near (f x) (f y) = 1 := by
    rw [← near_natural]
    exact (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_singleton _))
  have fin := finite_of_near (x := f x) (y := f y) (five_of_surjective five f sur)
    (by rw [hz]; exact Commute.one_left _) (by rw [hz]; exact Commute.one_left _)
  rw [generated_of_surjective generated f sur] at fin
  exact finiteIndex_iff_finite_quotient.mpr
    (Finite.of_surjective (⊤ : Subgroup (B ⧸ L)).subtype (fun z => ⟨⟨z,mem_top z⟩,rfl⟩))

theorem shear_positions (e : test x y = 1) (a b : G) (h : Five G) (i : ℕ) :
    Commute (cj (near a b) (a^i*b)) (near a b) := by
  have hp : cm (a^i*b) a = cm b a := by
    have eq := (Commute.refl a).pow_left i
    unfold cm cj
    rw [mul_inv_rev, mul_assoc b⁻¹, ← mul_assoc (a^i)⁻¹, ← mul_assoc (a^i)⁻¹, eq.inv_left.inv_right.eq]
    group
  have hn : near a (a^i*b) = near a b := by rw [near,hp]; rfl
  have p := ((test_iff _ _).mp e).map (lift h a (a^i*b))
  rw [near_natural,show lift h a (a^i*b) (cj (near x y) y) =
      cj (near a (a^i*b)) (a^i*b) by
        simp only [cj,map_mul,map_inv,near_natural,lift_x,lift_y],lift_x,lift_y,hn] at p
  exact p

theorem finite_of_182 (pos : Positions) (e : test x y = 1) : Finite B := by
  obtain ⟨H,mem,fin⟩ := pos B five ⟨x,y,generated⟩ _ _ indexed_near indexed_near (Commute.refl _)
  have hy : y ∈ H := mem _ ((test_iff _ _).mp e)
  have hxy : x*y ∈ H := mem _ (by simpa using shear_positions e x y five 1)
  apply fin
  apply top_unique
  rw [← generated]
  exact (closure_le _).mpr (Set.pair_subset_iff.mpr
    ⟨by simpa using H.mul_mem hxy (H.inv_mem hy),hy⟩)

theorem reduce_182 (pos : Positions) :
    test x y = 1 ↔ cm (near x y) (short x y) = 1 := by
  constructor
  · intro e
    have := finite_of_182 pos e
    exact finite_short five x y
  · intro e
    have := finite_of_76 pos e
    exact finite_test five x y

theorem infinite_of_failure (ne : test x y ≠ 1) : Infinite B :=
  ⟨fun _h => ne (finite_test five x y)⟩

#print axioms finite_test
#print axioms finite_short
#print axioms indexed_near
#print axioms shear_positions
#print axioms finite_of_182
#print axioms reduce_182
#print axioms infinite_of_failure
end Burnside5.Burnside.Last.Compression
