-- Burnside5/Core/Bridge.lean
import Burnside5.Core.Recover
import Burnside5.Core.LocalProof
import Burnside5.Core.DConclusion
import Burnside5.Core.RowConclusion

namespace Burnside5

namespace Burnside
open Subgroup Residual Recover Words
universe u
variable {G : Type u} [Group G] {x y : G}

theorem Rigid.pair (rigid : Rigid G) (gen : closure ({x,y} : Set G) = ⊤)
    (z : G) (hx : cm z x = 1) (hy : cm z y = 1) : z = 1 := by
  have hc : closure ({x,y} : Set G) ≤ centralizer ({z} : Set G) := by
    refine (closure_le _).mpr ?_
    intro a ha
    apply mem_centralizer_singleton_iff.mpr
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · exact (Square.cm_eq_one.mp hx).symm
    · exact (Square.cm_eq_one.mp hy).symm
  rw [gen] at hc
  apply rigid ⊤
  exact fun a ha => Square.cm_eq_one.mpr (mem_centralizer_singleton_iff.mp (hc ha)).symm

theorem row_consequence (five : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (lift : PairLifts x y) (rigid : Rigid G) (law : Law.Holds G) :
    Ac x y = 1 ∧ cm (T x y) x = 1 := by
  have cond := Split.extract five law
  have hd := trivial_d five cond gen (Normalizer.indexJ five x y).1 rigid
  have hl := trivial_L five gen lift cond rigid hd
  obtain ⟨s, sx, sy⟩ := (lift.square gen).swap
  obtain ⟨t, tx, ty⟩ := (lift.square gen).shear
  obtain ⟨r, rx, ry⟩ := lift.rho five gen
  obtain ⟨g, gx, gy⟩ := lift.sigma five gen
  have ha := (Input.L_iff_A five x y (Rigid.pair rigid gen) s t sx sy tx ty).mp hl
  have ha' := congrArg r ha
  rw [Input.map_A, rx, ry, map_one] at ha'
  have row := Local.local_row (TC.endpoints _) five x y ha ha'
  have ht := Row.final five x y row r g s rx ry gx gy sx sy (lift.shears gen)
    (Row.kill five gen rigid) (cond.kill x y)
  obtain ⟨_, hc, rot, comm⟩ := row
  exact ⟨Square.cm_eq_one.mpr (comm _ hc _ (rot _ hc) _ hc), ht⟩

theorem rigid_collapse (idx : Square.ThreeIndices.{u})
    (five : Five G) (gen : closure ({x,y} : Set G) = ⊤) (lift : PairLifts x y)
    (rigid : Rigid G) (law : Law.Holds G) : cm x y = 1 := by
  obtain ⟨hac,htx⟩ := row_consequence five gen lift rigid law
  have orb := triangle_orbit five gen lift hac htx
  have hS := Square.class_of_tables idx five orb
  have := (Square.six_index five gen).1
  exact Square.finish (lift.square gen) hS hac (rigid (closure (Square.six x y)))

end Burnside

end Burnside5
