-- Burnside5/Core/GenLaw.lean
import Burnside5.Core.GenSplit
import Burnside5.Core.Bridge
import Burnside5.Core.SquareProof

namespace Burnside5

/-! The row argument using only changes of basis. -/
namespace Burnside.GenLaw
open Subgroup Words Residual Recover
variable {G : Type*} [Group G]

def BasisLifts (x y : G) : Prop :=
  ∀ {u v : G}, Triangle.Basis x y u v → ∃ f : G →* G, f x = u ∧ f y = v

theorem BasisLifts.shears {x y : G} (lift : BasisLifts x y) (m : ℕ) :
    ∃ t : G →* G, t x = x ∧ t y = x^m * y := by
  apply lift
  induction m with
  | zero => rw [pow_zero, one_mul]; exact .start
  | succ n ih => rw [pow_succ', mul_assoc]; exact ih.shear

theorem trivial_d (five : Five G)
    {x y : G} (t : Cond x y) (gen : closure ({x,y} : Set G) = ⊤)
    (bound : (Normalizer.J x y).IsFiniteRelIndex (Normalizer.N x y))
    (kill : Rigid G) : d x y = 1 := by
  have := Normalizer.finiteIndex five x y (d x y) gen bound (pairs five t)
    ((recurrence five t).trans (t.sd .start))
  apply kill (centralizer ({d x y} : Set G))
  intro a ha
  exact Square.cm_eq_one.mpr (mem_centralizer_singleton_iff.mp ha).symm

theorem all_l (five : Five G) {x y : G}
    (lift : BasisLifts x y)
    (t : Cond x y) (hd : d x y = 1) :
    let a := L x y
    Commute a y ∧ Commute (cj a x) y ∧ Commute (cj a (x^2)) y ∧
    Commute (cj a (x^2)⁻¹) y ∧ Commute (cj a x⁻¹) y := by
  obtain ⟨r,rx,ry⟩ := lift (.square .start)
  have rL : r (L x y) = L x y := by rw [Input.map_L,rx,ry,t.rL .start]
  have f {a : G} (ha : Commute a y) : Commute (r a) y := by
    simpa only [ry] using ha.map r
  let a := L x y
  have ra : r a = a := rL
  have rc (b : G) : r (cj a b) = cj a (r b) := by simp [cj,ra]
  have q0 : Commute (cj a (x^2) * a⁻¹ * (cj a x⁻¹)⁻¹) y := q_comm hd
  have q1 := f q0
  rw [map_mul,map_mul,rc,map_pow,rx,fourth five,map_inv,ra,map_inv,rc,map_inv,rx] at q1
  have q3 := f q1
  simp only [map_mul,map_inv,rc,map_pow,rx,ra,fourth five,inv_inv] at q3
  have q2 := f q3
  simp only [map_mul,map_inv,rc,map_pow,rx,ra,fourth five,inv_inv] at q2
  have m {z : G} (e : Commute z y) : z ∈ centralizer ({y} : Set G) :=
    mem_centralizer_singleton_iff.mpr e
  have e := Generate.recover five x a (centralizer ({y} : Set G))
    (m q0) (m q1) (m q2) (m q3)
  simpa only [mem_centralizer_singleton_iff] using e

theorem trivial_L (five : Five G) {x y : G}
    (gen : closure ({x,y} : Set G) = ⊤) (lift : BasisLifts x y)
    (t : Cond x y) (kill : Rigid G) (hd : d x y = 1) :
    L x y = 1 := by
  obtain ⟨ha,hb,hc,hf,he⟩ := all_l five lift t hd
  have move (a : G) (hh : Commute (cj (L x y) a) y) : Commute (cj y a⁻¹) (L x y) := by
    have e := Triangle.cj_comm hh.symm a⁻¹
    rwa [show cj (cj (L x y) a) a⁻¹ = L x y by unfold cj; group] at e
  have h1 := move _ he
  have h2 := move _ hf
  rw [inv_inv] at h1 h2
  have hn : Normalizer.N x y ≤ centralizer ({L x y} : Set G) := by
    refine (closure_le _).mpr ?_
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    apply mem_centralizer_singleton_iff.mpr
    rcases hz with rfl|rfl|rfl|rfl|rfl
    · exact ha.symm
    · exact h1
    · exact h2
    · rw [Normalizer.f, Split.cube five]
      exact move _ hc
    · rw [Normalizer.e, show x ^ 4 = x⁻¹ from by
          apply eq_inv_of_mul_eq_one_left; rw [← pow_succ]; exact five x]
      exact move _ hb
  have := Normalizer.finiteN five x y gen
  apply kill (Normalizer.N x y)
  exact fun a e => Square.cm_eq_one.mpr (mem_centralizer_singleton_iff.mp (hn e)).symm

theorem row_pair {x y : G} (five : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (lift : ∀ {u v : G}, Triangle.Basis x y u v → ∃ f : G →* G, f x = u ∧ f y = v)
    (rigid : Recover.Rigid G) (hw : Words.omega x y = 1) :
    Words.Ac x y = 1 ∧ cm (Words.T x y) x = 1 := by
  have law : OrbitLaw x y := by
    intro u v p
    obtain ⟨f,fx,fy⟩ := lift p
    have e := congrArg f hw
    rwa [Law.map_omega, fx, fy, map_one] at e
  have cond := extract five law
  have hd := trivial_d five cond gen (Normalizer.indexJ five x y).1 rigid
  have hl := trivial_L five gen lift cond rigid hd
  obtain ⟨s, sx, sy⟩ := lift (.swap .start)
  obtain ⟨t, tx, ty⟩ := lift (.shear .start)
  obtain ⟨r, rx, ry⟩ := lift (.square .start)
  obtain ⟨g, gx, gy⟩ := lift (.swap (.square (.swap .start)))
  have ha := (Input.L_iff_A five x y (Rigid.pair rigid gen) s t sx sy tx ty).mp hl
  have ha' := congrArg r ha
  rw [Input.map_A, rx, ry, map_one] at ha'
  have row := Local.local_row (TC.endpoints _) five x y ha ha'
  have ht := Row.final five x y row r g s rx ry gx gy sx sy (BasisLifts.shears lift)
    (Row.kill five gen rigid) (cond.kill .start)
  obtain ⟨_, hc, rot, comm⟩ := row
  exact ⟨Square.cm_eq_one.mpr (comm _ hc _ (rot _ hc) _ hc), ht⟩

theorem rigid_collapse {a b : G} (five : Five G) (gen : closure ({a,b} : Set G) = ⊤)
    (lift : PairLifts a b) (rigid : Rigid G) (hw : Words.omega a b = 1) : cm a b = 1 := by
  obtain ⟨hac,htx⟩ := row_pair five gen
    (fun p => lift _ _ (basis_generates five gen p)) rigid hw
  have orb := triangle_orbit five gen lift hac htx
  have hS := Square.class_of_tables TC.indices five orb
  have := (Square.six_index five gen).1
  exact Square.finish (lift.square gen) hS hac (rigid (closure (Square.six a b)))

end Burnside.GenLaw

end Burnside5
