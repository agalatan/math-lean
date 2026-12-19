-- burnside-5/Burnside5/Core/ShiftCentralizer.lean
import Burnside5.Core.Single
import Burnside5.Core.CommutingShifts

namespace Burnside5.Burnside.ShiftCentralizer
open Subgroup Triangle
variable {G : Type*} [Group G] {x t f : G}

private theorem span {u v z x : G} (p : Commute u z) (q : Commute v z)
    (hx : x ∈ closure ({u,v} : Set G)) : Commute x z := by
  have E : closure ({u,v} : Set G) ≤ centralizer ({z} : Set G) :=
    (closure_le _).mpr (Set.pair_subset_iff.mpr
      ⟨mem_centralizer_singleton_iff.mpr p,mem_centralizer_singleton_iff.mpr q⟩)
  exact mem_centralizer_singleton_iff.mp (E hx)

private theorem skip (h : Five G) (p : Commute x (cj x t)) :
    Commute x (cj x (t^2)) := by
  exact congrArg (Normalizer.N t x).subtype (isMulCommutative_iff.mp
    (Fibonacci.commuting_row h p) ⟨x,subset_closure (by simp)⟩
      ⟨Normalizer.c t x,subset_closure (by simp)⟩)

/-- Perturb a shift at a fixed intermediate point. -/
theorem midpoint (h : Five G) (p : Commute (cj x t) x) (q : Commute (cj x t) f) :
    Commute x (cj (cj x (t^2)) f) := by
  have g : cj x (t*f) = cj x t := by
    rw [show cj x (t*f) = cj (cj x t) f by unfold cj;group,cj_fix q]
  have z := skip h (show Commute x (cj x (t*f)) by rw [g];exact p.symm)
  rwa [show cj x ((t*f)^2) = cj (cj x (t^2)) f by
    rw [pow_two,show cj x (t*f*(t*f)) = cj (cj x (t*f)) (t*f) by unfold cj;group,g]
    rw [pow_two]
    unfold cj
    group] at z

private theorem left (h : Five G) (p : Commute (cj x t) x) (q : Commute (cj x t) f) :
    Commute (cj x (t^2)) (cj x f) := by
  have g := cj_comm (midpoint h p q.inv_right) f
  rw [show cj (cj (cj x (t^2)) f⁻¹) f = cj x (t^2) by unfold cj;group] at g
  exact g.symm

private theorem endpoints (h : Five G) (p : Commute (cj x t) x) {u v : G}
    (a : Commute (cj x t) u) (b : Commute (cj x t) v) :
    Commute (cj x u) (cj (cj x (t^2)) v) := by
  have g := cj_comm (midpoint h p (b.mul_right a.inv_right)) u
  rwa [show cj (cj (cj x (t^2)) (v*u⁻¹)) u = cj (cj x (t^2)) v by unfold cj;group] at g

private theorem close (h : Five G) (p : Commute (cj x t) x) {z : G}
    (a : Commute (cj x t) z) (b : Commute (cj x t) (cj z (t^2))) :
    Finite (closure ({x,z} : Set G)) := by
  let D := closure ({x,cj x z} : Set G)
  have gen (u v : G) (hu : Commute (cj x t) u)
      (hv : Commute (cj x t) (cj v (t^2))) :
      Commute (cj x u) (cj (cj x v) (t^2)) := by
    rw [show cj (cj x v) (t^2) = cj (cj x (t^2)) (cj v (t^2)) by unfold cj;group]
    exact endpoints h p hu hv
  have one : Commute (cj x t) (cj 1 (t^2)) := by simp [cj]
  have line (u : G) (hu : Commute (cj x t) u) (y : G) (hy : y ∈ D) :
      Commute (cj x u) (cj y (t^2)) := by
    have e (v : G) (hv : Commute (cj x t) (cj v (t^2))) :
        Commute (cj x v) (cj (cj x u) (t^2)⁻¹) := by
      have m := cj_comm (gen u v hu hv).symm (t^2)⁻¹
      rwa [show cj (cj (cj x v) (t^2)) (t^2)⁻¹ = cj x v by unfold cj;group] at m
    have e1 := e 1 one
    rw [show cj x 1 = x by simp [cj]] at e1
    have m := cj_comm (span e1 (e z b) hy).symm (t^2)
    rwa [show cj (cj (cj x u) (t^2)⁻¹) (t^2) = cj x u by unfold cj;group] at m
  have w : ∀ u ∈ D, ∀ v ∈ D, Commute u (cj v (t^2)) := by
    intro u hu v hv
    have o := line 1 (Commute.one_right _) v hv
    rw [show cj x 1 = x by simp [cj]] at o
    exact span o (line z a v hv) hu
  exact (Single.adjacent h x z).mp (CommutingShifts.pair h D (t^2) w x
    (subset_closure (by simp)) (cj x z) (subset_closure (by simp)))

/-- Every element centralizing a commuting conjugate of x forms a finite pair with x. -/
theorem finite (h : Five G) (x b t : G) (q : Commute (cj x t) b)
    (p : Commute (cj x t) x) : Finite (closure ({x,b} : Set G)) := by
  let z := cj x (cj x b)
  have a : Commute (cj x t) z := by
    have e := (q.inv_right.mul_right p).mul_right q
    exact (e.inv_right.mul_right p).mul_right e
  have g : Commute (cj x ((t^2)^2)) z := left h (skip h p.symm).symm (left h p q)
  have k := cj_comm g (t^2)
  rw [show cj (cj x ((t^2)^2)) (t^2) = cj x t by
    rw [show cj (cj x ((t^2)^2)) (t^2) = cj x (t^5*t) by unfold cj;group,h,one_mul]] at k
  exact (Single.adjacent h x b).mp ((Single.adjacent h x (cj x b)).mp (close h p a k))

end Burnside5.Burnside.ShiftCentralizer
