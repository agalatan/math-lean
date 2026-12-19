-- Burnside5/Core/Recover.lean
import Burnside5.Core.Generate
import Burnside5.Core.Split
import Burnside5.Core.Transitions
import Burnside5.Core.Law

namespace Burnside5

namespace Burnside.Recover
open Subgroup Words Residual
variable {G : Type*} [Group G]

def Rigid (G : Type*) [Group G] : Prop :=
  ∀ (H : Subgroup G) [H.FiniteIndex] (z : G), (∀ a ∈ H, cm z a = 1) → z = 1

theorem trivial_d (five : Five G) (t : Split.Conditions G)
    {x y : G} (gen : closure ({x,y} : Set G) = ⊤)
    (bound : (Normalizer.J x y).IsFiniteRelIndex (Normalizer.N x y))
    (kill : Rigid G) : d x y = 1 := by
  have := Normalizer.finiteIndex five x y (d x y) gen bound (Split.pairs five t x y)
    ((Split.recurrence five t.sL x y).trans (t.sd x y))
  apply kill (centralizer ({d x y} : Set G))
  intro a ha
  exact Square.cm_eq_one.mpr (mem_centralizer_singleton_iff.mp ha).symm

theorem q_comm {x y : G} (hd : d x y = 1) : Commute (Q x y) y := by
  have eq {a b : G} (e : cj a b = 1) : a = 1 := by
    calc
      a = cj (cj a b) b⁻¹ := by unfold cj; group
      _ = 1 := by rw [e]; simp [cj]
  exact Square.cm_eq_one.mp (eq (eq hd))

theorem all_l (five : Five G) {x y : G}
    (gen : closure ({x,y} : Set G) = ⊤) (lift : PairLifts x y)
    (t : Split.Conditions G) (hd : d x y = 1) :
    let a := L x y
    Commute a y ∧ Commute (cj a x) y ∧ Commute (cj a (x^2)) y ∧
    Commute (cj a (x^2)⁻¹) y ∧ Commute (cj a x⁻¹) y := by
  obtain ⟨r,rx,ry⟩ := lift.rho five gen
  have rL : r (L x y) = L x y := by rw [Input.map_L,rx,ry,t.rL]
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
    (gen : closure ({x,y} : Set G) = ⊤) (lift : PairLifts x y)
    (t : Split.Conditions G) (kill : Rigid G) (hd : d x y = 1) :
    L x y = 1 := by
  obtain ⟨ha,hb,hc,hf,he⟩ := all_l five gen lift t hd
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

theorem on_quotient {B : Type*} [Group B] {x y : B} (free : ∀ a b : B, ∃ f : B →* B,
    f x = a ∧ f y = b) (eq : Words.omega x y = 1)
    (π : B →* G) (surj : Function.Surjective π) : Law.Holds G := by
  intro u v
  obtain ⟨a,rfl⟩ := surj u
  obtain ⟨b,rfl⟩ := surj v
  obtain ⟨f,fx,fy⟩ := free a b
  have e := congrArg (π.comp f) eq
  rwa [Law.map_omega,MonoidHom.comp_apply,MonoidHom.comp_apply,fx,fy,map_one] at e

end Burnside.Recover

end Burnside5
