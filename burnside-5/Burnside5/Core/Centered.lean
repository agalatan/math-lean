-- Burnside5/Core/Centered.lean
import Burnside5.Core.FortyTwo

/-! A single mixed Engel equation at a marked pair forces class at most four. -/
namespace Burnside.Centered
open Subgroup Reversal FortyTwo
variable {G : Type*} [Group G]

def D (s t : G) := cm (cm (cm s t⁻¹) t) s

def tOf (a b : G) := b⁻¹*a*a
def sOf (a b : G) := tOf a b * a

private theorem turn (u v : G) : Commute u v ↔ Commute (u*v*u) u := by
  constructor
  · intro h
    exact ((Commute.refl u).mul_left h.symm).mul_left (Commute.refl u)
  · intro h
    have e := h.eq
    apply mul_right_cancel (b:=u)
    apply mul_left_cancel (a:=u)
    simpa only [mul_assoc] using e.symm

private theorem inverse (u v : G) : Commute u⁻¹ v⁻¹ ↔ Commute u v := by
  constructor
  · intro h
    simpa only [inv_inv] using h.inv_left.inv_right
  · intro h
    exact h.inv_left.inv_right

private theorem conj (g u v : G) :
    Commute u v ↔ Commute (g*u*g⁻¹) (g*v*g⁻¹) := by
  change Commute u v ↔ Commute ((MulAut.conj g) u) ((MulAut.conj g) v)
  constructor
  · intro h
    exact h.map _
  · intro h
    exact (MulAut.conj g).injective (by rw [map_mul,map_mul,h.eq])

private theorem sq (h : Five G) (a : G) : a*a = a⁻¹*a⁻¹*a⁻¹ := by
  apply mul_right_cancel (b:= a*a*a)
  rw [show (a*a)*(a*a*a) = a^5 by simp only [pow_succ,pow_zero,one_mul,mul_assoc],h]
  group

set_option maxHeartbeats 2400000 in
theorem transform (h : Five G) (a b : G) :
    r a b = 1 ↔ D (sOf a b) (tOf a b) = 1 := by
  let u := a*b*a
  let v := b⁻¹*a*b⁻¹
  have p : a*u*a⁻¹ = (sOf a b)⁻¹ := by
    unfold u sOf tOf
    rw [show a*(a*b*a)*a⁻¹ = a*a*b by group, sq h a]
    group
  have q : a*(u*v*u)*a⁻¹ = (cm (cm (sOf a b) (tOf a b)⁻¹) (tOf a b))⁻¹ := by
    unfold u v sOf tOf cm cj
    rw [show a*(a*b*a*(b⁻¹*a*b⁻¹)*(a*b*a))*a⁻¹ =
      a*a*(b*a*b⁻¹*a*b⁻¹*a*b) by group, sq h a]
    group
  rw [commutation,turn,conj a,q,p,inverse,D,Triangle.cm_one_iff]

theorem back (h : Five G) (s t : G) :
    D s t = 1 ↔ Axis.w true (t⁻¹*s) ((t⁻¹*s)^2*t⁻¹) = 1 := by
  let a := t⁻¹*s
  let b := a^2*t⁻¹
  have ht : tOf a b = t := by unfold b tOf; group
  have hs : sOf a b = s := by unfold sOf; rw [ht]; unfold a; group
  have he := transform h a b
  rw [ht,hs] at he
  have er := to_rev a (a⁻¹*b)
  have ea := axis a (a⁻¹*b)
  rw [mul_inv_cancel_left] at er ea
  exact he.symm.trans (er.trans ea.symm)

theorem class_four (h : Five G) {s t : G} (gen : closure ({s,t} : Set G) = ⊤)
    (e : D s t = 1) : (⊤ : Subgroup G).lowerCentralSeries 4 = ⊥ := by
  refine Axis.class_bound h ?_ ((back h s t).mp e)
  let a := t⁻¹*s
  let b := a^2*t⁻¹
  let H := closure ({a,b} : Set G)
  have ha : a ∈ H := subset_closure (Set.mem_insert _ _)
  have hb : b ∈ H := subset_closure (by simp)
  have ht : t ∈ H := by
    have v := H.mul_mem (H.inv_mem hb) (H.pow_mem ha 2)
    rwa [show b⁻¹*a^2=t by unfold b; group] at v
  have hs : s ∈ H := by
    have v := H.mul_mem ht ha
    rwa [show t*a=s by unfold a; group] at v
  have sub : closure ({s,t} : Set G) ≤ H := (closure_le H).mpr (Set.pair_subset_iff.mpr ⟨hs,ht⟩)
  rw [gen] at sub
  exact top_unique sub

variable {H : Type} [Group H]
theorem criterion (h : Five H) (x y : H) :
    Finite (closure ({x,y} : Set H)) ↔
      D (sOf (cm y x) (cj (cm y x) x)) (tOf (cm y x) (cj (cm y x) x)) = 1 := by
  rw [pair_iff h,expansion, transform h]

end Burnside.Centered

#print axioms Burnside.Centered.transform
#print axioms Burnside.Centered.class_four
#print axioms Burnside.Centered.criterion
