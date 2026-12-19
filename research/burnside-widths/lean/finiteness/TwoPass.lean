-- TwoPass.lean
import PalindromeStep
open Burnside Subgroup
namespace PalindromeStep
variable {G : Type*} [Group G]

theorem fixed_second (h : Five G) (d t : G) (hh : cm (cm d t) t = 1) :
    Commute (pal d t) t := by
  let e := cm d t
  have he : Commute e t := Triangle.cm_one_iff.mp hh
  have e0 : e=(cj t d)⁻¹*t := by unfold e cm cj; group
  have adj : Commute t (cj t d) := by
    have H := (he.mul_left (Commute.refl t).inv_left).inv_left
    rw [e0, mul_inv_cancel_right,inv_inv] at H
    exact H.symm
  have row := isMulCommutative_iff.mp (Fibonacci.commuting_row h adj)
  have L (w : G) (hw : w ∈ Normalizer.N d t) : Commute w t :=
    congrArg Subtype.val (row ⟨w,hw⟩ ⟨t,subset_closure (by simp)⟩)
  have e1 : d^2*e*(d^2)⁻¹ = (cj t (d^4))⁻¹ * cj t (d^3) := by
    rw [e0,Collisions.four h,show d^3=(d^2)⁻¹ by
      rw [←mul_eq_one_iff_eq_inv,←pow_add]; exact h d]
    unfold cj
    group
  have e2 : d^4*e*(d^4)⁻¹ = (cj t (d^2))⁻¹ * cj t d := by
    rw [e0,Collisions.four h]
    unfold cj
    group
  have eg : pal d t = (d^2*e*(d^2)⁻¹) * (d^4*e*(d^4)⁻¹) := by
    calc
      _ = (d^2*e*(d^2)⁻¹) * (d^4*e*(d^4)⁻¹) * d^5 := by
        unfold pal e cm
        simp only [pow_succ,pow_zero,one_mul]; group
      _ = _ := by rw [h,mul_one]
  rw [eg,e1,e2]
  apply L
  apply mul_mem <;> apply mul_mem
  · exact inv_mem (subset_closure (by simp [Normalizer.e]))
  · exact subset_closure (by simp [Normalizer.f])
  · exact inv_mem (subset_closure (by simp [Normalizer.c]))
  · exact subset_closure (by simp [Normalizer.b])

theorem twice {H : Type} [Group H] (h : Five H) (y t : H) :
    Finite (closure ({y,t} : Set H)) ↔ Commute (defect (defect y t) t) t := by
  constructor
  · intro f
    exact fixed_second h (cm (defect y t) t) t ((test h y t).mp f)
  · intro h'
    apply (descent h y t).mp
    apply (descent h _ t).mp
    exact Engel.finite_of_zero h (n:=1) (Triangle.cm_one_iff.mpr h')

#print axioms fixed_second
#print axioms twice
end PalindromeStep
