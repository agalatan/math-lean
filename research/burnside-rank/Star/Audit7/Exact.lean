-- codex-2f29
import Audit7.Model
namespace Wheel125.Slots
open BurnsideFrontier Subgroup Wheel125.DirectStar Wheel125.Polygon Wheel125.Row

theorem small : H = axis.comap π := by
  apply le_antisymm sub_axis
  intro g h
  obtain ⟨ij,e⟩ := onto (mk g)
  have f : (baseWord ij)⁻¹ * g ∈ H := QuotientGroup.eq.mp e
  have t := (axis.comap π).mul_mem h ((axis.comap π).inv_mem (sub_axis f))
  rw [mul_inv_rev,inv_inv,← mul_assoc,mul_inv_cancel,one_mul] at t
  change π (baseWord ij) ∈ axis at t
  rw [coords] at t
  obtain ⟨i,j⟩ := ij
  have zero (u : Fin 5) (m : (u.val:F)=0) : u=0 := by
    have d := congrArg ZMod.val m
    apply Fin.ext
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt u.isLt,ZMod.val_zero,Fin.val_zero] using d
  change (i.val:F) = 0 ∧ (j.val:F) = 0 at t
  obtain rfl := zero i t.1
  obtain rfl := zero j t.2
  simpa only [baseWord,Fin.val_zero,pow_zero,one_mul,inv_one] using f

theorem every_x5 (u v : B) : x5 u v ∈ H := by
  rw [small,mem_comap]
  have e : π (x5 u v) = 1 := by
    simpa only [x5,x3,One.comm,map_mul,map_inv] using lawP (π u) (π v)
  rw [e]
  exact axis.one_mem

theorem non_normal : ¬ H.Normal := by
  intro i
  have p : x ∈ H := subset_closure (Set.mem_insert _ _)
  have u : b ∈ H := i.conj_mem' x p y
  have z : π b ∈ axis := sub_axis u
  rw [πb] at z
  exact (by decide : (1:F) ≠ 0) z.2

#print axioms small
#print axioms every_x5
#print axioms non_normal
end Wheel125.Slots
