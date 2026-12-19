-- codex-2f29, ordinary Burnside problem
import Burnside5.Core.Base
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
Three fixed positions in a five-cycle. On the other two points the stabilizers
coincide, and this common subgroup is normal in the group fixing the three.
The equalities here apply without a finiteness hypothesis.
-/
namespace Burnside5.Burnside.Cycle

variable {G Ω : Type*} [Group G] {ρ : G →* Equiv.Perm Ω} {H : Subgroup G}
  {w : G} {p q r s t : Ω}

structure Data (ρ : G →* Equiv.Perm Ω) (H : Subgroup G) (w : G)
    (p q r s t : Ω) : Prop where
  pq : ρ w p = q
  qr : ρ w q = r
  rs : ρ w r = s
  st : ρ w s = t
  tp : ρ w t = p
  fixed : ∀ h ∈ H, ρ h p = p ∧ ρ h q = q ∧ ρ h t = t

theorem transfer (five : Five G) (d : Data ρ H w p q r s t) {h : G} (hh : h ∈ H) :
    ρ w (ρ h r) = ρ h⁻¹ s := by
  obtain ⟨hp,hq,ht⟩ := d.fixed h hh
  have e : ρ ((h * w)^5) p = p := by rw [five, map_one]; rfl
  simp only [pow_succ, pow_zero, map_mul, map_one, Equiv.Perm.mul_apply, Equiv.Perm.one_apply,
    d.pq, hq, d.qr] at e
  have last : ρ h (ρ w (ρ h (ρ w s))) = p := by rw [d.st, ht, d.tp, hp]
  rw [map_inv]
  apply Eq.symm
  apply Equiv.Perm.inv_eq_iff_eq.mpr
  apply (ρ w).injective
  apply (ρ h).injective
  apply (ρ w).injective
  apply (ρ h).injective
  exact last.trans e.symm

theorem shared (five : Five G) (d : Data ρ H w p q r s t) {h : G} (hh : h ∈ H) :
    ρ h r = r ↔ ρ h s = s := by
  rw [← (ρ w).injective.eq_iff, transfer five d hh, d.rs, map_inv, Equiv.Perm.inv_eq_iff_eq,
    eq_comm]

def atPoint (ρ : G →* Equiv.Perm Ω) (H : Subgroup G) (r : Ω) : Subgroup H where
  carrier := {h | ρ h.val r = r}
  one_mem' := by simp
  mul_mem' {u v} hu hv := by
    change ρ (u.val * v.val) r = r
    change ρ u.val r = r at hu
    change ρ v.val r = r at hv
    rw [map_mul, Equiv.Perm.mul_apply, hv, hu]
  inv_mem' {u} hu := by
    change ρ u.val⁻¹ r = r
    change ρ u.val r = r at hu
    rw [map_inv, Equiv.Perm.inv_eq_iff_eq, hu]

theorem same (five : Five G) (d : Data ρ H w p q r s t) :
    atPoint ρ H r = atPoint ρ H s := by
  ext u
  exact shared five d u.property

theorem normal (five : Five G) (d : Data ρ H w p q r s t) :
    (atPoint ρ H r).Normal := by
  constructor
  intro u hu v
  change ρ u.val r = r at hu
  have e := transfer five d (H.mul_mem v.property u.property)
  rw [map_mul, Equiv.Perm.mul_apply, hu, transfer five d v.property,
    mul_inv_rev, map_mul, Equiv.Perm.mul_apply, map_inv ρ u.val] at e
  have ev := Equiv.Perm.inv_eq_iff_eq.mp e.symm
  apply (shared five d (H.mul_mem (H.mul_mem v.property u.property) (H.inv_mem v.property))).mpr
  rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← ev, map_inv]
  exact Equiv.apply_symm_apply _ _

end Burnside5.Burnside.Cycle
