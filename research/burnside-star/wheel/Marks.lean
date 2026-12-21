-- codex-2f29
import Substitution

namespace Burnside5.Burnside.Last.Wheel
open Subgroup
variable {G : Type} [Group G]

theorem descend (h : Five G) (mem : Free.x ∈ D) (K : Subgroup G) {b t : G}
    (hb : b ∈ K) (hs : step b t ∈ K) : t ∈ K := by
  let f := Free.lift h t b
  have sub : D ≤ K.comap f := by
    apply (closure_le _).mpr
    intro w hw
    change f w ∈ K
    rcases (show w = Free.y ∨ w = step Free.y Free.x by simpa using hw) with rfl | rfl
    · simpa only [f, Free.lift_y] using hb
    · simpa only [step_map, Free.lift_x, Free.lift_y, f] using hs
  have e : f Free.x ∈ K := sub mem
  simpa only [f,Free.lift_x] using e

theorem three (h : Five G) (mem : Free.x ∈ D) (K : Subgroup G) {x q r : G}
    (hr : r ∈ K) (he : x * q * x⁻¹ ∈ K) (hm : q * r * x⁻¹ ∈ K) :
    x ∈ K ∧ q ∈ K := by
  let z := q * r * x⁻¹
  let y := x * z
  let c := z⁻¹ * r⁻¹ * z
  have hc : c ∈ K := K.mul_mem (K.mul_mem (K.inv_mem hm) (K.inv_mem hr)) hm
  have eq : step c (y * c) = x * q * x⁻¹ := by unfold step y c z; group
  have hy : y * c ∈ K := descend h mem K hc (eq ▸ he)
  have hx : x ∈ K := by
    convert K.mul_mem (K.mul_mem hy (K.inv_mem hc)) (K.inv_mem hm) using 1
    unfold y z
    group
  refine ⟨hx, ?_⟩
  convert K.mul_mem (K.mul_mem (K.inv_mem hx) he) hx using 1
  group

def J (x q r : G) := closure ({x,q,r} : Set G)

/-- Conjugate containment under p. -/
def carries (p : G) (H : Subgroup G) := ∀ v ∈ H, p * v * p⁻¹ ∈ H

theorem forward (h : Five G) (mem : Free.x ∈ D) {x p q r s : G}
    (pent : s⁻¹ = r * q * p * x) (rev : s⁻¹ = x * p * q * r)
    (test : s⁻¹ * q * s ∈ J x q r) (flip : p * r * p⁻¹ ∈ J x q r) :
    carries p (J x q r) := by
  let H := J x q r
  let K := H.comap (MulAut.conj p).toMonoidHom
  have conj (t : G) : t ∈ K ↔ p * t * p⁻¹ ∈ H := Iff.rfl
  have hx : x ∈ H := subset_closure (by simp)
  have hq : q ∈ H := subset_closure (by simp)
  have hr : r ∈ H := subset_closure (by simp)
  have e : x * q * x⁻¹ ∈ K := by
    rw [conj]
    have m := H.mul_mem hr hq
    have eq : p * (x * q * x⁻¹) * p⁻¹ = (r * q)⁻¹ * (s⁻¹ * q * s) * (r * q) := by
      rw [show s = (r * q * p * x)⁻¹ by rw [← pent,inv_inv]]
      group
    rw [eq]
    exact H.mul_mem (H.mul_mem (H.inv_mem m) test) m
  have f : q * r * x⁻¹ ∈ K := by
    rw [conj]
    have eq : p * (q * r * x⁻¹) * p⁻¹ = x⁻¹ * r * q := by
      convert congrArg (fun z => x⁻¹ * z * x⁻¹ * p⁻¹) (rev.symm.trans pent) using 1 <;> group
    rw [eq]
    exact H.mul_mem (H.mul_mem (H.inv_mem hx) hr) hq
  have k := three h mem K ((conj _).mpr flip) e f
  have sub : H ≤ K := by
    apply (closure_le _).mpr
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
    exact ⟨k.1,k.2,(conj _).mpr flip⟩
  exact fun v hv => (conj v).mp (sub hv)

theorem carries_inv (h : Five G) {H : Subgroup G} {p : G} (c : carries p H) :
    carries p⁻¹ H := by
  intro v hv
  have inv : p⁻¹ = p * p * p * p := by
    apply inv_eq_of_mul_eq_one_right
    simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using h p
  convert c _ (c _ (c _ (c _ hv))) using 1
  conv_lhs => rw [inv]
  group

theorem J_inv (x q r : G) : J x⁻¹ q⁻¹ r⁻¹ = J x q r := by
  apply le_antisymm <;> apply (closure_le _).mpr <;>
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe,
      Subgroup.inv_mem_iff]
  · exact ⟨subset_closure (by simp),subset_closure (by simp),subset_closure (by simp)⟩
  · have inv_m (z : G) (hz : z⁻¹ ∈ J x⁻¹ q⁻¹ r⁻¹) : z ∈ J x⁻¹ q⁻¹ r⁻¹ :=
      (Subgroup.inv_mem_iff _).mp hz
    exact ⟨inv_m _ (subset_closure (by simp)),inv_m _ (subset_closure (by simp)),
      inv_m _ (subset_closure (by simp))⟩

theorem backward (h : Five G) (mem : Free.x ∈ D) {x p q r s : G}
    (pent : s⁻¹ = r * q * p * x) (rev : s⁻¹ = x * p * q * r)
    (test : s * q * s⁻¹ ∈ J x q r) (flip : p⁻¹ * r * p ∈ J x q r) :
    carries p (J x q r) := by
  have c : carries p⁻¹ (J x⁻¹ q⁻¹ r⁻¹) := by
    apply forward h mem (s := s⁻¹)
    · simpa only [mul_inv_rev, mul_assoc] using congrArg Inv.inv rev
    · simpa only [mul_inv_rev, mul_assoc] using congrArg Inv.inv pent
    · simpa only [J_inv,inv_inv,mul_inv_rev, mul_assoc] using (J x q r).inv_mem test
    · simpa only [J_inv,inv_inv,mul_inv_rev, mul_assoc] using (J x q r).inv_mem flip
  simpa only [J_inv,inv_inv] using carries_inv h c

#print axioms forward
#print axioms backward
end Burnside5.Burnside.Last.Wheel
