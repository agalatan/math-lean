-- codex-2f29
import Factors

namespace Burnside5.Burnside.Last.Wheel
open Subgroup
variable {G : Type} [Group G]

def half (A t : G) := ad ((t^2)⁻¹) (bracket A (target A t))
def reflected (A t : G) := ad (t^2) (bracket A (target A t))⁻¹

/-- Two conjugates related by a reflection give the generator. -/
theorem shorter (h : Five G) (A t : G) :
    let u := target A t
    t = A⁻¹ * (half A t)⁻¹ * u⁻¹ * A⁻¹ * u * A * reflected A t * u := by
  let u := target A t
  let C := half A t
  let D := reflected A t
  let E := (A*A*t⁻¹*A⁻¹*A⁻¹)^5
  let F := (t⁻¹*A*t⁻¹*A⁻¹*t)^5
  let G' := (A⁻¹*t⁻¹*A*A)^5
  let H := (t*t*A)^5
  calc
    t = F*A⁻¹*C⁻¹*A⁻¹*A⁻¹*E*A*A*u⁻¹*H*A⁻¹*A⁻¹*A⁻¹*E*A*A*u*A*A*G'⁻¹*
        A⁻¹*A⁻¹*A⁻¹*E*A*A*D*u*A⁻¹*A⁻¹*E⁻¹*A*A := by
      unfold F E G' H C D half reflected ad bracket u target
      simp only [pow_succ,pow_zero,one_mul]
      group
    _ = _ := by
      unfold F E G' H
      rw [h,h,h,h]
      change _ = A⁻¹ * C⁻¹ * u⁻¹ * A⁻¹ * u * A * D * u
      group

theorem flip (A t : G) : half (target A t) t⁻¹ = reflected A t := by
  unfold half reflected ad bracket target
  simp only [sq]
  group

theorem by_two (h : Five G) (A t : G) (H : Subgroup G)
    (ha : A ∈ H) (hu : target A t ∈ H) (hc : half A t ∈ H)
    (hd : reflected A t ∈ H) : t ∈ H := by
  have eq := shorter h A t
  exact eq.symm ▸ H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem
    (H.mul_mem (H.mul_mem (H.inv_mem ha) (H.inv_mem hc)) (H.inv_mem hu))
      (H.inv_mem ha)) hu) ha) hd) hu

open Free
theorem single : half y (x*y⁻¹) ∈ D ↔ x ∈ D := by
  let t := x * y⁻¹
  let u := target y t
  have he : step y x = u := by unfold step u t target; rw [sq]; group
  have ha : y ∈ D := subset_closure (by simp)
  have hu : u ∈ D := by rw [← he]; exact subset_closure (by simp)
  constructor
  · intro hm
    let f := lift five (t⁻¹*u) u
    have fy : f y = u := lift_y _ _ _
    have ft : f t = t⁻¹ := by
      change f (x*y⁻¹) = t⁻¹
      rw [map_mul,map_inv,fy,show f x = t⁻¹*u from lift_x _ _ _, mul_inv_cancel_right]
    have fu : f u = y := by
      change f (t^2*y*t⁻¹) = y
      rw [map_mul,map_mul,map_inv,map_pow,ft,fy]
      unfold u target
      simp only [sq]
      group
    have sub : D ≤ D.comap f := by
      apply (closure_le _).mpr
      intro v hv
      change f v ∈ D
      rcases (show v = y ∨ v = step y x by simpa using hv) with rfl | rfl
      · rwa [fy]
      · rwa [he,fu]
    have hf : f (half y t) = reflected y t := by
      calc
        _ = half (f y) (f t) := by
          simp only [half,ad,bracket,target,map_mul,map_pow,map_inv]
        _ = _ := by rw [ft,fy]; exact flip y t
    have hd : f (half y t) ∈ D := sub hm
    rw [hf] at hd
    have mem := by_two five y t D ha hu hm hd
    simpa only [t,inv_mul_cancel_right] using D.mul_mem mem ha
  · intro hx
    have ht : t ∈ D := D.mul_mem hx (D.inv_mem ha)
    have hw : bracket y u ∈ D :=
      D.mul_mem (D.mul_mem (D.mul_mem ha hu) (D.inv_mem ha)) (D.inv_mem hu)
    have g := D.inv_mem (D.pow_mem ht 2)
    exact D.mul_mem (D.mul_mem g hw) (D.inv_mem g)

theorem infinite_of_single (miss : half y (x*y⁻¹) ∉ D) : Infinite B :=
  infinite_of_missing (fun hx => miss (single.mpr hx))

#print axioms single
#print axioms infinite_of_single
#print axioms shorter
end Burnside5.Burnside.Last.Wheel
