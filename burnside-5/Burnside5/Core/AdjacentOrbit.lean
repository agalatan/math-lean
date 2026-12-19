-- Burnside5/Core/AdjacentOrbit.lean
import Burnside5.Core.Single

namespace Burnside5

/-! A subgroup commuting with one adjacent translate has class at most two. -/
namespace Burnside.Edge
open Residual
variable {G : Type} [Group G]

private def pair (y u : G) : G := cj u (y^2) * cj u (y^3)

private theorem pair_mul {y u v : G} (near : Commute v (cj u y)) :
    pair y (u*v) = pair y u * pair y v := by
  have p := Triangle.cj_comm near (y^2)
  rw [show cj (cj u y) (y^2) = cj u (y^3) by unfold cj; group] at p
  have m (g : G) : cj (u*v) g = cj u g * cj v g := by unfold cj; group
  unfold pair
  rw [m,m,mul_assoc,← mul_assoc (cj v (y^2)),p.eq]
  simp only [mul_assoc]

private theorem central (h : Five G) {u v y : G}
    (uu : Commute u (cj u y)) (uv : Commute u (cj v y)) (vu : Commute v (cj u y)) :
    Commute (u * pair y u) v := by
  have prev := Triangle.cj_comm uv (y^4)
  rw [show cj (cj v y) (y^4) = cj v (y^5) by unfold cj; group,h] at prev
  simp only [show cj v (1 : G) = v by simp [cj]] at prev
  have norm : u * cj u y * pair y u * cj u (y^4) = 1 := by
    calc
      _ = (u*y⁻¹)^5*y^5 := by
        unfold pair cj
        simp only [pow_succ,pow_zero,one_mul]
        group
      _ = 1 := by rw [h,h,one_mul]
  have e : u * pair y u = (cj u y)⁻¹ * (cj u (y^4))⁻¹ := by
    rw [uu.eq,mul_assoc (cj u y)] at norm
    exact (eq_inv_mul_iff_mul_eq).mpr (eq_inv_of_mul_eq_one_left norm)
  rw [e]
  exact vu.symm.inv_left.mul_left prev.inv_left

/-- If every element of A commutes with every element of its translate
by y, the commutator subgroup of A centralizes A. -/
theorem classTwo (h : Five G) (y : G) (A : Subgroup G)
    (near : ∀ u ∈ A, ∀ v ∈ A, Commute u (cj v y)) :
    ∀ u ∈ A, ∀ v ∈ A, ∀ w ∈ A, Commute (cm u v) w := by
  intro u hu v hv w hw
  have p (a : G) (ha : a ∈ A) (b : G) (hb : b ∈ A) :
      Commute (a * pair y a) b :=
    central h (near a ha a ha) (near a ha b hb) (near b hb a ha)
  have iu := A.inv_mem hu
  have iv := A.inv_mem hv
  have q := p _ (A.mul_mem iu iv) _ hw
  rw [pair_mul (near _ iv _ iu)] at q
  have c := (q.mul_left (p _ iv _ hw).inv_left).mul_left (p _ iu _ hw).inv_left
  have e : u⁻¹ * v⁻¹ * (pair y u⁻¹ * pair y v⁻¹) *
      (v⁻¹ * pair y v⁻¹)⁻¹ * (u⁻¹ * pair y u⁻¹)⁻¹ = cm u v := by
    calc
      _ = u⁻¹ * v⁻¹ * u * ((u⁻¹ * pair y u⁻¹) * v) * (u⁻¹ * pair y u⁻¹)⁻¹ := by group
      _ = cm u v := by rw [(p _ iu _ hv).eq]; unfold cm cj; group
  rwa [e] at c

end Burnside.Edge

end Burnside5
