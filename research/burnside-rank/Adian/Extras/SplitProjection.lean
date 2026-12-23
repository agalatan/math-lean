import Audit7.Shear
namespace Wheel125.Mirror
open BurnsideFrontier

variable {G : Type*} [Group G]

theorem center_unique (five : IsExponentFive G) {x u v : G} (h : x * u⁻¹ * x = v) :
    mid u v = x := by
  let z := x * u⁻¹
  have t : u*v⁻¹ = (z⁻¹)^2 := by rw [← h,pow_two]; unfold z; group
  calc
    _ = ((z⁻¹)^2)^2*u := by rw [mid,t]
    _ = z*u := by
      have e : (z⁻¹)^4 = z := by
        calc
          _ = (z⁻¹)^5*z := by rw [show (5:ℕ)=4+1 from rfl, pow_succ z⁻¹ 4]; group
          _ = _ := by rw [five,one_mul]
      rw [← pow_mul,show (2:ℕ)*2=4 from rfl,e]
    _ = x := by unfold z; group

theorem two_signs (five : IsExponentFive G) (w v : G) :
    let a := mid w v
    let b := mid w v⁻¹
    mid (a*b) (b*a) = w := by
  intro a b
  apply center_unique five
  have e : b * w⁻¹ * b = (a * w⁻¹ * a)⁻¹ := by
    unfold a b
    rw [recover five,recover five]
  have k : a * w⁻¹ * a = b⁻¹ * w * b⁻¹ := by
    rw [← inv_inj,← e]
    group
  calc
    _ = b * (b⁻¹*w*b⁻¹) * b * (a*b)⁻¹ * w := by group
    _ = _ := by rw [← k]; group

theorem mid_inv (a b : G) : mid a⁻¹ b⁻¹ = (mid a b)⁻¹ := by
  unfold mid
  simp only [pow_two]
  group

#print axioms two_signs
#print axioms mid_inv
end Wheel125.Mirror
