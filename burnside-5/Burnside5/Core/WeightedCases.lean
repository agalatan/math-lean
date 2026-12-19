-- burnside-5/Burnside5/Core/WeightedCases.lean
import Burnside5.Core.EdgeCollapse

namespace Burnside5.Burnside.Fibonacci
open Subgroup
variable {G : Type*} [Group G]

private theorem four (h : Five G) (x : G) : x^4 = x⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← pow_succ];exact h x)

private theorem square_cube (h : Five G) (x : G) : (x^3)^2 = x := by
  rw [← pow_mul,show 3*2 = (5+1:ℕ) by decide,pow_succ,h,one_mul]

private theorem cube_cj (x y : G) : cj (x^3) y = (cj x y)^3 := by
  unfold cj
  simp only [pow_succ,pow_zero,one_mul]
  group

private theorem unpower (h : Five G) {x y : G} (H : Commute (x^3) (cj (x^3) y)) :
    Commute x (cj x y) := by
  have K := (H.pow_left 2).pow_right 2
  rwa [← Split.cj_sq,square_cube h] at K

private theorem from_diff (h : Five G) (x y : G) (i j : ℕ) (ne : i%5 ≠ j%5)
    (H : Commute x (cj x (y^i) * (cj x (y^j))⁻¹)) : Commute x (cj x y) := by
  have K := (difference_iff h x⁻¹ y i j ne).mp
    (by simpa only [Split.cj_inv,inv_inv] using H.inv_left)
  simpa only [Split.cj_inv,inv_inv] using K.inv_left.inv_right

theorem opposite_cases (h : Five G) (x y : G) (s : ℕ) (hs : s < 5) (nz : s ≠ 0)
    (H : Commute x (cj x y * (cj x (y^4))^s)) :
    Commute x (cj x y) ∨ (s = 1 ∧ Commute x (cj x y * cj x (y^4))) := by
  interval_cases s
  · contradiction
  · exact Or.inr ⟨rfl,by simpa using H⟩
  · left
    have e : (y^4)^4 = y := by rw [four h,four h,inv_inv]
    have w := Orbit.weighted_opposite h x⁻¹ (y^4) (by
      rw [e,Split.cj_inv,Split.cj_inv,inv_pow]
      simpa only [mul_inv_rev] using H.inv_left.inv_right)
    have k : Commute x (cj x (y^4)) := by
      simpa only [Split.cj_inv,inv_inv] using w.inv_left.inv_right
    apply (difference_iff h x y 0 4 (by decide)).mp
    rw [pow_zero,show cj x 1 = x by simp [cj]]
    exact (Commute.refl x).inv_right.mul_right k
  · left
    exact unpower h (Orbit.weighted_opposite h (x^3) y (by
      rw [cube_cj,cube_cj,square_cube h]
      exact H.pow_left 3))
  · left
    rw [four h (cj x (y^4))] at H
    exact from_diff h x y 1 4 (by decide) (by simpa only [pow_one] using H)

theorem consecutive_cases (h : Five G) (x y : G) (s : ℕ) (hs : s < 5) (nz : s ≠ 0)
    (H : Commute x (cj x y * (cj x (y^2))^s)) :
    Commute x (cj x y) ∨ (s = 2 ∧ Commute x (cj x (y^3) * cj x (y^2))) := by
  interval_cases s
  · contradiction
  · left
    have K := Orbit.consecutive_product h x y (by simpa only [pow_one] using H)
    apply (difference_iff h x y 0 2 (by decide)).mp
    rw [pow_zero,show cj x 1 = x by simp [cj]]
    exact (Commute.refl x).inv_right.mul_right K
  · exact Or.inr ⟨rfl,Orbit.balanced_consecutive h x y H⟩
  · left
    apply unpower h
    apply from_diff h (x^3) y 2 3 (by decide)
    apply Orbit.weighted_consecutive h
    rw [cube_cj,cube_cj,square_cube h]
    exact H.pow_left 3
  · left
    rw [four h] at H
    exact from_diff h x y 1 2 (by decide) (by simpa only [pow_one] using H)

end Burnside5.Burnside.Fibonacci
