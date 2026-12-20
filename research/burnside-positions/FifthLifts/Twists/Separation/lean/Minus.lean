-- codex-2f29, #167.
import SingleMark
namespace Fifth.Kernel
open Subgroup Burnside5.Burnside Burnside5.Burnside.TwistTwoResidualAndQuotients
variable {H : Type} [Group H]

private def readWord (x y : H) (s : String) : H := (s.toList.map (Short.letter x y)).prod

set_option maxHeartbeats 600000 in
theorem minus_product (h : Five H) (x y : H) (ht : TwistTest y x (-2)) :
    checkedWord x y "yxyyXYxx" * checkedWord x y "yxyyxxyxy" =
      checkedWord x y "yxyyXYxxYXyy" := by
  have third (a : H) : a^3 = (a^2)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [←pow_add]
    exact h _
  have ht' : TwistRow.Twist y x 3 := by
    unfold TwistRow.Twist
    rw [show cj (cj y x) x = cj y (x ^ 2) by unfold cj; rw [pow_two]; group]
    rw [third y, show (y ^ (2 : ℕ))⁻¹ = y ^ (-(2 : ℤ)) by
      rw [zpow_neg]
      exact congrArg Inv.inv (zpow_natCast y 2).symm]
    exact ht
  let r := x ^ 2 * y * (y ^ 3)⁻¹
  let s := y⁻¹ * x⁻¹ * (y ^ 3)⁻¹
  let e := cm y (cj y x)
  let t := cj (cj y x) x
  let a := readWord x y "yxyyxxyxy"
  let b := readWord x y "yxyyXYxx"
  let p := a * r
  let q := b * s
  have he : cj e r * cj e s = e := TwistRow.split h y x 3 ht'
  have ee : y^2 * t⁻¹ * y * t * y^2 = e := by
    have d := TwistRow.distance_two h y x
    have hh : cj (cm y t) (y^2) = e := by
      rw [← show cj e (x ^ 2 * y) * cj e (y⁻¹ * x⁻¹) = cm y t from d]
      have h' := he
      unfold r s at h'
      rw [third, inv_inv] at h'
      apply Eq.trans _ h'
      unfold cj
      group
    calc
      _ = y^5 * cj (cm y t) (y^2) := by unfold cm cj; group
      _ = _ := by rw [hh,h,one_mul]
  have pe : p * e = q := by
    rw [←ee]
    let u := y * x * y * y
    have ha : a = u * x^2 * y * x * y := by
      change y * (x * (y * (y * (x * (x * (y * (x * (y * 1)))))))) = _
      unfold u
      rw [pow_two]
      group
    have hb : b = u * x⁻¹ * y⁻¹ * x^2 := by
      change y * (x * (y * (y * (x⁻¹ * (y⁻¹ * (x * (x * 1))))))) = _
      unfold u
      rw [pow_two]
      group
    unfold p q r s
    rw [ha,hb,third y,inv_inv]
    calc
      _ = u * x^2 * (y * (x^2)⁻¹)^3 * x⁻¹ * y^2 := by
        unfold t cj
        have hy : y^2 * y^2 = y⁻¹ := by
          apply eq_inv_of_mul_eq_one_left
          rw [←pow_add,← pow_succ]
          exact h _
        have hs : x * x^2 = (x^2)⁻¹ := by rw [←pow_succ']; exact third x
        calc
          _ = u * x^2 * y * (x * x^2) * y * (x^2)⁻¹ * y * x^2 * y^2 := by
            calc
              _ = u * x^2 * y * x * y * x^2 * y * (y^2 * y^2) *
                  (x^2)⁻¹ * y⁻¹ * x^2 * y * (x^2)⁻¹ * y * x^2 * y^2 := by
                simp only [pow_two, mul_assoc, mul_inv_rev, inv_inv]
              _ = _ := by rw [hy]; group
          _ = _ := by
            rw [hs,show (y * (x^2)⁻¹)^3 = y * (x^2)⁻¹ * (y * (x^2)⁻¹) * (y * (x^2)⁻¹) by
              rw [pow_succ,pow_two]]
            have e2 : (x^2)⁻¹ * x⁻¹ = x^2 := by rw [← mul_inv_rev,hs,inv_inv]
            simp only [mul_assoc]
            rw [←mul_assoc _ x⁻¹ (y^2), e2]
      _ = _ := by
        have hx : x^2 * x^2 = x⁻¹ := by
          apply eq_inv_of_mul_eq_one_left
          rw [←pow_add,← pow_succ]
          exact h _
        rw [third (y * (x^2)⁻¹),pow_two (y * (x^2)⁻¹)]
        calc
          _ = u * (x^2 * x^2) * y⁻¹ * x^2 * y⁻¹ * x⁻¹ * y^2 := by group
          _ = _ := by rw [hx]; group
  have hq : readWord x y "yxyyXYxxYXyy" = q := by
    change y * (x * (y * (y * (x⁻¹ * (y⁻¹ * (x * (x * (y⁻¹ * (x⁻¹ * (y * (y * 1))))))))))) =
      y * (x * (y * (y * (x⁻¹ * (y⁻¹ * (x * (x * 1))))))) * s
    unfold s
    rw [third y, inv_inv, pow_two]
    simp only [mul_assoc, mul_one]
  change b * e * b⁻¹ * (a * e * a⁻¹) =
    readWord x y "yxyyXYxxYXyy" * e * (readWord x y "yxyyXYxxYXyy")⁻¹
  rw [hq]
  have ha : a = p * r⁻¹ := by unfold p; group
  have hb : b = q * s⁻¹ := by unfold q; group
  rw [ha,hb,←pe]
  calc
    _ = p * e * cj e s * e⁻¹ * cj e r * p⁻¹ := by unfold cj; group
    _ = p * e * p⁻¹ := by
      have cancel (d f g : H) (hdf : d * f = g) : f * g⁻¹ * d = 1 := by rw [←hdf]; group
      rw [mul_assoc (p * e * _),mul_assoc (p * e),←mul_assoc (cj e s),cancel _ _ _ he,mul_one]
    _ = _ := by group

#print axioms minus_product

end Fifth.Kernel
