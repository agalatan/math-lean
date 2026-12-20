-- codex-2f29, #167.
import SingleMark

namespace Fifth.Kernel
open Subgroup Burnside5.Burnside Burnside5.Burnside.TwistTwoResidualAndQuotients
variable {H : Type} [Group H]

private def evalPair (x y : H) (s : String) : H := (s.toList.map (Short.letter x y)).prod

theorem plus_product (h : Five H) (x y : H) (ht : TwistTest y x 2) :
    checkedWord x y "yxyy" * checkedWord x y "yxyyxxyxy" =
      checkedWord x y "yxyyxxY" := by
  have ht' : TwistRow.Twist y x 2 := by
    unfold TwistRow.Twist
    rw [show cj (cj y x) x = cj y (x ^ 2) by unfold cj; rw [pow_two]; group]
    rw [show y ^ (2 : ℕ) = y ^ (2 : ℤ) from (zpow_natCast y 2).symm]
    exact ht
  let r := x ^ 2 * y * (y ^ 2)⁻¹
  let s := y⁻¹ * x⁻¹ * (y ^ 2)⁻¹
  let t := evalPair x y "yxyyxxY"
  let e := cm y (cj y x)
  have he : cj e r * cj e s = e := TwistRow.split h y x 2 ht'
  have hr : evalPair x y "yxyy" = t * r⁻¹ := by
    change y * (x * (y * (y * 1))) = (y * (x * (y * (y * (x * (x * (y⁻¹ * 1))))))) * r⁻¹
    unfold r
    group
  have hs : evalPair x y "yxyyxxyxy" = t * s⁻¹ := by
    change y * (x * (y * (y * (x * (x * (y * (x * (y * 1)))))))) =
      (y * (x * (y * (y * (x * (x * (y⁻¹ * 1))))))) * s⁻¹
    unfold s
    group
  change evalPair x y "yxyy" * e * (evalPair x y "yxyy")⁻¹ *
    (evalPair x y "yxyyxxyxy" * e * (evalPair x y "yxyyxxyxy")⁻¹) = t * e * t⁻¹
  rw [hr,hs]
  calc
    _ = t * (cj e r * cj e s) * t⁻¹ := by unfold cj; group
    _ = _ := by rw [he]

#print axioms plus_product

end Fifth.Kernel
