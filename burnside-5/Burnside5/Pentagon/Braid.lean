-- burnside-5/Burnside5/Pentagon/Braid.lean
import Burnside5.Pentagon.Order

/-! A central correction to the length-three braid relation forces
the distinguished generator to vanish. -/
namespace Pentagon.Period
open Realization
variable {G : Type*} [Group G]

private theorem odd_swap (h : Five G) (t a b : G)
    (e : t * a = b * t) (f : t * b = a * t) : a = b := by
  calc a = t^5 * a := by rw [h,one_mul]
       _ = b * t^5 := by
         simp only [pow_succ',pow_zero,mul_one,mul_assoc]
         rw [e,←mul_assoc t b,f,mul_assoc,←mul_assoc t a,e,mul_assoc,
             ←mul_assoc t b,f,mul_assoc,←mul_assoc t a,e,mul_assoc]
       _ = b := by rw [h,mul_one]

theorem braid_eq (h : Five G) (v y : G) (e : v*y*v = y*v*y) : v = y := by
  apply odd_swap h (v*y*v) v y
  · calc _ = y*v*y*v := by rw [e]
         _ = _ := by simp only [mul_assoc]
  · calc _ = v*(y*v*y) := by simp only [mul_assoc]
         _ = _ := by rw [←e]

private theorem braid_shift (h : Five G) (p y r : G) (e : r = p*y*p*y⁻¹*p⁻¹*y⁻¹)
    (hy : Commute r y) (hp : Commute r p) : r * y = p := by
  have E : p*y*p = r*y*p*y := by rw [e]; group
  have f : (r⁻¹*p)*y*(r⁻¹*p) = y*(r⁻¹*p)*y := by
    calc _ = r⁻¹*p*(y*r⁻¹)*p := by group
         _ = r⁻¹*(p*r⁻¹)*y*p := by rw [←hy.inv_left.eq]; group
         _ = r⁻¹*r⁻¹*(p*y*p) := by rw [←hp.inv_left.eq]; group
         _ = r⁻¹*y*p*y := by rw [E]; group
         _ = _ := by rw [hy.inv_left.eq]; group
  rw [←braid_eq h _ _ f,mul_inv_cancel_left]

theorem braid_obstruction (h : Five G) (X Y : G) :
    let p := X * Y * X⁻¹
    let r := p*Y*p*Y⁻¹*p⁻¹*Y⁻¹
    Commute r Y → Commute r p → r*X = X*Y^2*r → Y = 1 := by
  intro p r hy hp hx
  have P : r * Y = p := braid_shift h p Y r rfl hy hp
  have R : r = p * Y⁻¹ := by rw [←P,mul_inv_cancel_right]
  have E : X⁻¹ * r * X = Y*p := by
    calc _ = X⁻¹*(r*X) := mul_assoc _ _ _
         _ = Y^2*r := by rw [hx]; group
         _ = Y*(Y*r) := by rw [pow_two,mul_assoc]
         _ = Y*p := by rw [←hy.eq,P]
  have q : X⁻¹ * Y⁻¹ * X = p := by
    apply mul_left_cancel (a:=Y)
    rw [←E,R]
    unfold p
    group
  have t : X⁻¹*X⁻¹*Y⁻¹ = Y*(X⁻¹*X⁻¹) := by
    calc _ = X⁻¹*(X⁻¹*Y⁻¹*X)*X⁻¹ := by group
         _ = _ := by rw [q]; unfold p; group
  have s : X⁻¹*X⁻¹*Y = Y⁻¹*(X⁻¹*X⁻¹) := by
    calc _ = Y⁻¹*((X⁻¹*X⁻¹)*Y⁻¹)*Y := by rw [t]; group
         _ = _ := by group
  have e : Y = Y⁻¹ := odd_swap h _ _ _ s t
  have f : Y^2 = 1 := by rw [pow_two,←eq_inv_iff_mul_eq_one]; exact e
  have g : Y^5 = Y := by rw [show (5:ℕ)=2*2+1 by rfl,pow_succ,pow_mul,f,one_pow,one_mul]
  exact g.symm.trans (h Y)

#print axioms braid_eq
#print axioms braid_obstruction
end Pentagon.Period
