-- codex-2f29
import Mark
namespace Six
open Frontier
abbrev F := FreeGroup Bool

def term : W →* F := FreeMonoid.lift FreeGroup.of

theorem small_test : check ((letter false)^5) 0 && check ((letter true)^5) 0 := by
  native_decide
theorem fifth (b : Bool) : step b ^ 5 = 1 := by
  have t : check ((letter b)^5) 0 = true := by
    cases b
    · exact (Bool.and_eq_true _ _ |>.mp small_test).1
    · exact (Bool.and_eq_true _ _ |>.mp small_test).2
  have e : act (letter b) = step b := by
    change step b * (1:M) = step b
    exact mul_one _
  simpa only [mark_zero,act_pow,e] using check_ok _ _ t

def unitStep (b : Bool) : Mˣ :=
  ⟨step b, step b ^ 4, by rw [←pow_succ',fifth], by rw [←pow_succ,fifth]⟩
def rho : F →* Mˣ := FreeGroup.lift fun b => (unitStep b)⁻¹
def img (g : F) : M := ((rho g)⁻¹).val

theorem img_one : img 1 = 1 := by simp [img]
theorem img_mul (x y : F) : img (x*y) = img y * img x := by simp [img]
theorem img_term (w : W) : img (term w) = act w := by
  induction w using FreeMonoid.inductionOn with
  | one => rw [map_one,img_one,act_one]
  | of b =>
    have e : act (FreeMonoid.of b) = step b := by
      change step b * (1:M) = step b
      exact mul_one _
    rw [e]
    simp [img,term,rho,unitStep]
  | mul x y hx hy => rw [map_mul,img_mul,hx,hy,act_mul]

theorem cancel (g : F) : img g * img g⁻¹ = 1 := by rw [←img_mul,inv_mul_cancel,img_one]

theorem inv_img {g : F} {c : Code} (h : img g = mark c) : img g⁻¹ = mark (-c) := by
  have e : img g⁻¹ * img g = 1 := by rw [←img_mul,mul_inv_cancel,img_one]
  calc
    img g⁻¹ = img g⁻¹ * (mark c * mark (-c)) := by rw [←mark_add,add_neg_cancel,mark_zero,mul_one]
    _ = mark (-c) := by rw [←mul_assoc,←h,e,one_mul]

theorem central_img {c : Code} (h : ∀ b, testComm c b = true) (g : F) :
    img g * mark c = mark c * img g := by
  have e (b : Bool) : img (FreeGroup.of b) * mark c = mark c * img (FreeGroup.of b) := by
    have q : term (letter b) = FreeGroup.of b := by simp [term,letter]
    rw [←q,img_term]
    exact central h _
  induction g using FreeGroup.induction_on with
  | one => rw [img_one,one_mul,mul_one]
  | of b => exact e b
  | inv_of b =>
    let g := FreeGroup.of b
    have u : img g⁻¹ * img g = 1 := by rw [←img_mul,mul_inv_cancel,img_one]
    calc
      img g⁻¹ * mark c = img g⁻¹ * (mark c * (img g * img g⁻¹)) := by rw [cancel,mul_one]
      _ = mark c * img g⁻¹ := by rw [←mul_assoc (mark c),← e b,←mul_assoc,←mul_assoc,u,one_mul]
  | mul x y hx hy => rw [img_mul,mul_assoc,hx,←mul_assoc,hy,mul_assoc]
end Six
