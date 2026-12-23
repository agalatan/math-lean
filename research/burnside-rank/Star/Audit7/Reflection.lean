import Audit7.Polygon
/-! An actual reflection of the ordinary quotient on the unshifted Star words. -/
namespace Wheel125.Polygon
open BurnsideFrontier

abbrev B := Burnside25
abbrev x := b25A
abbrev y := b25B
def flipY : B →* B := burnside25Lift burnside25_exponent_five x y⁻¹
def arm : B := (x⁻¹ * y * x)^2
def rho : B →* B := (MulAut.conj arm⁻¹).toMonoidHom.comp flipY

theorem flipX : flipY x = x := burnside25Lift_a _ _ _
theorem flipB : flipY y = y⁻¹ := burnside25Lift_b _ _ _
theorem flipTwice (u : B) : flipY (flipY u) = u := by
  have e : flipY.comp flipY = MonoidHom.id B := by
    apply burnside25_hom_ext
    · change flipY (flipY x) = x
      rw [flipX,flipX]
    · change flipY (flipY y) = y
      rw [flipB,map_inv,flipB,inv_inv]
  exact DFunLike.congr_fun e u

theorem rho_eq (u : B) : rho u = arm⁻¹ * flipY u * arm := by
  simp only [rho,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulAut.conj_apply,inv_inv]

theorem involution (u : B) : rho (rho u) = u := by
  have e : flipY arm = arm⁻¹ := by
    simp only [arm,map_mul,map_inv,flipX,flipB,pow_two]
    group
  rw [rho_eq,rho_eq,map_mul,map_mul,map_inv,e,flipTwice]
  group

def turned : W → W
  | [] => []
  | (c,k)::w => (c,if c then (4*k)%5 else k)::turned w
def reflected (w : W) := op (rep C 2) ++ turned w ++ rep C 2

theorem turnVal (w : W) : val x y (turned w) = flipY (val x y w) := by
  have h4 : y^4 = y⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ]
    exact burnside25_exponent_five _
  induction w with
  | nil => simp [turned,val]
  | cons a w ih =>
    obtain ⟨c,k⟩ := a
    cases c <;> simp [turned,val,ih,letter,flipX,flipB,mod5 burnside25_exponent_five,pow_mul,h4]

theorem reflVal (w : W) : val x y (reflected w) = rho (val x y w) := by
  have a : val x y C ^ 2 = arm := by
    rw [C,app,app,opp burnside25_exponent_five]
    simp [X,Y,val,letter,arm]
  rw [reflected,app,app,opp burnside25_exponent_five,repeatWord,a,turnVal,rho_eq]

def v (i : ℕ) := V x y i
theorem images (i j : ℕ) (e : nf (reflected (mark i)) = nf (op (mark j))) :
    rho (v i) = (v j)⁻¹ := by
  have u := sound burnside25_exponent_five x y e
  rw [reflVal,opp burnside25_exponent_five] at u
  exact u

set_option maxRecDepth 10000
set_option maxHeartbeats 600000
theorem r0 : rho (v 0) = (v 1)⁻¹ := images 0 1 (by decide +kernel)
theorem r1 : rho (v 1) = (v 0)⁻¹ := images 1 0 (by decide +kernel)
theorem r2 : rho (v 2) = (v 4)⁻¹ := images 2 4 (by decide +kernel)
theorem r3 : rho (v 3) = (v 3)⁻¹ := images 3 3 (by decide +kernel)
theorem r4 : rho (v 4) = (v 2)⁻¹ := images 4 2 (by decide +kernel)

#print axioms involution
#print axioms r0
#print axioms r1
#print axioms r2
#print axioms r3
#print axioms r4
end Wheel125.Polygon
