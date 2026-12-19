-- Burnside5/Core/OldLossless.lean
import Burnside5.Core.OldWords
import Burnside5.Core.GenFinish

namespace Burnside5

/-!
The two involution steps in the earlier two-relator test are reversible.
An elementary five-cycle argument proves [v,t,t] = v → v = 1.
-/
namespace Burnside.Old
open Subgroup Residual
variable {G : Type*} [Group G]

namespace Engel

private theorem norm (five : Five G) (z u : G) :
    z * cj z u * cj z (u^2) * cj z (u^3) * cj z (u^4) = 1 := by
  calc
    _ = (z * u⁻¹)^5 * u^5 := by
      unfold cj
      rw [show (z * u⁻¹)^5 = z * u⁻¹ * (z * u⁻¹) * (z * u⁻¹) * (z * u⁻¹) * (z * u⁻¹)
        by simp only [pow_succ, pow_zero, one_mul]]
      group
    _ = 1 := by rw [five, five, one_mul]

private theorem backwards (five : Five G) (a t : G) :
    cj a (t^4) * cj a (t^3) * cj a (t^2) * cj a t * a = 1 := by
  have hn := norm five a⁻¹ t
  calc
    _ = (a⁻¹ * cj a⁻¹ t * cj a⁻¹ (t^2) * cj a⁻¹ (t^3) * cj a⁻¹ (t^4))⁻¹ := by
      unfold cj; group
    _ = 1 := by rw [hn,inv_one]

private theorem stepTwo (five : Five G) (a t : G) :
    a * cj a (t^2) * cj a (t^4) * cj a t * cj a (t^3) = 1 := by
  have per (n : ℕ) : t ^ (5 + n) = t ^ n := by rw [pow_add, five, one_mul]
  have z := norm five a (t^2)
  rw [←pow_mul, ←pow_mul, ←pow_mul] at z
  change a * cj a (t^2) * cj a (t^4) * cj a (t^(5+1)) * cj a (t^(5+3)) = 1 at z
  rwa [per,per,pow_one] at z

private theorem stepThree (five : Five G) (a t : G) :
    a * cj a (t^3) * cj a t * cj a (t^4) * cj a (t^2) = 1 := by
  have per (n : ℕ) : t ^ (5 + n) = t ^ n := by rw [pow_add, five, one_mul]
  have z := norm five a (t^3)
  rw [←pow_mul, ←pow_mul, ←pow_mul] at z
  change a * cj a (t^3) * cj a (t^(5+1)) * cj a (t^(5+4)) * cj a (t^(5+(5+2))) = 1 at z
  rwa [per,per,per,per,pow_one] at z

/-- Two interlocking five-cycles. Only three of the norm relations are needed. -/
private theorem collapse (five : Five G) {a b c d e f g h i j : G}
    (hb : b = a*f) (hg : g = f*a) (hc : c = b*g) (hh : h = g*b)
    (hd : d = c*h) (hi : i = h*c) (he : e = d*i) (hj : j = i*d)
    (ha : a = e*j) (hf : f = j*e)
    (n₁ : e*d*c*b*a = 1) (n₂ : a*c*e*b*d = 1) (n₃ : f*i*g*j*h = 1) :
    a = f := by
  have z₁ : e⁻¹ * b⁻¹ * c⁻¹ = a⁻¹ * b * d := by
    calc
      _ = e⁻¹ * b⁻¹ * b * a * e * d := by
        rw [show c⁻¹ = b * a * e * d from inv_eq_of_mul_eq_one_left (by
          calc
            _ = b * a * (e*d*c*b*a) * (b*a)⁻¹ := by group
            _ = 1 := by rw [n₁]; group)]
        group
      _ = _ := by rw [hb,hf,ha]; group
  have z₂ : b * d * b = a * e⁻¹ * h⁻¹ := by
    calc
      _ = a * (e⁻¹ * b⁻¹ * c⁻¹) * b := by rw [z₁]; group
      _ = _ := by rw [hc,hh]; group
  have z₃ : e⁻¹ * c⁻¹ = a * e⁻¹ * h⁻¹ * f⁻¹ := by
    calc
      _ = b * d * a := by
        apply mul_right_cancel (b := a⁻¹)
        calc
          _ = (a*c*e)⁻¹ := by group
          _ = b * d := inv_eq_of_mul_eq_one_right (by simpa only [mul_assoc] using n₂)
          _ = _ := by group
      _ = b * d * b * f⁻¹ := by rw [hb]; group
      _ = _ := by rw [z₂]
  have z₄ : e⁻¹ * i⁻¹ * j⁻¹ = a * i⁻¹ * b⁻¹ := by
    calc
      _ = e⁻¹ * c⁻¹ * (f * i * g) := by
        rw [show f * i * g = (j*h)⁻¹ from eq_inv_of_mul_eq_one_left (by
          simpa only [mul_assoc] using n₃),hi]
        group
      _ = _ := by rw [z₃,he,hd,hi,hh]; group
  have z₅ : e * e * d = a * i⁻¹ * b⁻¹ := by
    calc
      _ = (e * e * e)⁻¹ * d := by
        exact congrArg (· * d) (eq_inv_of_mul_eq_one_left (by
          simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using five e))
      _ = e⁻¹ * i⁻¹ * j⁻¹ := by rw [he,hj]; group
      _ = _ := z₄
  have z₆ : e = f⁻¹ * f⁻¹ := by
    calc
      _ = e * (e*d*c*b*a) := by rw [n₁,mul_one]
      _ = e * e * d * c * b * a := by group
      _ = a * c⁻¹ * a := by rw [z₅,hi,hh,hc]; group
      _ = _ := by rw [hc,hb,hg]; group
  calc
    a = e * f * e⁻¹ := by rw [hf,ha]; group
    _ = f := by rw [z₆]; group

private theorem cycle (five : Five G) {a f t : G} (step : cj a t = a * f) :
    cj a (t^2) = cj a t * cj f t ∧
    cj a (t^3) = cj a (t^2) * cj f (t^2) ∧
    cj a (t^4) = cj a (t^3) * cj f (t^3) ∧
    a = cj a (t^4) * cj f (t^4) := by
  have r (n : ℕ) : cj a (t^(n+1)) = cj a (t^n) * cj f (t^n) := by
    rw [pow_succ']
    calc
      _ = cj (cj a t) (t^n) := by unfold cj; group
      _ = _ := by rw [step]; unfold cj; group
  have last := r 4
  change cj a (t^5) = _ at last
  rw [five, show cj a 1 = a by simp [cj]] at last
  exact ⟨by simpa only [pow_one] using r 1,r 2,r 3,last⟩

theorem fixed (five : Five G) {a t : G} (e : cm (cm a t) t = a) : a = 1 := by
  let f := cm a t
  have hb : cj a t = a * f := by unfold f cm; group
  have hg : cj f t = f * a := by
    rw [← e]
    change cj f t = f * cm f t
    unfold cm; group
  obtain ⟨hc,hd,he,ha⟩ := cycle five hb
  obtain ⟨hh,hi,hj,hf⟩ := cycle five hg
  have eq := collapse five hb hg hc hh hd hi he hj ha hf
    (backwards five a t) (stepTwo five a t) (stepThree five f t)
  rw [← eq,← pow_two] at hb
  apply inv_cj five a (t^2)
  calc
    _ = cj (cj a t) t := by simp only [cj,pow_two,mul_inv_rev,mul_assoc]
    _ = cj (a^2) t := congrArg (fun z => cj z t) hb
    _ = cj a t ^ 2 := by simp only [cj,pow_two,mul_assoc,mul_inv_cancel_left]
    _ = a⁻¹ := by rw [hb,fourth five]

end Engel

theorem engel_fixed (h : Five G) {v t : G} (e : cm (cm v t) t = v) : v = 1 :=
  Engel.fixed h e

private theorem map_W0 (f : G →* G) (x y : G) : f (W0 x y) = W0 (f x) (f y) := by
  simp only [W0,W,Words.T,Words.c,Words.D,cj,cm,map_mul,map_inv]

private theorem map_V (f : G →* G) (x y : G) : f (V x y) = V (f x) (f y) := by
  simp only [V,t1,cm,cj,map_W0,map_mul,map_inv,map_pow]

private theorem map_cm (f : G →* G) (x y : G) : f (cm x y) = cm (f x) (f y) := by
  simp only [cm,cj,map_mul,map_inv]

private theorem unpair (h : Five G) {a b z : G} (e : cj z a * cj z b = 1) : z = 1 := by
  have l : cj (cj z a) (a⁻¹*b) = (cj z a)⁻¹ := by
    rw [← eq_inv_of_mul_eq_one_right e]
    unfold cj
    group
  have m := inv_cj h _ _ l
  calc
    z = a * cj z a * a⁻¹ := by unfold cj; group
    _ = 1 := by rw [m]; simp

variable {x y : G}

private theorem first_step (h : Five G)
    (lift : GenLaw.BasisMaps x y) (e : V x y = 1) : W0 x y = 1 := by
  have p : Triangle.Basis x y ((y^2)⁻¹*x) y⁻¹ := by
    rw [← inv_pow,pow_two,mul_assoc]
    exact .swap (.shear (.shear (.reverse (.swap .start))))
  obtain ⟨f,fx,fy⟩ := lift p
  have ft : f (t1 x y) = t1 x y := by
    rw [t1,map_mul,map_inv,fx,fy]
    group
  have ec := mul_inv_eq_one.mp e
  have ef := congrArg f ec
  simp only [map_cm,map_W0,ft,map_inv,map_pow,map_mul,fx,fy,inv_inv,
    inv_pow,mul_inv_cancel_left] at ef
  apply engel_fixed h (t := t1 x y)
  rw [← ef,← ec]

private theorem second_step (h : Five G)
    (lift : GenLaw.BasisMaps x y) (e : Z x y = 1) : V x y = 1 := by
  have p : Triangle.Basis x y (x*y⁻¹) y⁻¹ := by
    rw [show x*y⁻¹ = (y*x⁻¹)⁻¹ by group]
    exact .reverse (.swap (.reverse (.shear (.swap (.reverse .start)))))
  obtain ⟨f,fx,fy⟩ := lift p
  have ft : f (t2 x y) = t2 x y := by
    rw [t2,map_mul,map_inv,map_pow,map_inv,fx,fy,inv_pow,inv_inv,mul_inv_rev,inv_inv,
      ← mul_assoc,← pow_succ]
    have eq : y^3 = (y^2)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_add]; exact h y)
    rw [eq]
  have ec := inv_mul_eq_one.mp e
  have ef := congrArg f ec
  simp only [map_cm,map_V,ft,map_inv,map_mul,fx,fy,inv_inv,inv_mul_cancel_right] at ef
  apply engel_fixed h (t := t2 x y)
  rw [ef,ec]

theorem lossless_of_basis (h : Five G) (_gen : closure ({x,y} : Set G) = ⊤)
    (lift : GenLaw.BasisMaps x y) (e : L x y = 1) : W x y = 1 := by
  have hw := first_step h lift (second_step h lift (unpair h e))
  calc
    _ = x⁻¹ * W0 x y * x := by unfold W0 cj; group
    _ = 1 := by rw [hw]; simp

theorem lossless (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (lift : PairLifts x y) (e : L x y = 1) : W x y = 1 :=
  lossless_of_basis h gen (fun p => lift _ _ (basis_generates h gen p)) e

end Burnside.Old

end Burnside5
