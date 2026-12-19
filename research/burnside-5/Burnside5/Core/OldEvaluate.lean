-- Burnside5/Core/OldEvaluate.lean
import Burnside5.Core.PCStep
import Burnside5.Core.OldWords

namespace Burnside5

namespace Burnside.PC.Short
structure E where
  word : W

instance : Mul E := ⟨fun a b => ⟨pcMul a.word b.word⟩⟩
instance : Pow E ℕ := ⟨fun a n => Nat.rec (⟨[]⟩ : E) (fun _ z => z * a) n⟩
instance : Inv E := ⟨fun a => (a * a) * (a * a)⟩

def cj (a b : E) := b⁻¹ * a * b
def cm (a b : E) := a⁻¹ * cj a b
def mid (a b : E) := (a*b⁻¹)^2 * a

variable {G : Type*} [Group G] {g : ℕ → G}
def v (g : ℕ → G) (a : E) : G := value g a.word
section
variable (h : Five G) (m : Matches g entry)
include h m
theorem vmul (a b : E) : v g (a*b) = v g a * v g b := by
  change value g (pcMul a.word b.word) = _
  rw [pcMul_ok h m]
  rfl
theorem vpow (a : E) (n : ℕ) : v g (a^n) = (v g a)^n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    change v g (a^n*a) = _
    rw [vmul h m,ih,pow_succ]
theorem vinv (a : E) : v g a⁻¹ = (v g a)⁻¹ := by
  change v g ((a*a)*(a*a)) = _
  simp only [vmul h m,← pow_two]
  exact eq_inv_of_mul_eq_one_left (by rw [← pow_mul,← pow_succ]; exact h _)
theorem vcj (a b : E) : v g (cj a b) = Burnside.cj (v g a) (v g b) := by
  simp only [cj,Burnside.cj,vmul h m,vinv h m]
theorem vcm (a b : E) : v g (cm a b) = Burnside.cm (v g a) (v g b) := by
  simp only [cm,Burnside.cm,vmul h m,vinv h m,vcj h m]
theorem vmid (a b : E) : v g (mid a b) = Burnside.mid (v g a) (v g b) := by
  simp only [mid,Burnside.mid,vmul h m,vinv h m,vpow h m]
end

def wc (x y : E) := cm x y
def wt (x y : E) := cm (wc x y) (cj (wc x y) x)
def W (x y : E) := cm (wt x y) (cj (wc x y) y * (wc x y)⁻¹)
def p (x y : E) := x⁻¹ * (y^2)⁻¹
def q (x y : E) := x⁻¹ * y⁻¹ * x⁻¹ * y * x⁻¹ * y
def r (x y : E) := x⁻¹ * y⁻¹ * x * y⁻¹
def t (x y : E) := (x^2)⁻¹ * (y^2)⁻¹
def A (x y : E) := cj (W x y) (p x y) * cj (W x y) (q x y)
def D (x y : E) := cj (cm (A x y) (r x y)) ((x^2)⁻¹)
def U (x y : E) := cj (D x y) (t x y) * cj (D x y) (t x y)⁻¹
def ell (x y : E) := cj (wc x y)⁻¹ y
def W0 (x y : E) := cj (W x y) x⁻¹
def t1 (x y : E) := x⁻¹ * y
def t2 (x y : E) := (y^2)⁻¹ * x⁻¹
def a1 (x y : E) := x⁻¹ * y⁻¹ * (x^2)⁻¹ * y
def a2 (x y : E) := x * y * x * y⁻¹
def V (x y : E) := W0 x y * (cm (W0 ((y^2)⁻¹*x) y⁻¹) (t1 x y))⁻¹
def Z (x y : E) := (cm (V (x*y⁻¹) y⁻¹) (t2 x y))⁻¹ * V x y
def L (x y : E) := cj (Z x y) (a1 x y) * cj (Z x y) (a2 x y)
def Q (x y : E) (i : ℕ) := cj (L x y) (x^(2*i)) * (L x y)⁻¹ * (cj (L x y) (x^(4*i)))⁻¹
def M (x y : E) (i : ℕ) := cj (cm (Q x y i) y) (x^i)

section
variable (h : Five G) (m : Matches g entry)
include h m
theorem v_wc (x y : E) : v g (wc x y) = Words.c (v g x) (v g y) := vcm h m _ _
theorem v_wt (x y : E) : v g (wt x y) = Words.T (v g x) (v g y) := by
  simp only [wt,Words.T,Words.D,vcm h m,v_wc h m,vcj h m]
theorem v_W (x y : E) : v g (W x y) = Old.W (v g x) (v g y) := by
  simp only [W, Old.W, vmul h m, vinv h m, vcm h m, vcj h m, v_wc h m, v_wt h m]
theorem v_p (x y : E) : v g (p x y) = Old.p (v g x) (v g y) := by
  simp only [p, Old.p, vmul h m, vinv h m, vpow h m]
theorem v_q (x y : E) : v g (q x y) = Old.q (v g x) (v g y) := by
  simp only [q, Old.q, vmul h m, vinv h m]
theorem v_r (x y : E) : v g (r x y) = Old.r (v g x) (v g y) := by
  simp only [r, Old.r, vmul h m, vinv h m]
theorem v_t (x y : E) : v g (t x y) = Old.t (v g x) (v g y) := by
  simp only [t, Old.t, vmul h m, vinv h m, vpow h m]
theorem v_A (x y : E) : v g (A x y) = Old.A (v g x) (v g y) := by
  simp only [A, Old.A, vmul h m, vcj h m, v_W h m, v_p h m, v_q h m]
theorem v_D (x y : E) : v g (D x y) = Old.D (v g x) (v g y) := by
  simp only [D, Old.D, vinv h m, vpow h m, vcm h m, vcj h m, v_r h m, v_A h m]
theorem v_U (x y : E) : v g (U x y) = Old.U (v g x) (v g y) := by
  simp only [U, Old.U, vmul h m, vinv h m, vcj h m, v_t h m, v_D h m]
theorem v_ell (x y : E) : v g (ell x y) = Old.ell (v g x) (v g y) := by
  simp only [ell, Old.ell, vinv h m, vcj h m, v_wc h m]
theorem v_W0 (x y : E) : v g (W0 x y) = Old.W0 (v g x) (v g y) := by
  simp only [W0, Old.W0, vinv h m, vcj h m, v_W h m]
theorem v_t1 (x y : E) : v g (t1 x y) = Old.t1 (v g x) (v g y) := by
  simp only [t1, Old.t1, vmul h m, vinv h m]
theorem v_t2 (x y : E) : v g (t2 x y) = Old.t2 (v g x) (v g y) := by
  simp only [t2, Old.t2, vmul h m, vinv h m, vpow h m]
theorem v_a1 (x y : E) : v g (a1 x y) = Old.a1 (v g x) (v g y) := by
  simp only [a1, Old.a1, vmul h m, vinv h m, vpow h m]
theorem v_a2 (x y : E) : v g (a2 x y) = Old.a2 (v g x) (v g y) := by
  simp only [a2, Old.a2, vmul h m, vinv h m]
theorem v_V (x y : E) : v g (V x y) = Old.V (v g x) (v g y) := by
  simp only [V, Old.V, vmul h m, vinv h m, vpow h m, vcm h m, v_W0 h m, v_t1 h m]
theorem v_Z (x y : E) : v g (Z x y) = Old.Z (v g x) (v g y) := by
  simp only [Z, Old.Z, vmul h m, vinv h m, vcm h m, v_t2 h m, v_V h m]
theorem v_L (x y : E) : v g (L x y) = Old.L (v g x) (v g y) := by
  simp only [L, Old.L, vmul h m, vcj h m, v_a1 h m, v_a2 h m, v_Z h m]
theorem v_Q (x y : E) (i : ℕ) : v g (Q x y i) = Old.Q (v g x) (v g y) i := by
  simp only [Q, Old.Q, vmul h m, vinv h m, vpow h m, vcj h m, v_L h m]
theorem v_M (x y : E) (i : ℕ) : v g (M x y i) = Old.M (v g x) (v g y) i := by
  simp only [M, Old.M, vpow h m, vcm h m, vcj h m, v_Q h m]
end
end Burnside.PC.Short

end Burnside5
