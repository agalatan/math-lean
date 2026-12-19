-- Burnside5/Core/Evaluate.lean
import Burnside5.Core.Cache
import Burnside5.Core.Words

namespace Burnside5

namespace Burnside.PC
structure E where
  word : W

instance : Mul E := ⟨fun a b => ⟨cacheMul a.word b.word⟩⟩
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
  change value g (cacheMul a.word b.word) = _
  rw [cache_eq, pcMul_ok h m]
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

-- Compute the same straight-line program in the word representation.
def c (x y : E) := cm x y
def D (x y : E) := cj (c x y) x
def T (x y : E) := cm (c x y) (D x y)
def q (x y : E) := c x y * D x y
def A (x y : E) := cm (T x y) (q x y)
def Ac (x y : E) := cm (T x y) (c x y)
def A0 (x y : E) := cj (A x y) x⁻¹
def k (x y : E) := cj ((q x y)⁻¹ * (T x y)⁻¹ * (q x y)⁻¹) x⁻¹
def w (x y : E) := ((A0 x y)^2)⁻¹ * k x y
def A1 (x y : E) := cj (A0 x y) ((w x y)^2)⁻¹
def star (x y : E) := A1 x y * (A1 (cj x y) y⁻¹)⁻¹
def H (x y : E) := cm (star x y) y
def U (x y : E) := cj (mid (H x y) (H (cj x y) y⁻¹)) (y^2)
def z (x y : E) := mid (cj (U x y) (y^2)) (cj (U x y⁻¹) (y⁻¹^2))
def b (x y : E) := z x y * ((z y x)^2)⁻¹
def L (x y : E) := mid (cj (b x y) (x^2)) (cj (b x⁻¹ y) (x⁻¹^2))
def Q (x y : E) := cj (L x y) (x^2) * (L x y)⁻¹ * (cj (L x y) x⁻¹)⁻¹
def P (x y : E) := cj (Q x y) x
def M (x y : E) := cj (cm (Q x y) y) x
def d (x y : E) := cj (M x y) ((cj y x)^2)
def D0 (x y : E) := mid (d x y) (d x⁻¹ y)
def U1 (x y : E) := D0 x (y^2)
def V1 (x y : E) := mid (D0 x y) (D0 (x^2) y)
def pj (f : E → E → E) (x y : E) := mid (f x y) (f x⁻¹ y)
def prho (f : E → E → E) (x y : E) := mid (f x y) (f (x^2) y)
def piY (f : E → E → E) (x y : E) := mid (f x y) (f x y⁻¹)
def psigma (f : E → E → E) (x y : E) := mid (f x y) (f x (y^2))
def piAll (f : E → E → E) := psigma (piY (prho (pj f)))
def corr (x y : E) := cj (cm (T x y) x) (y^2) * (Ac x y)⁻¹ * Ac y x
def F (x y : E) := piAll corr x y
def X (x y : E) := L (x^2) y * (mid (L x y) (L x (y^2)))⁻¹ * F x y
def Y (x y : E) := U1 x y * V1 x y * U1 x y
def Z (x y : E) := (M x y)⁻¹ * M x⁻¹ y
def omega (x y : E) := X x y * Y x y * Z x y

section
variable (h : Five G) (m : Matches g entry)
include h m
theorem v_c (x y : E) : v g (c x y) = Words.c (v g x) (v g y) := by
  simp only [c, Words.c, vcm h m]
theorem v_D (x y : E) : v g (D x y) = Words.D (v g x) (v g y) := by
  simp only [D, Words.D, vcj h m, v_c h m]
theorem v_T (x y : E) : v g (T x y) = Words.T (v g x) (v g y) := by
  simp only [T, Words.T, vcm h m, v_c h m, v_D h m]
theorem v_q (x y : E) : v g (q x y) = Words.q (v g x) (v g y) := by
  simp only [q, Words.q, vmul h m, v_c h m, v_D h m]
theorem v_A (x y : E) : v g (A x y) = Words.A (v g x) (v g y) := by
  simp only [A, Words.A, vcm h m, v_T h m, v_q h m]
theorem v_Ac (x y : E) : v g (Ac x y) = Words.Ac (v g x) (v g y) := by
  simp only [Ac, Words.Ac, vcm h m, v_c h m, v_T h m]
theorem v_A0 (x y : E) : v g (A0 x y) = Words.A0 (v g x) (v g y) := by
  simp only [A0, Words.A0, vinv h m, vcj h m, v_A h m]
theorem v_k (x y : E) : v g (k x y) = Words.k (v g x) (v g y) := by
  simp only [k, Words.k, vmul h m, vinv h m, vcj h m, v_T h m, v_q h m]
theorem v_w (x y : E) : v g (w x y) = Words.w (v g x) (v g y) := by
  simp only [w, Words.w, vmul h m, vinv h m, vpow h m, v_A0 h m, v_k h m]
theorem v_A1 (x y : E) : v g (A1 x y) = Words.A1 (v g x) (v g y) := by
  simp only [A1, Words.A1, vinv h m, vpow h m, vcj h m, v_A0 h m, v_w h m]
theorem v_star (x y : E) : v g (star x y) = Words.star (v g x) (v g y) := by
  simp only [star, Words.star, vmul h m, vinv h m, vcj h m, v_A1 h m]
theorem v_H (x y : E) : v g (H x y) = Words.H (v g x) (v g y) := by
  simp only [H, Words.H, vcm h m, v_star h m]
theorem v_U (x y : E) : v g (U x y) = Words.U (v g x) (v g y) := by
  simp only [U, Words.U, vinv h m, vpow h m, vmid h m, vcj h m, v_H h m]
theorem v_z (x y : E) : v g (z x y) = Words.z (v g x) (v g y) := by
  simp only [z, Words.z, vinv h m, vpow h m, vmid h m, vcj h m, v_U h m]
theorem v_b (x y : E) : v g (b x y) = Words.b (v g x) (v g y) := by
  simp only [b, Words.b, vmul h m, vinv h m, vpow h m, v_z h m]
theorem v_L (x y : E) : v g (L x y) = Words.L (v g x) (v g y) := by
  simp only [L, Words.L, vinv h m, vpow h m, vmid h m, vcj h m, v_b h m]
theorem v_Q (x y : E) : v g (Q x y) = Words.Q (v g x) (v g y) := by
  simp only [Q, Words.Q, vmul h m, vinv h m, vpow h m, vcj h m, v_L h m]
theorem v_P (x y : E) : v g (P x y) = Words.P (v g x) (v g y) := by
  simp only [P, Words.P, vcj h m, v_Q h m]
theorem v_M (x y : E) : v g (M x y) = Words.M (v g x) (v g y) := by
  simp only [M, Words.M, vcm h m, vcj h m, v_Q h m]
theorem v_d (x y : E) : v g (d x y) = Words.d (v g x) (v g y) := by
  simp only [d, Words.d, vpow h m, vcj h m, v_M h m]
theorem v_D0 (x y : E) : v g (D0 x y) = Words.D0 (v g x) (v g y) := by
  simp only [D0, Words.D0, vinv h m, vmid h m, v_d h m]
theorem v_U1 (x y : E) : v g (U1 x y) = Words.U1 (v g x) (v g y) := by
  simp only [U1, Words.U1, vpow h m, v_D0 h m]
theorem v_V1 (x y : E) : v g (V1 x y) = Words.V1 (v g x) (v g y) := by
  simp only [V1, Words.V1, vpow h m, vmid h m, v_D0 h m]
theorem v_corr (x y : E) : v g (corr x y) = Words.corr (v g x) (v g y) := by
  simp only [corr, Words.corr, vmul h m, vinv h m, vpow h m, vcm h m, vcj h m, v_T h m, v_Ac h m]
theorem v_F (x y : E) : v g (F x y) = Words.F (v g x) (v g y) := by
  simp only [F, piAll, psigma, piY, prho, pj, Words.F, Words.piAll, Words.psigma, Words.piY, Words.prho, Words.pj, vmid h m, vpow h m, vinv h m, v_corr h m]
theorem v_X (x y : E) : v g (X x y) = Words.X (v g x) (v g y) := by
  simp only [X, Words.X, vmul h m, vinv h m, vpow h m, vmid h m, v_L h m, v_F h m]
theorem v_Y (x y : E) : v g (Y x y) = Words.Y (v g x) (v g y) := by
  simp only [Y, Words.Y, vmul h m, v_U1 h m, v_V1 h m]
theorem v_Z (x y : E) : v g (Z x y) = Words.Z (v g x) (v g y) := by
  simp only [Z, Words.Z, vmul h m, vinv h m, v_M h m]
theorem v_omega (x y : E) : v g (omega x y) = Words.omega (v g x) (v g y) := by
  simp only [omega, Words.omega, vmul h m, v_X h m, v_Y h m, v_Z h m]
end
end Burnside.PC

end Burnside5
