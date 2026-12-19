-- Burnside5/Core/Words.lean
import Burnside5.Core.Base

namespace Burnside5

namespace Burnside.Words
variable {G : Type*} [Group G]

def c (x y : G) := cm x y
def D (x y : G) := cj (c x y) x
def T (x y : G) := cm (c x y) (D x y)
def q (x y : G) := c x y * D x y
def A (x y : G) := cm (T x y) (q x y)
def Ac (x y : G) := cm (T x y) (c x y)
def A0 (x y : G) := cj (A x y) x⁻¹
def k (x y : G) := cj ((q x y)⁻¹ * (T x y)⁻¹ * (q x y)⁻¹) x⁻¹
def w (x y : G) := ((A0 x y)^2)⁻¹ * k x y
def A1 (x y : G) := cj (A0 x y) ((w x y)^2)⁻¹
def star (x y : G) := A1 x y * (A1 (cj x y) y⁻¹)⁻¹
def H (x y : G) := cm (star x y) y
def U (x y : G) := cj (mid (H x y) (H (cj x y) y⁻¹)) (y^2)
def z (x y : G) := mid (cj (U x y) (y^2)) (cj (U x y⁻¹) (y⁻¹^2))
def b (x y : G) := z x y * ((z y x)^2)⁻¹
def L (x y : G) := mid (cj (b x y) (x^2)) (cj (b x⁻¹ y) (x⁻¹^2))

def Q (x y : G) := cj (L x y) (x^2) * (L x y)⁻¹ * (cj (L x y) x⁻¹)⁻¹
def P (x y : G) := cj (Q x y) x
def M (x y : G) := cj (cm (Q x y) y) x
def d (x y : G) := cj (M x y) ((cj y x)^2)
def D0 (x y : G) := mid (d x y) (d x⁻¹ y)
def U1 (x y : G) := D0 x (y^2)
def V1 (x y : G) := mid (D0 x y) (D0 (x^2) y)
def pj (f : G → G → G) (x y : G) := mid (f x y) (f x⁻¹ y)
def prho (f : G → G → G) (x y : G) := mid (f x y) (f (x^2) y)
def piY (f : G → G → G) (x y : G) := mid (f x y) (f x y⁻¹)
def psigma (f : G → G → G) (x y : G) := mid (f x y) (f x (y^2))
def piAll (f : G → G → G) := psigma (piY (prho (pj f)))
def corr (x y : G) := cj (cm (T x y) x) (y^2) * (Ac x y)⁻¹ * Ac y x
def F (x y : G) := piAll corr x y
def X (x y : G) := L (x^2) y * (mid (L x y) (L x (y^2)))⁻¹ * F x y
def Y (x y : G) := U1 x y * V1 x y * U1 x y
def Z (x y : G) := (M x y)⁻¹ * M x⁻¹ y
def omega (x y : G) := X x y * Y x y * Z x y
end Burnside.Words

end Burnside5
