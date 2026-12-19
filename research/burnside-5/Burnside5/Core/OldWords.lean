-- Burnside5/Core/OldWords.lean
import Burnside5.Core.Recover

namespace Burnside5

namespace Burnside.Old
variable {G : Type*} [Group G]
def W (x y : G) := cm (Words.T x y) (cj (Words.c x y) y * (Words.c x y)⁻¹)
def p (x y : G) := x⁻¹ * (y^2)⁻¹
def q (x y : G) := x⁻¹ * y⁻¹ * x⁻¹ * y * x⁻¹ * y
def r (x y : G) := x⁻¹ * y⁻¹ * x * y⁻¹
def t (x y : G) := (x^2)⁻¹ * (y^2)⁻¹
def A (x y : G) := cj (W x y) (p x y) * cj (W x y) (q x y)
def D (x y : G) := cj (cm (A x y) (r x y)) ((x^2)⁻¹)
def U (x y : G) := cj (D x y) (t x y) * cj (D x y) (t x y)⁻¹
def ell (x y : G) := cj (Words.c x y)⁻¹ y
def Three (x y : G) : Prop :=
  A (x^2) y = A x y ∧ U (x^2) y = U x y ∧ cj (U x (y^2)) (ell x y) = (U x y)^2
def W0 (x y : G) := cj (W x y) x⁻¹
def t1 (x y : G) := x⁻¹ * y
def t2 (x y : G) := (y^2)⁻¹ * x⁻¹
def a1 (x y : G) := x⁻¹ * y⁻¹ * (x^2)⁻¹ * y
def a2 (x y : G) := x * y * x * y⁻¹
def V (x y : G) := W0 x y * (cm (W0 ((y^2)⁻¹*x) y⁻¹) (t1 x y))⁻¹
def Z (x y : G) := (cm (V (x*y⁻¹) y⁻¹) (t2 x y))⁻¹ * V x y
def L (x y : G) := cj (Z x y) (a1 x y) * cj (Z x y) (a2 x y)
def Q (x y : G) (i : ℕ) := cj (L x y) (x^(2*i)) * (L x y)⁻¹ * (cj (L x y) (x^(4*i)))⁻¹
def M (x y : G) (i : ℕ) := cj (cm (Q x y i) y) (x^i)
def Two (x y : G) : Prop :=
  L (x^2) y = L x y ∧ L x (y^2) * (M x y 1)⁻¹ * M x y 2 = L x y

theorem map_L {J : Type*} [Group J] (f : G →* J) (x y : G) : f (L x y) = L (f x) (f y) := by
  simp only [L,Z,V,a1,a2,W0,W,t1,t2,Words.T,Words.c,Words.D,cj,cm,map_mul,map_inv,map_pow]
end Burnside.Old

end Burnside5
