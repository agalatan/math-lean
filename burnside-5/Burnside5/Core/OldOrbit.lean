-- Burnside5/Core/OldOrbit.lean
import Burnside5.Core.Words

namespace Burnside5

namespace Burnside.Old
open Words
variable {G : Type*} [Group G]

def g (x y : G) := cj (c x y) y * (c x y)⁻¹

def reflected (x y : G) (r : Bool) :=
  if r then cj (g (cj x y) y⁻¹) (D x y) else g x y

def shifted (x y : G) (m : ℕ) (r : Bool) :=
  reflected x (x ^ m * y) r

def orbit (x y : G) (m : ℕ) (e r : Bool) :=
  if e then cj (shifted x⁻¹ y m r) (x^2 * c x y * D x y) else shifted x y m r

end Burnside.Old

end Burnside5
