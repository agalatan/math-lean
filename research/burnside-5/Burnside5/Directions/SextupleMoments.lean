-- Burnside5/Directions/SextupleMoments.lean
import Std

namespace Burnside5

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
namespace Burnside.SextupleMoments

abbrev K := Fin 5

def second (t : K) := 3 * t * (t - 1)
def third (t : K) := t * (t - 1) * (t - 2)
def aff (x y t : K) := x + (t - 1) * (y - x)

/-- Five sites of equal nonzero mass m, one of them repeated. The root
    weights at the repeated site are u,v with u+v=m. The site parameter
    there is s. The remaining sites s+1,...,s+4 have labels x,y,z,w.
    For any single quartic coordinate, three vanishing moments force
    affine means. A zero global binomial square also forces equality
    of the two individual labels at s. -/
theorem repeated : ∀ u v : K, u ≠ 0 → v ≠ 0 → u+v ≠ 0 →
    ∀ s a b x y z w : K,
    let m := u + v
    let row := fun f : K → K =>
      f s*(u*a+v*b) + m*(f (s+1)*x + f (s+2)*y + f (s+3)*z + f (s+4)*w)
    row (fun _ => 1) = 0 → row id = 0 → row second = 0 →
    z = aff x y 3 ∧ w = aff x y 4 ∧ u*a+v*b = m*aff x y 0 ∧
    (u*second a+v*second b+m*(second x+second y+second z+second w) = 0 ↔
      a = b) := by native_decide

/-- Two active roots of opposite nonzero weights. Any coordinate with
    zero weighted sum agrees, as do all its binomial powers. -/
theorem common : ∀ u v : K, u ≠ 0 → u+v=0 →
    ∀ x y : K, u*x+v*y=0 → x=y ∧ u*third x+v*third y=0 := by native_decide

/-- The nonzero d moment and cd moment determine the shared c digit. -/
theorem active : ∀ u v : K, u ≠ 0 → u+v=0 →
    ∀ x y d e : K, u*x+v*y=0 → u*d+v*e=2 → u*x*d+v*y*e=3 →
    x=4 ∧ y=4 := by native_decide

/-- Three distinct quadratic cells. After normalizing the first
    nonzero c moment to one, both remaining c moments are unique
    and nonzero. Cubing is inversion in the multiplicative group. -/
theorem normalized : ∀ a b c : K, a ≠ b → a ≠ c → b ≠ c →
    ∀ x y : K, (1+x+y=0 ∧ a+b*x+c*y=0) ↔
    (x=(c-a)*(b-c)^3 ∧ y=(a-b)*(b-c)^3 ∧ x ≠ 0 ∧ y ≠ 0) := by native_decide

end Burnside.SextupleMoments

end Burnside5
