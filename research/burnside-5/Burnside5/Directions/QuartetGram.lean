-- Burnside5/Directions/QuartetGram.lean
import Std

namespace Burnside5

namespace Burnside.QuartetGram

abbrev K := Fin 5

/-- If the only nonzero entry of the raw quartic second matrix of
    a zero-mass quartet with zero first moments is ff, then d and
    e are constant. Use (x,y,z,t) = f and use (p,q,r,s) first for d,
    then for e. The statement includes the unnormalized weights. -/
theorem rank_one : ∀ a b c d : K,
    a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → a+b+c+d = 0 →
    ∀ x y z t : K, a*x+b*y+c*z+d*t = 0 →
      a*x*x+b*y*y+c*z*z+d*t*t ≠ 0 →
      ∀ p q r s : K, a*p+b*q+c*r+d*s = 0 →
        a*p*p+b*q*q+c*r*r+d*s*s = 0 →
        a*p*x+b*q*y+c*r*z+d*s*t = 0 →
        p=q ∧ q=r ∧ r=s := by native_decide

/-- Zero first G does not allow deleting ordinary fifth squares.
    The weights are 1,4,1,4 and the four digits are 1,0,4,0. -/
theorem second_can_survive :
    (1+4+1+4 : K) = 0 ∧ (1+4 : K) = 0 ∧ (1+4*4 : K) = 2 := by decide

end Burnside.QuartetGram

end Burnside5
