-- Burnside5/Directions/QuartetShape.lean
import Std

namespace Burnside5

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

namespace Burnside.QuartetShape

abbrev K := Fin 5

def dot (a b c d w x y z : K) := a*w+b*x+c*y+d*z

def distinct (a b c d : K) : Bool :=
  a != b && a != c && a != d && b != c && b != d && c != d

def distinctPoints (w x y z i j k l : K) : Bool :=
  let a := (w,i)
  let b := (x,j)
  let c := (y,k)
  let d := (z,l)
  a != b && a != c && a != d && b != c && b != d && c != d

def twoPairs (a b c d w x y z i j k l : K) : Bool :=
  a+b == 0 && c+d == 0 && w == x && y == z && i == j && k == l && (w != y || i != k)

def onLine (a b c d w x y z v : K) : Bool :=
  x == w+(b-a)*v && y == w+(c-a)*v && z == w+(d-a)*v

def along (a b c d w x y z i j k l : K) : Bool :=
  distinct a b c d && distinctPoints w x y z i j k l &&
  (List.finRange 5).any fun r =>
    onLine a b c d w x y z r && (List.finRange 5).any fun s =>
    (r != 0 || s != 0) && onLine a b c d i j k l s

/-- Two coordinates with common weights. The first, pure second and
    mixed second sums vanish. No normalizing assumption on the points. -/
theorem shape : ∀ a b c d : K, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → a+b+c+d=0 →
    ∀ w x y z : K, dot a b c d w x y z = 0 →
    dot a b c d (w*w) (x*x) (y*y) (z*z) = 0 →
    ∀ i j k l : K, dot a b c d i j k l = 0 →
    dot a b c d (i*i) (j*j) (k*k) (l*l) = 0 →
    dot a b c d (w*i) (x*j) (y*k) (z*l) = 0 →
    (w=x ∧ x=y ∧ y=z ∧ i=j ∧ j=k ∧ k=l) ∨
    twoPairs a b c d w x y z i j k l = true ∨
    twoPairs a c b d w y x z i k j l = true ∨
    twoPairs a d b c w z x y i l j k = true ∨
    along a b c d w x y z i j k l = true := by native_decide

def second (x : K) := 3*x*(x-1)
def third (x : K) := x*(x-1)*(x-2)
def sumOver (a b c d : K) (f : K → K) := dot a b c d (f a) (f b) (f c) (f d)

/-- Parametrizing a singleton by its own weight absorbs all scale factors. -/
theorem third_moments : ∀ a b c d : K,
    a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → distinct a b c d = true →
    ∀ p q u v : K,
    sumOver a b c d (fun t => third (p+t*u)) = -u*u*u ∧
    sumOver a b c d (fun t => second (p+t*u)*(q+t*v)) = -3*u*u*v ∧
    sumOver a b c d (fun t => (p+t*u)*second (q+t*v)) = -3*u*v*v ∧
    sumOver a b c d (fun t => third (q+t*v)) = -v*v*v := by native_decide

/-- If the weighted quartic sum and its linear multiple in the nonzero
    parameter are zero, the four quartic entries are affine in it. -/
theorem affine_entries : ∀ a b c d : K,
    a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → distinct a b c d = true →
    ∀ w x y z : K, dot a b c d w x y z = 0 →
    dot a b c d (a*w) (b*x) (c*y) (d*z) = 0 →
    (List.finRange 5).any (onLine a b c d w x y z) = true := by native_decide

def mid (x y : K) := 3*(x+y)
def diff (r x y : K) := r*(x-y)

/-- r is the weight after any common rescaling. Cubic products
    require a correction by the inverse of 4 r². -/
theorem pair_products : ∀ r x y z X Y Z : K, r ≠ 0 →
    diff r (x*y) (X*Y) = mid x X * diff r y Y + mid y Y * diff r x X ∧
    diff r (x*y*z) (X*Y*Z) =
       mid x X * mid y Y * diff r z Z +
       mid x X * mid z Z * diff r y Y +
       mid y Y * mid z Z * diff r x X +
       (4*r*r)^3 * diff r x X * diff r y Y * diff r z Z := by native_decide

end Burnside.QuartetShape

end Burnside5
