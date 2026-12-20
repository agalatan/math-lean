import Reduced
import Burnside5.Core.Cascade

namespace IntegralWalk
open Burnside5 Burnside5.Burnside Burnside5.Burnside.Residual
open Subgroup

theorem in_every_image {H G : Type} [Group H] [Group G] {x y : H}
    (law : Five H) (gen : closure ({x,y} : Set H) = ⊤)
    (f : K H →* G) (hne : f.ker ≠ ⊤) (i : ℕ)
    (w : List (NZ × NZ)) (hw : w ≠ []) :
    let a := f (Cascade.term law x y i)
    let b := f (Cascade.term law x y (i+1))
    blocks (X (norm a) (norm b)) (Y (norm a) (norm b)) w ≠ 1 := by
  have five (z : K H) : (f z)^5 = 1 := by
    rw [← map_pow, show z^5 = 1 from Subtype.ext (law z.val), map_one]
  exact integral_pair _ _ (five _) (five _) (Cascade.infinite_image law gen f hne i) w hw

#print axioms in_every_image
end IntegralWalk
