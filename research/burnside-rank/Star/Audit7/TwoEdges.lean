import Audit7.Overlap
/-! Evaluating the two words in any image. -/
namespace Wheel125.Ordinary
open BurnsideFrontier Subgroup Wheel125.One Wheel125.Polygon

variable {G : Type*} [Group G]

def four (u w : G) := comm (comm (comm (comm u w) w) w) w
def other := four a b

theorem inBoth : U ∈ Kc ⊓ Kn ∧ other ∈ Kc ⊓ Kn := by
  have r : b ∈ Kc ⊓ Kn :=
    ⟨(marks (v 2) (v 3) (v 4)).2.1,(marks (v 0) (v 3) (v 1)).2.1⟩
  exact ⟨deep,commIn (commIn (commIn (commIn overlap.1 r) r) r) r⟩

theorem doubleEngel (h : IsExponentFive G) (u w : G)
    (hu : comm (comm u w) w = 1) : Finite (pair u w) := by
  let c := comm u w
  have eq : c⁻¹*w*c = w := by
    calc
      _ = w * (comm c w)⁻¹ := by unfold One.comm; group
      _ = w := by rw [show comm c w = 1 from hu,inv_one,mul_one]
  rw [← reducePair h u w,flipPair]
  exact exponent_five_commute_adjacent_finite h (by change Commute w (c⁻¹*w*c); rw [eq])

theorem fourEngel (h : IsExponentFive G) (u w : G)
    (hu : four u w = 1) : Finite (pair u w) := by
  rw [← reducePair h u w,← reducePair h (comm u w) w]
  exact doubleEngel h _ _ hu

theorem transport (π : B →* G) (l : π U = 1) (r : π other = 1)
    (h : IsExponentFive G) :
    Finite (pair (π a) (π m)) ∧ Finite (pair (π a) (π b)) := by
  constructor
  · apply doubleEngel h
    simpa only [U,One.comm,map_mul,map_inv] using l
  · apply fourEngel h
    simpa only [other,four,One.comm,map_mul,map_inv] using r

#print axioms inBoth
#print axioms transport
end Wheel125.Ordinary
