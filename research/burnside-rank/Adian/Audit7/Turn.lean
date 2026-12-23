import Audit7.Criterion

namespace Wheel125.Mirror
open BurnsideFrontier Subgroup

variable {G : Type*} [Group G]

theorem swap_words (five : IsExponentFive G) {a u v m : G}
    (h : mid u v = m) (k : mid (cj u a) (cj v a⁻¹) = m) :
    (m*u⁻¹) * (a * (m*a*m⁻¹)) * (m*u⁻¹)⁻¹ = (m*a*m⁻¹) * a := by
  have d := recover five u v
  have f := recover five (cj u a) (cj v a⁻¹)
  rw [h] at d
  rw [k,← d] at f
  calc
    _ = m * a * m⁻¹ * (m * (cj u a)⁻¹ * m) * a * m⁻¹ * u * m⁻¹ := by
      unfold cj
      group
    _ = _ := by rw [f]; unfold cj; group

theorem no_swap (five : IsExponentFive G) {t p q : G}
    (h : t*p*t⁻¹=q) (k : t*q*t⁻¹=p) : p=q := by
  have z : t^2*t^2*t=1 := by rw [show t^2*t^2*t=t^5 by group, five]
  calc
    _ = t^2*(t^2*q*(t^2)⁻¹)*(t^2)⁻¹ := by
      rw [← h]
      calc
        _ = (t^2*t^2*t)*p*(t^2*t^2*t)⁻¹ := by rw [z]; group
        _ = _ := by group
    _ = q := by
      have hq : t^2*q*(t^2)⁻¹=q := by
        calc
          _ = t*(t*q*t⁻¹)*t⁻¹ := by rw [pow_two]; group
          _ = _ := by rw [k,h]
      rw [hq,hq]

/-- A constant three-term line forces commutation of the two steps
after transport by the common midpoint for opposite shifts.
No free-group hypothesis is needed. -/
theorem line (five : IsExponentFive G) {a u v m : G}
    (h : mid u v = m)
    (k : mid (cj u a) (cj v a⁻¹) = m)
    (l : mid (cj u a⁻¹) (cj v a) = m) :
    Commute a (m*a*m⁻¹) := by
  have e := swap_words five h k
  have d := swap_words five (a:=a⁻¹) h (by rwa [inv_inv])
  exact no_swap five e (by
    have d' := congrArg (fun w : G => w⁻¹) d
    simpa only [mul_inv_rev,inv_inv,mul_assoc] using d')

theorem opposite (five : IsExponentFive G) {y u v m : G}
    (h : mid u v = m)
    (k : mid (cj u y) (cj v y⁻¹) = m)
    (l : mid (cj u y⁻¹) (cj v y) = m) :
    Finite (closure ({y,m} : Set G)) := by
  have d := line five h k l
  have f := exponent_five_commute_adjacent_finite (x:=y) (y:=m⁻¹) five (by rwa [inv_inv])
  let L := closure ({y,m⁻¹} : Set G)
  have hy : y ∈ L := subset_closure (by simp)
  have hm : m⁻¹ ∈ L := subset_closure (by simp)
  have le : closure ({y,m} : Set G) ≤ L := by
    rw [closure_le, Set.pair_subset_iff]
    exact ⟨hy,by simpa using L.inv_mem hm⟩
  exact Finite.of_injective _ (Subgroup.inclusion_injective le)

#print axioms line
#print axioms opposite
end Wheel125.Mirror
