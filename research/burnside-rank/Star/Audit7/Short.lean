-- codex-2f29
import Audit7.Row

/-! The exact partner input for the radius-two test. -/
namespace Wheel125.Row
open BurnsideFrontier Subgroup Wheel125.One Wheel125.Polygon Wheel125.Ordinary
open Wheel125.DirectStar
variable {G : Type*} [Group G]

def partner (u v : G) := Finite (pair u v)

theorem inv_right (u v : G) (l : partner u v) : partner u v⁻¹ := by
  obtain ⟨i,j⟩ := genpair u v
  unfold partner at *
  exact Finite.of_injective _ (inclusion_injective (pair_le i ((pair u v).inv_mem j)))

theorem mul_partner {q : G} (c : Closed q) {u v : G} (l : partner q u) (r : partner q v) :
    partner q (u*v) := by
  have p := c _ _ (inv_right _ _ l) r
  rwa [inv_inv] at p

def five (q t : G) : Prop :=
  partner q (f1 q t) ∧ partner q (f2 q t) ∧ partner q (f3 q t) ∧
  partner q (f4 q t) ∧ partner q (f5 q t)

theorem factors (l : Finite (pair x (x5 x y))) (h : IsExponentFive G) (q t : G) : five q t := by
  refine ⟨minus_pair l h q _, minus_pair l h q _, ?_, minus_pair l h q _, ?_⟩
  · have j : Finite (pair q⁻¹ (f3 q t)) := minus_pair l h q⁻¹ _
    obtain ⟨p,r⟩ := genpair q⁻¹ (f3 q t)
    unfold partner
    exact Finite.of_injective _ (inclusion_injective (pair_le (inv_mem_iff.mp p) r))
  · have j : Finite (pair (q^2) (f5 q t)) := minus_pair l h (q^2) _
    obtain ⟨p,r⟩ := genpair (q^2) (f5 q t)
    have pp : q*q ∈ pair (q^2) (f5 q t) := by rw [← sq];exact p
    unfold partner
    exact Finite.of_injective _ (inclusion_injective (pair_le (One.square h _ q pp) r))

theorem from_product (h : IsExponentFive G) (q t : G) (l : partner q (product q t)) :
    Finite (pair q t) := by
  rw [product_eq h] at l
  let b := turn q t
  have p := inv_right _ _ l
  have i : Finite (pair q b) := by
    have k : Finite (pair q b⁻¹) := by
      apply (exponent_five_adjacent_finite_iff h q b⁻¹).mp
      rw [inv_inv]
      simpa only [partner,pair,b,mul_inv_rev,inv_inv,mul_assoc] using p
    simpa only [partner,inv_inv] using inv_right _ _ k
  exact (exponent_five_adjacent_finite_iff h q t).mp i

def Join : Prop := five x y → partner x (product x y)
theorem join_of_closed (c : Closed x) : Join := by
  rintro ⟨a,b,d,e,f⟩
  exact mul_partner c (mul_partner c (mul_partner c (mul_partner c a b) d) e) f

theorem finite_if_join (j : Join) (r : row x y = 1) : Finite B := by
  have p := reduce burnside25_exponent_five x y r
  have f : Finite (closure ({x,y} : Set B)) :=
    from_product burnside25_exponent_five x y (j (factors p burnside25_exponent_five x y))
  rw [burnside25_closure_ab] at f
  exact Finite.of_surjective (⊤ : Subgroup B).subtype fun g => ⟨⟨g,mem_top g⟩,rfl⟩

#print axioms factors
#print axioms from_product
#print axioms join_of_closed
#print axioms finite_if_join
end Wheel125.Row
