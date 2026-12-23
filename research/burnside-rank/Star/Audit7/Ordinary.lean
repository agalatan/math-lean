import Audit7.One
import Audit7.Reflection
/-! Specialization of the common test to the ordinary Burnside group. -/
namespace Wheel125.Ordinary
open BurnsideFrontier Subgroup Wheel125.One Wheel125.Polygon

def a : B := v 0 * v 1
def b : B := v 3
def f : B := a^2 * v 0
def g : B := (a^2)⁻¹ * v 2 * b^3
def Kc := triple (v 2) (v 3) (v 4)
def Kn := triple (v 0) (v 3) (v 1)
def t := test rho a b f g

theorem fw5 : a * v 2 * b * v 4 = 1 := forward burnside25_exponent_five x y
theorem bw5 : v 4 * b * v 2 * v 1 * v 0 = 1 := backward burnside25_exponent_five x y

theorem eq4 : v 4 = (a * v 2 * b)⁻¹ := eq_inv_of_mul_eq_one_right fw5

theorem arm4 : b^2 * g⁻¹ * (a^3)⁻¹ = v 4 := by
  rw [eq4]
  unfold g
  simp only [pow_succ,pow_zero,one_mul]
  group

theorem arm2 : a^2 * g * (b^3)⁻¹ = v 2 := by
  unfold g
  group

theorem arm1 : byx f a = v 1 * v 0 := by
  unfold byx f a
  simp only [pow_two]
  group

theorem ra : rho a = a⁻¹ := by rw [a,map_mul,r0,r1,mul_inv_rev]
theorem rb : rho b = b⁻¹ := r3

theorem bal (u : B) : (u^3)⁻¹ = u^2 := by
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_add]
  exact burnside25_exponent_five u

theorem actual : Data rho a b f g := by
  refine ⟨burnside25_exponent_five,involution,ra,rb,?_,?_,?_⟩
  · rw [f,map_mul,map_pow,ra,r0]
    have q : (v 1)⁻¹ = a⁻¹ * v 0 := by unfold a;group
    rw [q,← mul_assoc,← pow_succ,inv_pow,bal]
  · rw [g,map_mul,map_mul,map_inv,map_pow,map_pow,ra,rb,r2,eq4,inv_inv,
      inv_pow,inv_inv,inv_pow,bal b]
    have e : (a^2)⁻¹ = a^3 := by rw [← bal a,inv_inv]
    rw [e]
    simp only [pow_succ,pow_zero,one_mul]
    group
  · rw [arm4,arm1]
    have e := bw5
    rw [← arm2] at e
    simpa only [mul_assoc] using e

theorem leTriple {u v w : B} {K : Subgroup B} (i : u ∈ K) (j : v ∈ K)
    (k : w ∈ K) : triple u v w ≤ K := by
  unfold triple
  rw [closure_le]
  intro y h
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with rfl|rfl|rfl
  · exact i
  · exact j
  · exact k


theorem eqKc : Kc = triple a b g := by
  obtain ⟨i,j,k⟩ := marks (v 2) (v 3) (v 4)
  have e : a ∈ Kc := by
    have r : a * (v 2 * b * v 4) = 1 := by simpa only [mul_assoc] using fw5
    rw [eq_inv_of_mul_eq_one_left r]
    exact Kc.inv_mem (Kc.mul_mem (Kc.mul_mem i j) k)
  apply le_antisymm
  · obtain ⟨u,w,z⟩ := marks a b g
    let T := triple a b g
    apply leTriple
    · rw [← arm2]
      exact T.mul_mem (T.mul_mem (T.pow_mem u 2) z) (T.inv_mem (T.pow_mem w 3))
    · exact w
    · rw [← arm4]
      exact T.mul_mem (T.mul_mem (T.pow_mem w 2) (T.inv_mem z)) (T.inv_mem (T.pow_mem u 3))
  · exact leTriple e j (Kc.mul_mem (Kc.mul_mem (Kc.inv_mem (Kc.pow_mem e 2)) i) (Kc.pow_mem j 3))

theorem eqKn : Kn = triple a b f := by
  obtain ⟨i,j,k⟩ := marks (v 0) (v 3) (v 1)
  have e : a ∈ Kn := Kn.mul_mem i k
  apply le_antisymm
  · obtain ⟨u,w,z⟩ := marks a b f
    let T := triple a b f
    have q : v 0 ∈ T := by
      have c := T.mul_mem (T.inv_mem (T.pow_mem u 2)) z
      simpa only [f,inv_mul_cancel_left] using c
    apply leTriple q w
    have c := T.mul_mem (T.inv_mem q) u
    simpa only [a,inv_mul_cancel_left] using c
  · exact leTriple e j (Kn.mul_mem (Kn.pow_mem e 2) i)

theorem sameTest : (t ∈ Kc ↔ f ∈ normalizer Kc) ∧ (t ∈ Kn ↔ g ∈ normalizer Kn) := by
  rw [eqKc,eqKn]
  exact ⟨consecutive actual,nonconsecutive actual⟩

#print axioms actual
#print axioms sameTest
end Wheel125.Ordinary
