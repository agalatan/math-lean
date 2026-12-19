-- codex-2f29. The diagonal argument is from Burnside5/Core/FibonacciOrbit.lean.
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

namespace ThreeShifts
open Subgroup
variable {G : Type*} [Group G]

def cj (x a : G) := a⁻¹ * x * a
def diff (x a : G) := x⁻¹ * cj x a

private theorem norm (h : ∀ a : G, a^5 = 1) (x g : G) :
    x * cj x g * cj (cj x g) g * cj (cj (cj x g) g) g *
    cj (cj (cj (cj x g) g) g) g = 1 := by
  calc
    _ = (x*g⁻¹)^5*g^5 := by
      unfold cj
      simp only [pow_succ,pow_zero,one_mul]
      group
    _ = 1 := by rw [h,h,one_mul]

private theorem commute_blocks {u v t : G} (p : u*v*t = 1)
    (q : u^2*v^2*t^2 = 1) : Commute u v := by
  have eq : u*v = t⁻¹ := eq_inv_of_mul_eq_one_left p
  have a : u^2*v^2 = (u*v)^2 := by
    rw [eq,inv_pow]
    exact eq_inv_of_mul_eq_one_left q
  rw [pow_two,pow_two,pow_two] at a
  exact mul_right_cancel (mul_left_cancel
    (show u*(u*v*v) = u*(v*u*v) by simpa only [mul_assoc] using a))

private theorem cancel_prefix {p q r : G} (pq : Commute p q) (pqr : Commute p (q*r)) :
    Commute p r := by
  simpa only [inv_mul_cancel_left] using pq.inv_right.mul_right pqr

private theorem next_diagonal {a b c d e : G}
    (ab : Commute a b) (bc : Commute b c) (cd : Commute c d) (ea : Commute e a)
    (n : a*b*c*d*e = 1) (s : a^2*b^2*c^2*d^2*e^2 = 1) : Commute b d := by
  have p : (a*b)*(c*d)*e = 1 := by simpa only [mul_assoc] using n
  have q : (a*b)^2*(c*d)^2*e^2 = 1 := by
    rw [ab.mul_pow,cd.mul_pow]
    simpa only [mul_assoc] using s
  have uv := commute_blocks p q
  have all : Commute a ((a*b)*(c*d)) := by
    rw [eq_inv_of_mul_eq_one_left p]
    exact ea.symm.inv_right
  have av := cancel_prefix ((Commute.refl a).mul_right ab) all
  have bv := cancel_prefix av.symm uv.symm
  exact cancel_prefix bc bv.symm

private theorem shift_comm {x y : G} (h : Commute x y) (g : G) :
    Commute (cj x g) (cj y g) := by
  unfold Commute SemiconjBy cj
  calc
    _ = g⁻¹ * (x * y) * g := by group
    _ = _ := by rw [h.eq]; group

private theorem shift_sq (x g : G) : cj (x^2) g = (cj x g)^2 := by
  unfold cj
  rw [pow_two,pow_two]
  group

private def delta (a b : G) := a⁻¹ * b
private def second (a b c : G) := delta (delta a b) (delta b c)
private def third (a b c d : G) := delta (second a b c) (second b c d)
private def fourth (a b c d e : G) := delta (third a b c d) (third b c d e)

private theorem binomial {H : Type*} [CommGroup H] (a b c d e : H) :
    fourth a b c d e = a*b*c*d*e * (c^5 * (b^5)⁻¹ * (d^5)⁻¹) := by
  apply Additive.ofMul.injective
  simp only [fourth,third,second,delta,ofMul_mul,ofMul_inv,ofMul_pow]
  abel

private theorem shift_mul (a b g : G) : cj (a*b) g = cj a g * cj b g := by
  unfold cj
  group

private theorem shift_inv (a g : G) : cj (a⁻¹) g = (cj a g)⁻¹ := by
  unfold cj
  group

/-- Adjacent commutation forces the fourth Engel word to vanish. -/
theorem engel (five : ∀ x : G, x^5 = 1) (x g : G) (h : Commute x (cj x g)) :
    diff (diff (diff (diff x g) g) g) g = 1 := by
  let b := cj x g
  let c := cj b g
  let d := cj c g
  let e := cj d g
  have ra : cj e g = x := by
    calc
      _ = cj x (g^5) := by
        unfold e d c b cj
        simp only [pow_succ,pow_zero,one_mul]
        group
      _ = x := by rw [five]; simp [cj]
  have ab : Commute x b := h
  have bc : Commute b c := shift_comm ab g
  have cd : Commute c d := shift_comm bc g
  have de : Commute d e := shift_comm cd g
  have ea : Commute e x := ra ▸ shift_comm de g
  have n : x*b*c*d*e = 1 := norm five x g
  have s : x^2*b^2*c^2*d^2*e^2 = 1 := by
    unfold e d c b
    rw [← shift_sq,← shift_sq,← shift_sq,← shift_sq,← shift_sq,← shift_sq,← shift_sq,← shift_sq,← shift_sq,← shift_sq]
    exact norm five (x^2) g
  have bd := next_diagonal ab bc cd ea n s
  have ce : Commute c e := shift_comm bd g
  have da : Commute d x := ra ▸ shift_comm ce g
  have eb : Commute e b := shift_comm da g
  have ac : Commute x c := ra ▸ shift_comm eb g
  let S := closure ({x,b,c,d,e} : Set G)
  have hc : IsMulCommutative S := by
    apply isMulCommutative_closure
    intro u hu v hv _
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu hv
    rcases hu with rfl|rfl|rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl|rfl|rfl <;>
      first | assumption | exact Commute.refl _ | apply Commute.symm; assumption
  let : CommGroup S := Group.commGroupOfCenterEqTop (center_eq_top_iff.mpr hc)
  have eq := binomial (H := S) ⟨x,subset_closure (by simp)⟩ ⟨b,subset_closure (by simp)⟩
    ⟨c,subset_closure (by simp)⟩ ⟨d,subset_closure (by simp)⟩ ⟨e,subset_closure (by simp)⟩
  have result : fourth x b c d e = x*b*c*d*e * (c^5 * (b^5)⁻¹ * (d^5)⁻¹) :=
    congrArg Subtype.val eq
  rw [n,five,five,five,inv_one,one_mul,one_mul,one_mul] at result
  simp only [diff, shift_mul, shift_inv]
  exact result

#print axioms engel
end ThreeShifts
