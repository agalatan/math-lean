-- Burnside5/Core/FibonacciOrbit.lean
import Burnside5.Core.Recover

namespace Burnside5

/-!
A short norm calculation. When two adjacent translates commute,
all five translates commute. This proof needs no coset certificate.
-/
namespace Burnside.Fibonacci
open Subgroup Normalizer
variable {G : Type*} [Group G] {x y : G}

private theorem norm (h : Five G) (x y : G) :
    y * b x y * c x y * f x y * e x y = 1 := by
  calc
    _ = (y*x⁻¹)^5*x^5 := by
      unfold b c f e cj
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

/-- All five cyclic translates commute once neighboring ones commute. -/
theorem commuting_row (h : Five G) (adj : Commute y (cj y x)) :
    IsMulCommutative (Normalizer.N x y) := by
  have rb : cj y x = b x y := rfl
  have rc : cj (b x y) x = c x y := by unfold b c cj; rw [pow_two]; group
  have rd : cj (c x y) x = f x y := by unfold c f cj; group
  have re : cj (f x y) x = e x y := by unfold f e cj; group
  have ra : cj (e x y) x = y := by
    rw [e,show cj (cj y (x^4)) x = cj y (x^5) by unfold cj; group,h]
    simp [cj]
  have ab : Commute y (b x y) := adj
  have bc := Triangle.cj_comm ab x
  rw [rb,rc] at bc
  have cd := Triangle.cj_comm bc x
  rw [rc,rd] at cd
  have de := Triangle.cj_comm cd x
  rw [rd,re] at de
  have ea := Triangle.cj_comm de x
  rw [re,ra] at ea
  have sq : y^2 * b x y ^ 2 * c x y ^ 2 * f x y ^ 2 * e x y ^ 2 = 1 := by
    unfold b c f e
    rw [← Split.cj_sq,← Split.cj_sq,← Split.cj_sq,← Split.cj_sq]
    exact norm h x (y^2)
  have bd := next_diagonal ab bc cd ea (norm h x y) sq
  have ce := Triangle.cj_comm bd x
  rw [rc,re] at ce
  have da := Triangle.cj_comm ce x
  rw [rd,ra] at da
  have eb := Triangle.cj_comm da x
  rw [re,rb] at eb
  have ac := Triangle.cj_comm eb x
  rw [ra,rc] at ac
  apply isMulCommutative_closure
  intro u hu v hv _
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu hv
  rcases hu with rfl|rfl|rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl|rfl|rfl <;>
    first | assumption | exact Commute.refl _ | apply Commute.symm; assumption

theorem finite_marked (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (adj : Commute x (cj x y)) : Finite G := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  let S := Normalizer.N y x
  have : S.FiniteIndex := Normalizer.finiteN h y x (by rwa [Set.pair_comm])
  have cc : IsMulCommutative S := commuting_row h adj
  let : CommGroup S := Group.commGroupOfCenterEqTop (center_eq_top_iff.mpr cc)
  have : Finite S := CommGroup.finite_of_fg_isMulTorsion _ ((Residual.torsion_of_five h).subgroup _)
  have ne := mul_ne_zero (Nat.card_pos (α:=S)).ne' S.index_ne_zero
  rw [Subgroup.card_mul_index] at ne
  exact Nat.finite_of_card_ne_zero ne

theorem finite_pair (h : Five G) (adj : Commute x (cj x y)) :
    Finite (closure ({x,y} : Set G)) := by
  let S := closure ({x,y} : Set G)
  let a : S := ⟨x,subset_closure (by simp)⟩
  let z : S := ⟨y,subset_closure (by simp)⟩
  have gen : closure ({a,z} : Set S) = ⊤ := by
    apply map_subtype_inj.mp
    rw [MonoidHom.map_closure,Set.image_pair,Subgroup.map_top,range_subtype]
    rfl
  exact finite_marked (fun g => Subtype.ext (h g.val)) gen (Subtype.ext adj.eq)

end Burnside.Fibonacci

end Burnside5
