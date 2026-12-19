-- burnside-5/Burnside5/Pentagon/FourthReturn.lean
import Burnside5.Pentagon.RowFormula
import Burnside5.Core.ShearBound

namespace Burnside5

/-! Classification of fourth returns modulo simultaneous conjugation. -/
namespace Pentagon.Period
open Realization Primitive Subgroup Burnside
set_option maxHeartbeats 1500000
variable {G : Type} [Group G]

theorem card_of_four_conj (h : Burnside.Five G) (p : G × G) (d : G) (e : T^[4] p = byConj d p) :
    Nat.card (closure ({p.1,p.2} : Set G)) ≤ 5^4 := by
  obtain ⟨f,t,A,Y,_,_,le⟩ := four_shear h p d e
  have := ShearRestriction.finite_of_inner h t A Y
  exact (Nat.card_le_card_of_injective _ (inclusion_injective le)).trans
    (ShearRestriction.card_of_inner h t A Y)

theorem row_step (h : Burnside.Five G) {a b u : G} (hu : u ∈ Burnside.Normalizer.N a b) :
    cj u a ∈ Burnside.Normalizer.N a b := by
  let M := Burnside.Normalizer.N a b
  induction hu using Subgroup.closure_induction with
  | one => simp [cj]
  | mul u v _ _ iu iv =>
    rw [show cj (u*v) a = cj u a * cj v a by unfold cj; group]
    exact M.mul_mem iu iv
  | inv u _ iu =>
    rw [Split.cj_inv]
    exact M.inv_mem iu
  | mem u hu =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl
    · exact subset_closure (by simp [Burnside.Normalizer.b])
    · rw [show cj (Burnside.Normalizer.b a b) a = Burnside.Normalizer.c a b by
        unfold Burnside.Normalizer.b Burnside.Normalizer.c cj; rw [pow_two]; group]
      exact subset_closure (by simp)
    · rw [show cj (Burnside.Normalizer.c a b) a = Burnside.Normalizer.f a b by
        unfold Burnside.Normalizer.c Burnside.Normalizer.f cj; group]
      exact subset_closure (by simp)
    · rw [show cj (Burnside.Normalizer.f a b) a = Burnside.Normalizer.e a b by
        unfold Burnside.Normalizer.f Burnside.Normalizer.e cj; group]
      exact subset_closure (by simp)
    · rw [show cj (Burnside.Normalizer.e a b) a = cj b (a^5) by
        unfold Burnside.Normalizer.e cj; group,h]
      simpa only [cj,inv_one,one_mul,mul_one] using
        (show b ∈ M from subset_closure (by simp))

theorem row_comm (h : Burnside.Five G) {a b u v : G} (adj : Commute b (cj b a))
    (hu : u ∈ Burnside.Normalizer.N a b) (hv : v ∈ Burnside.Normalizer.N a b) :
    Commute u v := by
  let M := Burnside.Normalizer.N a b
  let : CommGroup M := Group.commGroupOfCenterEqTop
    (center_eq_top_iff.mpr (Fibonacci.commuting_row h adj))
  exact congrArg Subtype.val (mul_comm (⟨u,hu⟩ : M) (⟨v,hv⟩ : M))

private theorem shear_row (h : Burnside.Five G) (f : B →* G) (t : G)
    (A : cj (f x) t = f x * f y) (Y : cj (f y) t = f y) :
    Commute (f marked) (cj (f marked) (f x)) := by
  have z : cj t (f x) = t * (f y)⁻¹ := by
    have e : f y = (f x)⁻¹ * cj (f x) t := by rw [A]; group
    rw [e,cj,cj]
    group
  have ut : Commute t (f y) := by
    change t * f y = f y * t
    calc
      _ = t * cj (f y) t := congrArg (t * ·) Y.symm
      _ = _ := by unfold cj; group
  have adj : Commute t (cj t (f x)) := by rw [z]; exact (Commute.refl t).mul_right ut.inv_right
  let M := Burnside.Normalizer.N (f x) t
  have mt : t ∈ M := subset_closure (by simp)
  have mb : f y ∈ M := by
    rw [show f y = (cj t (f x))⁻¹*t by rw [z]; group]
    exact M.mul_mem (M.inv_mem (row_step h mt)) mt
  have mp (b : B) (hb : f b ∈ M) : f (p x b) ∈ M := by
    rw [p,map_mul,map_mul,map_mul,map_inv,mul_assoc,mul_assoc,← mul_assoc (f x)⁻¹]
    exact M.mul_mem hb (row_step h hb)
  have mm : f marked ∈ M := by
    have e : (P^2) y = p x (p x y) := by
      rw [pow_two,MulAut.mul_apply,P_y,p,map_mul,map_mul,map_mul,map_inv,P_x,P_y]
      rfl
    rw [marked,e,MulAut.conj_apply,inv_inv,map_mul,map_mul,map_inv]
    exact row_step h (mp _ (mp _ mb))
  exact row_comm h adj mm (row_step h mm)

theorem row_of_four_conj (h : Burnside.Five G) (a b d : G) (e : T^[4] (a,b) = byConj d (a,b)) :
    Commute b (cj b a) := by
  obtain ⟨f,t,A,Y,X,H,_⟩ := four_shear h _ _ e
  have C := shear_row h f t A Y
  rw [X,H] at C
  have V := Burnside.Triangle.cj_comm C (b^2)⁻¹
  change Commute (cj (b^2) (b^2)⁻¹) (cj (cj (b^2) ((b^2)⁻¹*a*b^2)) (b^2)⁻¹) at V
  rw [show cj (b^2) (b^2)⁻¹ = b^2 by unfold cj; group,
    show cj (cj (b^2) ((b^2)⁻¹*a*b^2)) (b^2)⁻¹ = cj (b^2) a by unfold cj; group,
    Split.cj_sq] at V
  have U := ((V.pow_left 2).pow_right 2).inv_left.inv_right
  rwa [fourth h,fourth h,inv_inv,inv_inv] at U

theorem row_two (h : Burnside.Five G) {a b u : G}
    (hu : u ∈ Burnside.Normalizer.N a b) : cj u (a^2) ∈ Burnside.Normalizer.N a b := by
  rw [show cj u (a^2) = cj (cj u a) a by rw [pow_two]; unfold cj; group]
  exact row_step h (row_step h hu)

private theorem fourth_adj (h : Burnside.Five G) (a b d : G)
    (e : T^[4] (a,b) = byConj d (a,b)) : Commute d (cj d a) := by
  have adj := row_of_four_conj h a b d e
  rw [row_formula h a b adj] at e
  let M := Burnside.Normalizer.N a b
  let v := cj (double a (double a b)) (a^2)
  have ex : a*v = d*a*d⁻¹ := congrArg Prod.fst e
  have ey : b = d*b*d⁻¹ := congrArg Prod.snd e
  have mv : v ∈ M := by
    have mb : b ∈ M := subset_closure (by simp)
    have mc : double a b ∈ M := M.mul_mem mb (row_step h mb)
    exact row_two h (M.mul_mem mc (row_step h mc))
  have D : cj d a = v * d := by
    calc
      _ = a⁻¹*(d*a*d⁻¹)*d := by unfold cj; group
      _ = _ := by rw [← ex]; group
  let P (u : G) := u ∈ M ∧ Commute d u
  have step {u : G} (U : P u) : P (cj u a) := by
    have um := row_step h U.1
    have c := Burnside.Triangle.cj_comm U.2 a
    rw [D] at c
    have c' := (row_comm h adj mv um).inv_left.mul_left c
    rw [inv_mul_cancel_left] at c'
    exact ⟨um,c'⟩
  have step2 {u : G} (U : P u) : P (double a u) :=
    ⟨M.mul_mem U.1 (step U).1,U.2.mul_right (step U).2⟩
  have B : P b := ⟨subset_closure (by simp),(eq_mul_inv_iff_mul_eq.mp ey).symm⟩
  have K : P v := by
    unfold v
    rw [show ∀ u : G, cj u (a^2) = cj (cj u a) a from fun u => by rw [pow_two]; unfold cj; group]
    exact step (step (step2 (step2 B)))
  rw [D]
  exact K.2.mul_right (Commute.refl d)

def undouble (a b : G) := (b * (a^2)⁻¹)^3 * a

private theorem double_eq (a b : G) : double a b = (b*a⁻¹)^2*a^2 := by
  unfold double cj
  simp only [pow_two]
  group

private theorem inv_double (h : Burnside.Five G) (a b : G) : undouble a (double a b) = b := by
  rw [undouble,double_eq,mul_inv_cancel_right,← pow_mul,
      show (2:ℕ)*3=5+1 by rfl,pow_succ,h,one_mul,inv_mul_cancel_right]

private theorem double_inv (h : Burnside.Five G) (a b : G) : double a (undouble a b) = b := by
  rw [double_eq,undouble,mul_inv_cancel_right,← pow_mul,
      show (3:ℕ)*2=5+1 by rfl,pow_succ,h,one_mul,inv_mul_cancel_right]

def returnLetter (a d : G) := undouble a (undouble a (cj (cj d a * d⁻¹) (a^2)⁻¹))

private theorem undouble_mem (h : Burnside.Five G) {a b u : G}
    (hu : u ∈ Burnside.Normalizer.N a b) : undouble a u ∈ Burnside.Normalizer.N a b := by
  let M := Burnside.Normalizer.N a b
  have e : undouble a u = u * cj u (a^2) * cj (cj u (a^2)) (a^2) := by
    have q : (a^2)^3 = a := by
      rw [← pow_mul,show (2:ℕ)*3=5+1 by rfl,pow_succ,h,one_mul]
    change (u * (a^2)⁻¹)^3 * a = _
    conv => lhs; rhs; rw [← q]
    unfold cj
    rw [show ∀ z : G, z^3 = z*z*z from fun z => by rw [pow_succ,pow_two],
        show (a^2)^3 = (a^2)*(a^2)*(a^2) by rw [pow_succ,pow_two (a^2)]]
    group
  rw [e]
  exact M.mul_mem (M.mul_mem hu (row_two h hu)) (row_two h (row_two h hu))

private theorem letter_mem (h : Burnside.Five G) (a d : G) :
    returnLetter a d ∈ Burnside.Normalizer.N a d := by
  let M := Burnside.Normalizer.N a d
  have md : d ∈ M := subset_closure (by simp)
  have mv := M.mul_mem (row_step h md) (M.inv_mem md)
  apply undouble_mem h
  apply undouble_mem h
  rw [show (a^2)⁻¹ = a^2*a by
        rw [inv_eq_iff_mul_eq_one,← pow_succ,← pow_add]; exact h a,
      show ∀ u : G, cj u (a^2*a) = cj (cj u (a^2)) a from fun u => by unfold cj; group]
  exact row_step h (row_two h mv)

theorem fourth_return_iff (h : Burnside.Five G) (a b d : G) :
    T^[4] (a,b) = byConj d (a,b) ↔ Commute d (cj d a) ∧ b = returnLetter a d := by
  constructor
  · intro e
    refine ⟨fourth_adj h a b d e,?_⟩
    rw [row_formula h a b (row_of_four_conj h a b d e)] at e
    have E : a * cj (double a (double a b)) (a^2) = d*a*d⁻¹ := congrArg Prod.fst e
    have eq : cj d a * d⁻¹ = cj (double a (double a b)) (a^2) := by
      apply mul_left_cancel (a := a)
      rw [E]
      unfold cj
      group
    rw [returnLetter,eq,show ∀ u : G, cj (cj u (a^2)) (a^2)⁻¹ = u from fun u => by unfold cj; group,
        inv_double h,inv_double h]
  · rintro ⟨adj,rfl⟩
    have mb := letter_mem h a d
    have ad := row_comm h adj mb (row_step h mb)
    have md : d ∈ Burnside.Normalizer.N a d := subset_closure (by simp)
    have cd := row_comm h adj md mb
    rw [row_formula h _ _ ad]
    apply Prod.ext
    · change a * cj (double a (double a (returnLetter a d))) (a^2) = d*a*d⁻¹
      rw [returnLetter,double_inv h,double_inv h]
      unfold cj
      group
    · change returnLetter a d = d * returnLetter a d * d⁻¹
      rw [cd.eq,mul_inv_cancel_right]

end Pentagon.Period

end Burnside5
