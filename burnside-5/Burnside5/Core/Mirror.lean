-- Burnside5/Core/Mirror.lean
import Burnside5.Core.EngelCriterion

/-! Transformations of finite pairs in exponent five. -/
namespace Burnside.Mirror
open Subgroup
variable {G : Type*} [Group G]

def root (a : G) := a ^ 3
def z (a b : G) := root ((a⁻¹)^2 * (b⁻¹)^2)
def M (a b : G) := a * z a b * b
def D (a b : G) := (cj a b⁻¹)⁻¹ * cj a b
def T (x y : G) := cj x y
def P (x y : G) := M x (T x y)
def Q (x y : G) := D (P x y) (T x y)
def W (x y : G) := M (Q x y) (T x y)
def test (w t y : G) := cm w (cj (cj w t) y)
abbrev F (a b : G) := Finite (closure ({a,b} : Set G))

theorem square_root (h : Five G) (a : G) : root a ^ 2 = a := by
  rw [root,← pow_mul,show 3 * 2 = 5+1 by rfl,pow_succ,h,one_mul]

theorem root_square (h : Five G) (a : G) : root (a^2) = a := by
  rw [root,← pow_mul,show 2 * 3 = 5+1 by rfl,pow_succ,h,one_mul]

theorem unique (h : Five G) {a b : G} (e : a ^ 2 = b) : a = root b := by
  rw [← e,root_square h]

theorem M_formula (h : Five G) (a b : G) : M a b = a * (b^2 * a^2)^2 * b := by
  have inv (c : G) : root c⁻¹ = c^2 := by
    apply Eq.symm
    apply unique h
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_mul,← pow_succ]
    exact h c
  rw [M,z,inv_pow,inv_pow,← mul_inv_rev,inv]

theorem cancellation (h : Five G) (a b : G) :
    (a * z a b) * cj (a * z a b) (z a b) = (b⁻¹)^2 := by
  calc
    _ = a^2 * z a b ^ 2 := by unfold cj; simp only [pow_two]; group
    _ = _ := by rw [z,square_root h,inv_pow,mul_inv_cancel_left]

private theorem left (a b : G) : a ∈ closure ({a,b} : Set G) :=
  subset_closure (Set.mem_insert _ _)
private theorem right (a b : G) : b ∈ closure ({a,b} : Set G) :=
  subset_closure (by simp)

theorem M_finite (h : Five G) (a b : G) : F (M a b) b ↔ F a b := by
  let r := a * z a b
  have e : r * cj r (z a b) = (b⁻¹)^2 := cancellation h a b
  have recover (L : Subgroup G) (hr : r ∈ L) (hu : cj r (z a b) ∈ L) : b ∈ L := by
    have hh := L.pow_mem (L.mul_mem hr hu) 3
    rw [e,← show root ((b⁻¹)^2) = ((b⁻¹)^2)^3 by rfl,root_square h] at hh
    exact L.inv_mem_iff.mp hh
  have e₁ : closure ({M a b,b} : Set G) = closure ({r,cj r (z a b)} : Set G) := by
    apply le_antisymm <;> apply (closure_le _).mpr <;> apply Set.pair_subset_iff.mpr
    · let L := closure ({r,cj r (z a b)} : Set G)
      have hr := left r (cj r (z a b))
      have hb := recover L hr (right _ _)
      exact ⟨L.mul_mem hr hb,hb⟩
    · let L := closure ({M a b,b} : Set G)
      have hb := right (M a b) b
      have hr : r ∈ L := by
        have hh := L.mul_mem (left (M a b) b) (L.inv_mem hb)
        rwa [M,mul_inv_cancel_right] at hh
      refine ⟨hr,?_⟩
      rw [show cj r (z a b) = r⁻¹ * (b⁻¹)^2 by rw [← e,inv_mul_cancel_left]]
      exact L.mul_mem (L.inv_mem hr) (L.pow_mem (L.inv_mem hb) _)
  have e₂ : closure ({r,z a b} : Set G) = closure ({a,b} : Set G) := by
    apply le_antisymm <;> apply (closure_le _).mpr <;> apply Set.pair_subset_iff.mpr
    · let L := closure ({a,b} : Set G)
      have ha := left a b
      have hb := right a b
      have hz : z a b ∈ L := L.pow_mem (L.mul_mem (L.pow_mem (L.inv_mem ha) 2)
        (L.pow_mem (L.inv_mem hb) 2)) 3
      exact ⟨L.mul_mem ha hz,hz⟩
    · let L := closure ({r,z a b} : Set G)
      have hr := left r (z a b)
      have hz := right r (z a b)
      refine ⟨?_,recover L hr (L.mul_mem (L.mul_mem (L.inv_mem hz) hr) hz)⟩
      have hh := L.mul_mem hr (L.inv_mem hz)
      rwa [show r * (z a b)⁻¹ = a by unfold r; group] at hh
  unfold F
  rw [e₁,Single.adjacent h,e₂]

theorem second_square (h : Five G) (a b : G) : F a (b^2) ↔ F a b := by
  have e : closure ({a,b^2} : Set G) = closure ({a,b} : Set G) := by
    apply le_antisymm <;> apply (closure_le _).mpr <;> apply Set.pair_subset_iff.mpr
    · exact ⟨left _ _, (closure ({a,b} : Set G)).pow_mem (right _ _) _⟩
    · refine ⟨left _ _,?_⟩
      have hh : root (b^2) ∈ closure ({a,b^2} : Set G) :=
        (closure ({a,b^2} : Set G)).pow_mem (right _ _) 3
      rwa [root_square h] at hh
  unfold F; rw [e]

theorem second_inverse (a b : G) : F a b⁻¹ ↔ F a b := by
  have e : closure ({a,b⁻¹} : Set G) = closure ({a,b} : Set G) := by
    apply le_antisymm <;> apply (closure_le _).mpr <;> apply Set.pair_subset_iff.mpr
    · exact ⟨left _ _, (closure ({a,b} : Set G)).inv_mem (right _ _)⟩
    · exact ⟨left _ _, (closure ({a,b⁻¹} : Set G)).inv_mem_iff.mp (right _ _)⟩
  unfold F; rw [e]

theorem conjugated (a b : G) : F (cj a b) b ↔ F a b := by
  have e : closure ({cj a b,b} : Set G) = closure ({a,b} : Set G) := by
    apply le_antisymm <;> apply (closure_le _).mpr <;> apply Set.pair_subset_iff.mpr
    · let L := closure ({a,b} : Set G)
      have hb := right a b
      exact ⟨L.mul_mem (L.mul_mem (L.inv_mem hb) (left _ _)) hb,hb⟩
    · let L := closure ({cj a b,b} : Set G)
      have hb := right (cj a b) b
      refine ⟨?_,hb⟩
      have hh := L.mul_mem (L.mul_mem hb (left (cj a b) b)) (L.inv_mem hb)
      rwa [show b * cj a b * b⁻¹ = a by unfold cj; group] at hh
  unfold F; rw [e]

theorem D_formula (a b : G) : D a b = cm (cj a b⁻¹) (b^2) := by
  unfold D cm cj
  group

theorem D_finite (h : Five G) (a b : G) : F (D a b) b ↔ F a b := by
  calc
    _ ↔ F (D a b) (b^2) := (second_square h _ _).symm
    _ ↔ F (cj a b⁻¹) (b^2) := by rw [D_formula]; exact Engel.step h _ _
    _ ↔ F (cj a b⁻¹) b := second_square h _ _
    _ ↔ F (cj a b⁻¹) b⁻¹ := (second_inverse _ _).symm
    _ ↔ F a b⁻¹ := conjugated _ _
    _ ↔ F a b := second_inverse _ _

theorem W_finite (h : Five G) (x y : G) : F (W x y) (T x y) ↔ F x y := by
  rw [W,M_finite h,Q,D_finite h,P,M_finite h]
  exact Single.adjacent h x y

theorem M_symm (h : Five G) (a b : G) : M a⁻¹ b⁻¹ = M a b := by
  have zz : z a b ^ 2 = (a⁻¹)^2 * (b⁻¹)^2 := square_root h _
  have s : z a⁻¹ b⁻¹ = (b⁻¹)^2 * (z a b)⁻¹ * b^2 := by
    apply Eq.symm
    apply unique h
    rw [inv_inv,inv_inv]
    calc
      _ = (b⁻¹)^2 * (z a b ^ 2)⁻¹ * b^2 := by simp only [pow_two]; group
      _ = _ := by rw [zz,mul_inv_rev,inv_pow a,inv_pow b,inv_inv,inv_inv,inv_mul_cancel_left]
  have e : (b⁻¹)^2 = a^2 * z a b ^ 2 := by
    rw [zz,inv_pow a,mul_inv_cancel_left]
  rw [M,s,e,M]
  simp only [pow_two]
  group

theorem D_symm (a b : G) : D a b⁻¹ = (D a b)⁻¹ := by
  simp only [D,inv_inv,mul_inv_rev]

theorem W_symm (h : Five G) (x y : G) : W x⁻¹ y = W x y := by
  have et : T x⁻¹ y = (T x y)⁻¹ := by simp [T,cj,mul_assoc]
  have ep : P x⁻¹ y = P x y := by rw [P,P,et,M_symm h]
  have eq : Q x⁻¹ y = (Q x y)⁻¹ := by rw [Q,Q,ep,et,D_symm]
  rw [W,W,eq,et,M_symm h]

theorem W_map {H : Type*} [Group H] (f : G →* H) (x y : G) :
    f (W x y) = W (f x) (f y) := by
  simp only [W,Q,P,T,M,D,cj,z,root,map_mul,map_inv,map_pow]

theorem W_shift (x y a : G) (e : Commute x a) : W x (a*y) = W x y := by
  have t : T x (a*y) = T x y := by
    rw [T,T,show cj x (a*y) = cj (cj x a) y by unfold cj; group,Triangle.cj_fix e]
  simp only [W,Q,P,t]

theorem M_vanish (h : Five G) {a b : G} (e : Commute a b) : M a b = 1 := by
  have sz : z a b = a⁻¹ * b⁻¹ := by
    apply Eq.symm
    apply unique h
    exact e.inv_left.inv_right.mul_pow 2
  rw [M,sz]
  group

theorem D_vanish {a b : G} (e : Commute a b) : D a b = 1 := by
  rw [D,Triangle.cj_fix e,Triangle.cj_fix e.inv_right,inv_mul_cancel]

#print axioms W_finite
#print axioms W_symm
end Burnside.Mirror
