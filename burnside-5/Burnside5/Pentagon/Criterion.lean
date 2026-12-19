-- Burnside5/Pentagon/Criterion.lean
import Burnside5.Pentagon.ZLiteral

/-! The 5-fold product criterion for the signed commuting pair. -/
namespace Pentagon.Primitive
open Realization Commuting Commuting.Letters
namespace Literal
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
private abbrev l := Letter.a
private abbrev L := Letter.Aa
private abbrev r := Letter.b
private abbrev R := Letter.B

def H12 := [L,R,l,R,R,l,R,R,l,R,L,L]

theorem k_value : k a s = incl (value H12) := by
  rw [k_form cover]
  have e : value H12 = x⁻¹*y⁻¹*x*y⁻¹*y⁻¹*x*y⁻¹*y⁻¹*x*y⁻¹*x⁻¹*x⁻¹ := by
    simp only [H12,value,eval_cons,eval_nil,val,l,L,R,mul_one,mul_assoc]
  simp only [kn,l2,l3,l4,map_mul (MulAut.conj s),map_inv (MulAut.conj s),cover.x,cover.y,e,
    map_mul incl,map_inv incl]
  change _ = a⁻¹*b⁻¹*a*b⁻¹*b⁻¹*a*b⁻¹*b⁻¹*a*b⁻¹*a⁻¹*a⁻¹
  group

def J := G19 ++ act (invert H12)

theorem signed_value : g a s * (k a s)⁻¹ = incl (value J) * s := by
  rw [g_form',k_value,coeff_value,J,val_append,act_value,val_invert,map_mul incl,←incl_beta,
      map_inv incl,MulAut.conj_apply]
  group

def source := J ++ act J ++ act (act J) ++ act (act (act J)) ++ act (act (act (act J)))

theorem source_eq : g a s ^ 5 = incl (value source) := by
  have t : g a s ^ 5 = (g a s * (k a s)⁻¹)^5 := by
    rw [signed_pair.inv_right.mul_pow,inv_pow,k_five cover,inv_one,mul_one]
  rw [t,signed_value,source]
  simp only [val_append,act_value,map_mul incl]
  exact expand5 _ _ _ _ _ s cover.torsion (incl_beta _) (incl_beta _) (incl_beta _) (incl_beta _)

def turn (p d w : Word) : Word :=
  run5 (d ++ d ++ d ++ d ++ d ++ invert p ++ w ++ p)

theorem turn_iff (p d w : Word) : value (turn p d w) = 1 ↔ value w = 1 := by
  rw [turn,val_run5]
  simp only [val_append,val_invert]
  have e : value d * value d * value d * value d * value d = 1 := by
    simpa only [pow_succ,pow_zero,one_mul] using five (value d)
  rw [e,one_mul]
  constructor
  · intro h
    calc _ = value p * ((value p)⁻¹ * value w * value p) * (value p)⁻¹ := by group
         _ = _ := by rw [h]; group
  · intro h; rw [h]; group

def chain (w : Word) (ds : List (Word × Word)) :=
  ds.foldl (fun u c => turn c.1 c.2 u) w

theorem chain_iff (ds : List (Word × Word)) (w : Word) :
    value (chain w ds) = 1 ↔ value w = 1 := by
  induction ds generalizing w with
  | nil => exact Iff.rfl
  | cons c ds ih =>
    change value (chain (turn c.1 c.2 w) ds) = 1 ↔ _
    rw [ih,turn_iff]

def proofSteps : List (Word × Word) := [
  ([l,l],[l,R]),
  ([l,R,l,R,R,l,R,L,R,l,R,R,l,R,R,l,r,L,R,R,L,R,R,L,r,l,R,l,R,l,r,L,r,r,L,r,r,L,R,l,R,L,R,l,r,r,l,r,r,l,r,L,R,L,R,L,r,l,R,R,l,R,R,l,r,L,R,R,L,R,R,L,R,l,R,L,R],[R,L]),
  ([R,L,R,l,r,l,r,r,l,r,r,l,r],[r,l]),
  ([r,l,r,l,l,R,L,R,L],[R,l]),
  ([R,l],[R,L]),
  ([R,L,R,l,R,l,R,L],[L,r]),
  ([L],[R,l,R]),
  ([R,l,R,L,R,l,R,R,l,R,L],[r,L,r]),
  ([r,L,r,r],[r,r,l]),
  ([r,r,l,R],[L,r]),
  ([L],[R,l,R]),
  ([R,l,r,r,l,R,L,R],[R,R,L]),
  ([R,R,L,R],[l,r]),
  ([l,r,r,l,R,R,l,R,R,l,r],[r,r,l]),
  ([r,r,l,r,r,l,r,l,R,L,R,R,L,R,l],[R,L,R]),
  ([R,L,R,l,l,R,L,R,L,R,l,R,L,R,l,R,l,R,L,L,R,l,R,L,R,l,R,R,l,R,L,r,L,R,l,R,L,R,l,r,r,l,R,L,r,r,L,R,l,r,r],[r,r,L]),
  ([r,r,L,R,l,r,l,R,L,R,R,L,R,l,R,L,R,l,l,R,L,R,L,R,l,R,L,R,l,R,l,R],[])]

def d0 := [r]
def d1 := [L,r,l]
def d2 := [L,L,r,l,l]
def d3 := [l,l,r,L,L]
def d4 := [l,r,L]
def core := invert d0 ++ d1 ++ invert d2 ++ d3
def conjWord (d : Word) := invert d ++ core ++ d
def goalWord := conjWord d0 ++ conjWord d1 ++ conjWord d2 ++ conjWord d3 ++ conjWord d4

theorem check : chain (run5 source) proofSteps = run5 (substWord [r] [l] goalWord) := by
  decide +kernel

def swap : MulAut B :=
  (subst y x).toMulEquiv (subst y x)
    (by apply hom_ext <;> simp [subst]) (by apply hom_ext <;> simp [subst])

theorem swap_x : swap x = y := by change subst y x x = y; exact lift_x _ _ _
theorem swap_y : swap y = x := by change subst y x y = x; exact lift_y _ _ _

theorem swap_goal : value (substWord [r] [l] goalWord) = swap (value goalWord) := by
  apply val_subst swap
  · simp [value,eval,val,r,swap_x]
  · simp [value,eval,val,l,swap_y]

theorem goal_equiv : g a s ^ 5 = 1 ↔ value goalWord = 1 := by
  rw [source_eq,map_eq_one_iff incl SemidirectProduct.inl_injective]
  conv =>
    lhs
    rw [← val_run5 source,←chain_iff proofSteps,check,val_run5,swap_goal]
  exact map_eq_one_iff swap swap.injective

end Literal
open Literal

/-- bᵢ = a⁻ⁱ b aⁱ, with a = x and b = y. -/
def bi (i : ℕ) := (x^i)⁻¹ * y * x^i
def X := (bi 0)⁻¹ * bi 1 * (bi 2)⁻¹ * bi 3
def factor (i : ℕ) := (bi i)⁻¹ * X * bi i
def productCriterion := factor 0 * factor 1 * factor 2 * factor 3 * factor 4

namespace Literal
theorem d0_eq : value d0 = bi 0 := by simp [value,d0,eval,val,r,bi]
theorem d1_eq : value d1 = bi 1 := by simp [value,d1,eval,val,r,l,L,bi,mul_assoc]
theorem d2_eq : value d2 = bi 2 := by simp [value,d2,eval,val,r,l,L,bi,mul_assoc,pow_two]
theorem d3_eq : value d3 = bi 3 := by
  rw [bi,pow_succ x 2,pow_two,←triple x]
  simp [value,d3,eval,val,r,l,L,mul_assoc]
theorem d4_eq : value d4 = bi 4 := by
  rw [bi,fourth (five x)]
  simp [value,d4,eval,val,r,l,L,mul_assoc]

theorem core_eq : value core = X := by
  simp only [core,val_append,val_invert,d0_eq,d1_eq,d2_eq,d3_eq,X]

theorem goal_eq : value goalWord = productCriterion := by
  simp only [goalWord,conjWord,val_append,val_invert,core_eq,d0_eq,d1_eq,d2_eq,d3_eq,d4_eq,
    productCriterion,factor]
end Literal

theorem criterion : g a s ^ 5 = 1 ↔ productCriterion = 1 :=
  goal_equiv.trans (by rw [goal_eq])

theorem criterion_W : W = 1 ↔ productCriterion = 1 := by
  rw [←criterion,norm_eq,map_eq_one_iff incl SemidirectProduct.inl_injective]

theorem criterion_z : z = 1 ↔ productCriterion = 1 := target.trans criterion

theorem centered_criterion : pal40214 a s ^ 5 = 1 ↔ productCriterion = 1 := by
  rw [←criterion,←reduce_g cover,←map_pow]
  exact (map_eq_one_iff _ (MulAut.conj (v a s)⁻¹).injective).symm

#print axioms criterion
#print axioms criterion_z
#print axioms centered_criterion
end Pentagon.Primitive
