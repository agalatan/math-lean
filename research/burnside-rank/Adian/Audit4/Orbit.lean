import Audit4.Actions
import Audit2.Charges

/-!
The degree-three triple has a five-point quotient. The kernel consists
of the ten indicated conjugates and their products, without any finiteness
assumption on the ordinary group or the triple.
-/

namespace Wheel125.Cubic
open Wheel125.Polynomial BurnsideFrontier

variable {G : Type*} [Group G]

def D (x y : G) : Subgroup G :=
  Subgroup.closure (Set.range fun j => eval x y (mark j))

def J (x y : G) : Subgroup G :=
  Subgroup.closure {g | ∃ (i : Fin 5) (t : W), (t = v ∨ t = w) ∧
    g = eval x y u ^ i.val * eval x y t * (eval x y u ^ i.val)⁻¹}

def lam : Cost := ⟨1,0,3,0⟩

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem shifts (t : W) (d : K)
    (ht : travel lam (base 0) t = base d) (l : K) :
    act lam (eval b25A b25B t) (base l) = base (l + d) := by
  have e : base l = shift l (base 0) := by simp [base,shift]
  rw [travelCorrect,e,shiftTravel,ht]
  rfl

theorem uAct (l : K) : act lam (eval b25A b25B u) (base l) = base (l + 3) :=
  shifts u 3 (by decide +kernel) l

theorem vwAct (t : W) (ht : t = v ∨ t = w) (l : K) :
    act lam (eval b25A b25B t) (base l) = base l := by
  have h : travel lam (base 0) t = base 0 := by
    rcases ht with rfl|rfl <;> decide +kernel
  simpa only [add_zero] using shifts t 0 h l

private def repU (i : Fin 5) := eval b25A b25B u ^ i.val
private def qU (i : Fin 5) := base ((i.val : K) * 3)

private theorem nextU (i : Fin 5) : repU i * eval b25A b25B u = repU (i+1) := by
  have h : ∀ j : Fin 5, (j+1).val = j.val+1 ∨ (j.val+1 = 5 ∧ (j+1).val = 0) := by
    decide +kernel
  unfold repU
  rw [← pow_succ]
  rcases h i with a|⟨a,b⟩
  · rw [a]
  rw [a,b,pow_zero,burnside25_exponent_five]

private def transport (g : Burnside25) : Prop :=
  ∀ i : Fin 5, ∃ j : Fin 5, repU i * g * (repU j)⁻¹ ∈ J b25A b25B ∧
    act lam g (qU i) = qU j

private theorem transportMul {g h : Burnside25} (a : transport g) (b : transport h) :
    transport (g*h) := by
  intro i
  obtain ⟨j,hj,ej⟩ := a i
  obtain ⟨k,hk,ek⟩ := b j
  refine ⟨k,?_,by rw [actMul,ej,ek]⟩
  simpa only [mul_assoc,inv_mul_cancel_left] using (J b25A b25B).mul_mem hj hk

private theorem transportD {g : Burnside25} (hd : g ∈ D b25A b25B) :
    transport g := by
  unfold D at hd
  induction hd using Subgroup.closure_induction with
  | one =>
    intro i
    exact ⟨i,by rw [mul_one,mul_inv_cancel]; exact (J _ _).one_mem,actOne _ _⟩
  | mul _ _ _ _ a b => exact transportMul a b
  | inv x _ a =>
    rw [← four x]
    exact transportMul a (transportMul a (transportMul a a))
  | mem x hx =>
    obtain ⟨k,rfl⟩ := hx
    change transport (eval b25A b25B (mark k))
    intro i
    by_cases h : k = 0
    · rw [show mark k = u by simp [mark,h]]
      refine ⟨i+1,?_,?_⟩
      · rw [nextU,mul_inv_cancel]
        exact (J _ _).one_mem
      have e : ∀ j : Fin 5, (j.val : K) * 3 + 3 = (((j+1).val : ℕ) : K) * 3 := by
        decide +kernel
      unfold qU
      rw [uAct,e]
    have ht : mark k = v ∨ mark k = w := by
      simp only [mark,h,ite_false]
      split <;> simp
    exact ⟨i,Subgroup.subset_closure ⟨i,mark k,ht,rfl⟩,vwAct _ ht _⟩

theorem inJ {g : Burnside25} (hd : g ∈ D b25A b25B)
    (ht : act lam g (base 0) = base 0) : g ∈ J b25A b25B := by
  obtain ⟨j,hj,ej⟩ := transportD hd 0
  have e : ∀ i : Fin 5, base 0 = qU i → i = 0 := by decide +kernel
  rw [show qU 0 = base 0 by decide +kernel,ht] at ej
  rw [e j ej] at hj
  simpa only [repU,Fin.val_zero,pow_zero,one_mul,inv_one,mul_one] using hj


private theorem uOrbit (n : ℕ) :
    act lam (eval b25A b25B u ^ n) (base 0) = base ((n : K) * 3) := by
  induction n with
  | zero => simp [actOne]
  | succ n ih =>
    rw [pow_succ,actMul,ih,uAct]
    simp [add_mul]

/-- The lifted action on the triple detects precisely membership in J. -/
theorem memJ_iff {g : Burnside25} : g ∈ J b25A b25B ↔
    g ∈ D b25A b25B ∧ act lam g (base 0) = base 0 := by
  refine ⟨?_,fun h => inJ h.1 h.2⟩
  intro h
  unfold J at h
  induction h using Subgroup.closure_induction with
  | one => exact ⟨(D _ _).one_mem,actOne _ _⟩
  | mul _ _ _ _ a b =>
    exact ⟨(D _ _).mul_mem a.1 b.1,by rw [actMul,a.2,b.2]⟩
  | inv x _ a =>
    refine ⟨(D _ _).inv_mem a.1,?_⟩
    exact (congrArg (act lam x⁻¹) a.2.symm).trans
      (by rw [← actMul,mul_inv_cancel,actOne])
  | mem x hx =>
    obtain ⟨i,t,ht,rfl⟩ := hx
    have hu : eval b25A b25B u ∈ D b25A b25B := Subgroup.subset_closure ⟨0,rfl⟩
    have hv : eval b25A b25B t ∈ D b25A b25B := by
      rcases ht with rfl|rfl
      · exact Subgroup.subset_closure ⟨1,rfl⟩
      exact Subgroup.subset_closure ⟨2,rfl⟩
    have hp := (D _ _).pow_mem hu i.val
    refine ⟨(D _ _).mul_mem ((D _ _).mul_mem hp hv) ((D _ _).inv_mem hp),?_⟩
    rw [actMul,actMul,uOrbit,vwAct t ht,← uOrbit,← actMul,mul_inv_cancel,actOne]

#print axioms memJ_iff

end Wheel125.Cubic
