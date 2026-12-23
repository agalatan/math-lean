import Audit4.Geometry

/-! Quadratic charges on the actual third-level marks. -/
namespace Wheel125.Cubic.Scan
open BurnsideFrontier Wheel125.Polynomial

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
abbrev Word := List (Fin 3)
abbrev I := Fin 5
def run : Word → Burnside25
  | [] => 1
  | a::s => eval b25A b25B (mark a.val) * run s

def bump (a : Fin 3) : I := if a = 0 then 1 else 0
def weight (i : I) (a : Fin 3) : ZMod 5 :=
  if a = 1 then ((-i).val.choose 2 : ZMod 5) else 0

def offset : Word → I
  | [] => 0
  | a::s => bump a + offset s

def fee (i : I) : Word → ZMod 5
  | [] => 0
  | a::s => weight i a + fee (i + bump a) s

theorem joinRun (s t : Word) : run (s++t) = run s * run t := by
  induction s with
  | nil => simp [run]
  | cons a s ih => simp only [List.cons_append,run,ih,mul_assoc]

theorem joinOffset (s t : Word) : offset (s++t) = offset s + offset t := by
  induction s with
  | nil => simp [offset]
  | cons a s ih => simp only [List.cons_append,offset,ih,add_assoc]

theorem joinFee (i : I) (s t : Word) :
    fee i (s++t) = fee i s + fee (i+offset s) t := by
  induction s generalizing i with
  | nil => simp [fee,offset]
  | cons a s ih => simp only [List.cons_append,fee,offset,ih,add_assoc]

def atBase (i : I) : Point := base ((i.val : K) * 3)
theorem runAction (i : I) (s : Word) :
    act lam (run s) (atBase i) = atBase (i+offset s) := by
  induction s generalizing i with
  | nil => rw [run,actOne,offset,add_zero]
  | cons a s ih =>
    rw [run,actMul,offset,← add_assoc,← ih]
    suffices h : act lam (eval b25A b25B (mark a.val)) (atBase i) =
        atBase (i+bump a) by rw [h]
    by_cases ha : a = 0
    · subst a
      change act lam (eval b25A b25B u) (base _) = base _
      rw [uAct]
      exact (by decide +kernel : ∀ j : I,
        base ((j.val : K) * 3 + 3) = atBase (j+bump 0)) i
    have hm : mark a.val = v ∨ mark a.val = w := by
      have h : a.val ≠ 0 := by omega
      simp only [mark,h,ite_false]
      split <;> simp
    rw [bump,ite_eq_right ha,add_zero]
    exact vwAct _ hm _

theorem closed (s : Word) (h : run s ∈ J b25A b25B) : offset s = 0 := by
  have t := (memJ_iff.mp h).2
  have e := runAction 0 s
  rw [zero_add,show atBase 0 = base 0 by decide +kernel,t] at e
  exact (by decide +kernel : ∀ i : I, base 0 = atBase i → i = 0) _ e

theorem spell {g : Burnside25} (h : g ∈ D b25A b25B) : ∃ s, run s = g := by
  unfold D at h
  induction h using Subgroup.closure_induction with
  | one => exact ⟨[],rfl⟩
  | mul _ _ _ _ a b =>
    obtain ⟨s,rfl⟩ := a
    obtain ⟨t,rfl⟩ := b
    exact ⟨s++t,joinRun ..⟩
  | inv _ _ a =>
    obtain ⟨s,rfl⟩ := a
    exact ⟨s++(s++(s++s)),by simp only [joinRun,four]⟩
  | mem x hx =>
    obtain ⟨k,rfl⟩ := hx
    by_cases h : k = 0
    · exact ⟨[0],by simp [run,h]⟩
    by_cases hh : k = 1
    · exact ⟨[1],by simp [run,hh]⟩
    exact ⟨[2],by simp [run,mark,h,hh]⟩

/-- An internal fifth power has zero charge in every starting state. -/
theorem normFee (i : I) (s : Word) :
    fee i (s++s++s++s++s) = 0 := by
  have e (j d : I) :
      fee j s + fee (j+d) s + fee (j+(d+d)) s + fee (j+(d+d+d)) s +
      fee (j+(d+d+d+d)) s = 0 := by
    clear i
    induction s generalizing j with
    | nil => simp [fee]
    | cons a s ih =>
      have q : ∀ (k b : I) (l : Fin 3),
          weight k l + weight (k+b) l + weight (k+(b+b)) l +
          weight (k+(b+b+b)) l + weight (k+(b+b+b+b)) l = 0 := by decide +kernel
      simp only [fee]
      have h (t : I) : j + t + bump a = j + bump a + t := add_right_comm _ _ _
      rw [h d,h (d+d),h (d+d+d),h (d+d+d+d)]
      calc
        _ = (weight j a + weight (j+d) a + weight (j+(d+d)) a +
              weight (j+(d+d+d)) a + weight (j+(d+d+d+d)) a) +
            (fee (j+bump a) s + fee (j+bump a+d) s + fee (j+bump a+(d+d)) s +
              fee (j+bump a+(d+d+d)) s + fee (j+bump a+(d+d+d+d)) s) := by ac_rfl
        _ = 0 := by rw [q,ih,zero_add]
  simp only [joinFee,joinOffset]
  exact e i (offset s)

#print axioms closed
#print axioms spell
#print axioms normFee
end Wheel125.Cubic.Scan
