-- Burnside5/Core/RootTest.lean
import Burnside5.Core.SolvableLift
import Mathlib.GroupTheory.Perm.Basic

namespace Burnside5

namespace Burnside.RootTest
open SolvableLift Subgroup
abbrev F := FreeGroup Bool
def x : F := FreeGroup.of false
def y : F := FreeGroup.of true
variable {U : Type} [Group U]

def step (a : F) (c : F → U) : Equiv.Perm (F × U) where
  toFun p := (a*p.1,c p.1*p.2)
  invFun p := (a⁻¹*p.1,(c (a⁻¹*p.1))⁻¹*p.2)
  left_inv p := by simp
  right_inv p := by simp

def act (c : F → U) (v : U) : F →* Equiv.Perm (F × U) :=
  FreeGroup.lift fun b => if b then step y (fun _ => v) else step x c

def localRule (f : Equiv.Perm (F × U)) (w : F) (h : F) :=
  ∀ g : F, ∀ b : U, f (g*h,b) = (w*g*h,(f (g,1)).2 * b)

lemma activity (c : F → U) (v : U) (h : F)
    (period : ∀ g, c (g*h) = c g) (w : F) :
    localRule (act c v w) w h ∧ localRule (act c v w) w 1 := by
  induction w using FreeGroup.induction_on with
  | one => simp [localRule]
  | of b =>
    cases b <;> simp [localRule,act,FreeGroup.lift_apply_of,step,x,y,period,mul_assoc]
  | inv_of b _ =>
    cases b <;> simp [localRule,act,FreeGroup.lift_apply_of,step,x,y,
      ← mul_assoc,period]
  | mul a b ha hb =>
    rw [map_mul]
    have e (k : F) (fa : localRule (act c v a) a k) (fb : localRule (act c v b) b k) :
        localRule (act c v a * act c v b) (a*b) k := by
      intro g u
      have t := hb.2 g 1
      simp only [mul_one] at t
      rw [Equiv.Perm.mul_apply,fb g u,fa (b*g),Equiv.Perm.mul_apply,t]
      have r := ha.2 (b*g) ((act c v b (g,1)).2)
      simp only [mul_one] at r
      rw [r]
      simp [mul_assoc]
    exact ⟨e h ha.1 hb.1, e 1 ha.2 hb.2⟩

lemma loop (c : F → U) (v : U) (H : Subgroup F)
    (period : ∀ h ∈ H, ∀ g, c (g*h) = c g)
    (a b : F) (hb : b ∈ H) :
    (act c v (a*b) (1,1)).2 = (act c v a (1,1)).2 * (act c v b (1,1)).2 := by
  have t := (activity c v b (period b hb) b).2 1 1
  simp only [mul_one] at t
  have r := (activity c v b (period b hb) a).1 1 ((act c v b (1,1)).2)
  simp only [one_mul,mul_one] at r
  rw [map_mul,Equiv.Perm.mul_apply,t,r]

lemma powers_act (c : F → U) (v : U) (five : ∀ u : U, u^5=1)
    (H : Subgroup F) (period : ∀ h ∈ H, ∀ g, c (g*h) = c g)
    (l : List F) (hl : ∀ u ∈ l, u ∈ H) :
    powers l ∈ H ∧ (act c v (powers l) (1,1)).2 = 1 := by
  induction l with
  | nil => simp [powers]
  | cons a l ih =>
    have ha := hl a (by simp)
    obtain ⟨hb,he⟩ := ih (fun u hu => hl u (by simp [hu]))
    have p (n : ℕ) : (act c v (a^n) (1,1)).2 = (act c v a (1,1)).2^n := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ,loop c v H period _ _ ha,ih,pow_succ]
    rw [powers_cons,loop c v H period _ _ hb,he,p,five,mul_one]
    exact ⟨H.mul_mem (H.pow_mem ha _) hb, rfl⟩

-- formal/Burnside/RootTest.lean, second part

def r : F := x⁻¹ * y⁻¹ * x⁻¹ * y * x
def s : F := x⁻¹ * y⁻¹ * x * y * x⁻¹ * y⁻¹ * x⁻¹ * y * x

/-- External finite check on the 26 positions of the x-edges.
Only the four specified comparisons are needed. -/
def EdgeTest (p q v : U) : Prop :=
  ∀ c : F → U, (∀ g, c g = p ∨ c g = q) →
  (act c v (Short.word x y) (1,1)).2 = 1 →
  c r = c 1 ∧ c (y*r) = c 1 ∧ c s = c 1 ∧ c (x⁻¹*s) = c 1

theorem generate (p q v : U) (hne : p ≠ q) (five : ∀ a : U, a^5=1)
    (test : EdgeTest p q v) (H : Subgroup F) (l : List F)
    (hl : ∀ a ∈ l, a ∈ H) (hw : powers l = Short.word x y) : H = ⊤ := by
  classical
  let c : F → U := fun g => if g ∈ H then p else q
  have hp (h : F) (hh : h ∈ H) (g : F) : c (g*h) = c g := by
    have e : g*h ∈ H ↔ g ∈ H := by
      exact ⟨fun hgh => by simpa using H.mul_mem hgh (H.inv_mem hh),
        fun hg => H.mul_mem hg hh⟩
    simp only [c,e]
  have hits (g : F) (e : c g = c 1) : g ∈ H := by
    by_contra hn
    simp [c,hn,Ne.symm hne] at e
  have fin := (powers_act c v five H hp l hl).2
  rw [hw] at fin
  obtain ⟨e,f,h,i⟩ := test c (fun g => by by_cases h : g ∈ H <;> simp [c,h]) fin
  have hy : y ∈ H := by simpa using H.mul_mem (hits _ f) (H.inv_mem (hits _ e))
  have hx : x ∈ H := by simpa using H.inv_mem (H.mul_mem (hits _ i) (H.inv_mem (hits _ h)))
  apply top_unique
  intro g hg
  clear hg
  induction g using FreeGroup.induction_on with
  | one => exact H.one_mem
  | of b => cases b <;> first | exact hx | exact hy
  | inv_of _ ih => exact H.inv_mem ih
  | mul _ _ ih ih' => exact H.mul_mem ih ih'

theorem root_closure (p q v : U) (hne : p ≠ q) (five : ∀ a : U, a^5=1)
    (test : EdgeTest p q v) (l : List F) (hw : powers l = Short.word x y) :
    closure {g | g ∈ l} = ⊤ :=
  generate p q v hne five test _ l (fun _ ha => subset_closure ha) hw

-- The numerical consequence of the two trace estimates.
theorem length_bound (k m h v : ℕ) (even : m % 2 = 0)
    (hs : 2*k ≤ h) (hv : 4*k ≤ h+2*v+4) (hm : h+v ≤ m) :
    3*k + k%2 ≤ m + 2 := by omega

end Burnside.RootTest

end Burnside5
