-- codex-2f29. A shift action on functions with values in ZMod 5.
import Burnside5.Core.FortyTwo
import Mathlib.Data.ZMod.Basic

namespace Fifth.Lamp
open Burnside5.Burnside

@[ext] structure Ext (G : Type) [Group G] where
  g : G
  f : G → ZMod 5

variable {G : Type} [Group G]

instance : Group (Ext G) where
  one := ⟨1, fun _ ↦ 0⟩
  mul u v := ⟨u.g*v.g, fun p ↦ u.f p + v.f (p*u.g)⟩
  inv u := ⟨u.g⁻¹, fun p ↦ -u.f (p*u.g⁻¹)⟩
  one_mul u := by
    apply Ext.ext
    · exact one_mul u.g
    · funext p
      change 0 + u.f (p*1) = _
      rw [mul_one,zero_add]
  mul_one u := by
    apply Ext.ext
    · exact mul_one u.g
    · funext p
      exact add_zero _
  mul_assoc u v w := by
    apply Ext.ext
    · exact mul_assoc u.g v.g w.g
    · funext p
      change u.f p + v.f (p*u.g) + w.f (p*(u.g*v.g)) =
        u.f p + (v.f (p*u.g) + w.f (p*u.g*v.g))
      rw [mul_assoc,add_assoc]
  inv_mul_cancel u := by
    apply Ext.ext
    · exact inv_mul_cancel u.g
    · funext p
      exact neg_add_cancel _

def π (G : Type) [Group G] : Ext G →* G where
  toFun := Ext.g
  map_mul' _ _ := rfl
  map_one' := rfl

@[simp] theorem one_g : (1 : Ext G).g = 1 := rfl
@[simp] theorem one_f (p : G) : (1 : Ext G).f p = 0 := rfl
@[simp] theorem mul_g (u v : Ext G) : (u*v).g = u.g*v.g := rfl
@[simp] theorem mul_f (u v : Ext G) (p : G) :
    (u*v).f p = u.f p + v.f (p*u.g) := rfl

@[simp] theorem pow_g (v : Ext G) (n : ℕ) : (v^n).g = v.g^n :=
  map_pow (π G) v n

def k [DecidableEq G] (p : G) : ZMod 5 := if p=1 then 1 else 0
def X [DecidableEq G] (x : G) : Ext G := ⟨x, fun p ↦ k (p*x) - k p⟩
def Y (y : G) : Ext G := ⟨y,fun _ ↦ 0⟩

theorem five_f (v : Ext G) (p : G) :
    (v^5).f p = v.f p + v.f (p*v.g) + v.f (p*v.g^2) + v.f (p*v.g^3) +
      v.f (p*v.g^4) := by
  rw [pow_succ v 4,mul_f,pow_g,pow_succ v 3,mul_f,pow_g,
    pow_succ v 2,mul_f,pow_g,pow_succ v 1,mul_f,pow_g,pow_one,pow_one]

theorem X_five [DecidableEq G] (law : Five G) (x : G) : (X x)^5 = 1 := by
  apply Ext.ext
  · rw [pow_g,law,one_g]
  · funext p
    rw [five_f,one_f]
    change k (p*x) - k p + (k (p*x*x) - k (p*x)) + (k (p*x^2*x) - k (p*x^2)) +
      (k (p*x^3*x) - k (p*x^3)) + (k (p*x^4*x) - k (p*x^4)) = 0
    rw [mul_assoc p x x,← sq x,mul_assoc p (x^2),← pow_succ,
      mul_assoc p (x^3),← pow_succ,mul_assoc p (x^4),← pow_succ,law,mul_one]
    abel

theorem Y_five (law : Five G) (y : G) : (Y y)^5 = 1 := by
  apply Ext.ext
  · rw [pow_g,law,one_g]
  · funext p
    rw [five_f,one_f]
    change (0 : ZMod 5) + 0 + 0 + 0 + 0 = 0
    decide

theorem twentyFive (law : Five G) (v : Ext G) : v^25 = 1 := by
  rw [show (25 : ℕ) = 5*5 by decide, pow_mul]
  apply Ext.ext
  · rw [pow_g,law,one_g]
  · funext p
    rw [five_f,one_f,pow_g,law]
    simp only [one_pow,mul_one]
    exact (by decide : ∀ a : ZMod 5, a+a+a+a+a = 0) _

theorem commute_five (law : Five G) (u v : Ext G) : Commute (u^5) (v^5) := by
  apply Ext.ext
  · rw [mul_g,mul_g,pow_g,pow_g,law,law]
  · funext p
    rw [mul_f,mul_f,pow_g,pow_g,law,law,mul_one,add_comm]

#print axioms one_g
#print axioms one_f
#print axioms mul_g
#print axioms mul_f
#print axioms pow_g
#print axioms five_f
#print axioms X_five
#print axioms Y_five
#print axioms twentyFive
#print axioms commute_five
end Fifth.Lamp
