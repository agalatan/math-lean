-- codex-2f29. A small characteristic-five wreath product.
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Group

namespace Burnside5.Burnside.Cover
abbrev K := ZMod 5
instance : Fact (Nat.Prime 5) := ⟨by decide⟩
@[ext] structure P where
  a : K
  b : K
  c : K
  d : K

def e : P := ⟨0,0,0,0⟩
def pm (p q : P) : P := ⟨p.a+q.a,p.b+q.b,p.c+q.c+p.a*q.b,p.d+q.d+2*p.a*q.c+p.a^2*q.b⟩
def pi' (p : P) : P := ⟨-p.a,-p.b,-p.c+p.a*p.b,-p.d+2*p.a*p.c-p.a^2*p.b⟩
instance : Group P where
  one := e
  mul := pm
  inv := pi'
  mul_assoc p q r := by
    change pm (pm p q) r = pm p (pm q r)
    ext <;> simp only [pm] <;> ring
  one_mul p := by
    change pm e p = p
    ext <;> simp [pm,e]
  mul_one p := by
    change pm p e = p
    ext <;> simp [pm,e]
  inv_mul_cancel p := by
    change pm (pi' p) p = e
    ext <;> simp only [pm,pi',e] <;> ring

@[ext] structure W where
  s : K
  r : K → P

instance : Group W where
  one := ⟨0,fun _ => 1⟩
  mul u v := ⟨u.s+v.s,fun i => u.r (i+v.s) * v.r i⟩
  inv u := ⟨-u.s,fun i => (u.r (i-u.s))⁻¹⟩
  mul_assoc u v w := by
    apply W.ext
    · exact add_assoc _ _ _
    · funext i
      change (u.r (i+w.s+v.s) * v.r (i+w.s))*w.r i =
        u.r (i+(v.s+w.s))*(v.r (i+w.s)*w.r i)
      rw [mul_assoc,add_assoc,add_comm w.s]
  one_mul u := by
    apply W.ext (zero_add _)
    funext i
    exact one_mul _
  mul_one u := by
    apply W.ext (add_zero _)
    funext i
    change u.r (i+0) * 1 = u.r i
    rw [add_zero,mul_one]
  inv_mul_cancel u := by
    apply W.ext (neg_add_cancel _)
    funext i
    change (u.r (i+u.s-u.s))⁻¹ * u.r i = 1
    rw [add_sub_cancel_right,inv_mul_cancel]

theorem pmul (p q : P) :
    p*q = ⟨p.a+q.a,p.b+q.b,p.c+q.c+p.a*q.b,p.d+q.d+2*p.a*q.c+p.a^2*q.b⟩ := rfl
theorem wmul (u v : W) : u*v = ⟨u.s+v.s,fun i => u.r (i+v.s)*v.r i⟩ := rfl

theorem k_cases : ∀ i : K, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
theorem fiveK : (5 : K) = 0 := by decide

theorem pfive (p : P) : p ^ 5 = 1 := by
  have t : ∀ a b c d : K, (P.mk a b c d ^ 5).a = 0 ∧ (P.mk a b c d ^ 5).b = 0 ∧
      (P.mk a b c d ^ 5).c = 0 ∧ (P.mk a b c d ^ 5).d = 0 := by decide +kernel
  obtain ⟨a,b,c,d⟩ := p
  obtain ⟨h,i,j,k⟩ := t a b c d
  exact P.ext h i j k

def S (f : K → K) := f 0 + f 1 + f 2 + f 3 + f 4

theorem perm (f : K → K) (i s : K) (hs : s ≠ 0) :
    f (i+4*s) + f (i+3*s) + f (i+2*s) + f (i+s) + f i = S f := by
  have e : ∀ g : K → K, S g = ∑ z : K, g z := by
    intro g
    change S g = ∑ z : Fin 5, g z.val
    simp [Fin.sum_univ_succ,S,add_assoc]
    rfl
  let a := (Equiv.mulRight₀ s hs).trans (Equiv.addLeft i)
  have he := Equiv.sum_comp a f
  rw [← e,← e] at he
  change S (fun z => f (i+z*s)) = S f at he
  simp only [S,zero_mul,add_zero,one_mul] at he
  rw [S,← he]
  ac_rfl

#print axioms pmul
#print axioms wmul
#print axioms k_cases
#print axioms fiveK
#print axioms pfive
#print axioms perm
end Burnside5.Burnside.Cover
