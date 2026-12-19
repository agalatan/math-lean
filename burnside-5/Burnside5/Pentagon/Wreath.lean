-- Burnside5/Pentagon/Wreath.lean
import Burnside5.Pentagon.Index
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.DeriveFintype

namespace Burnside5

/-! A class-two Heisenberg group and a subgroup of its cyclic wreath product
in which the fifth-power law holds. Central coordinates are doubled. -/
namespace Pentagon.Wreath
open Realization
abbrev F := ZMod 5
@[ext] structure H where
  x : F
  y : F
  z : F
  deriving DecidableEq, Fintype

instance : Mul H := ⟨fun a b =>
  ⟨a.x+b.x,a.y+b.y,a.z+b.z+(a.x*b.y-a.y*b.x)⟩⟩
instance : One H := ⟨⟨0,0,0⟩⟩
instance : Inv H := ⟨fun a => ⟨-a.x,-a.y,-a.z⟩⟩
@[simp] theorem mx (a b : H) : (a*b).x = a.x+b.x := rfl
@[simp] theorem my (a b : H) : (a*b).y = a.y+b.y := rfl
@[simp] theorem mz (a b : H) : (a*b).z = a.z+b.z+(a.x*b.y-a.y*b.x) := rfl
@[simp] theorem ox : (1:H).x = 0 := rfl
@[simp] theorem oy : (1:H).y = 0 := rfl
@[simp] theorem oz : (1:H).z = 0 := rfl
@[simp] theorem ix (a : H) : (a⁻¹).x = -a.x := rfl
@[simp] theorem iy (a : H) : (a⁻¹).y = -a.y := rfl
@[simp] theorem iz (a : H) : (a⁻¹).z = -a.z := rfl
instance : Group H where
  mul_assoc a b c := by ext <;> simp only [mx,my,mz] <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  inv_mul_cancel a := by ext <;> simp; ring

theorem h5 (a : H) : a^5 = 1 := by
  ext <;> simp only [pow_succ,pow_zero,one_mul,mx,my,mz,ox,oy,oz] <;> ring_nf <;>
    rw [show (5:F)=0 by rfl] <;> ring

theorem cardH : Nat.card H = 125 := by
  let e : H ≃ F × F × F := ⟨fun h => (h.x,h.y,h.z),
    fun m => ⟨m.1,m.2.1,m.2.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr e,Nat.card_eq_fintype_card]
  simp [F]

def Bal (a b c d e : H) :=
  e.x = -(a.x+b.x+c.x+d.x) ∧ e.z = -(a.z+b.z+c.z+d.z) ∧
  a.y = -(e.x+b.x) ∧ b.y = -(a.x+c.x) ∧ c.y = -(b.x+d.x) ∧
  d.y = -(c.x+e.x) ∧ e.y = -(d.x+a.x)

set_option maxHeartbeats 6000000 in
theorem bal_mul {a b c d e p q r s t : H} (h : Bal a b c d e) (j : Bal p q r s t) :
    Bal (a*p) (b*q) (c*r) (d*s) (e*t) := by
  obtain ⟨x,z,A,B,C,D,E⟩ := h
  obtain ⟨x',z',P,Q,R,S,T⟩ := j
  unfold Bal
  simp only [mx,my,mz,x,z,A,B,C,D,E,x',z',P,Q,R,S,T]
  exact ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩

set_option maxHeartbeats 8000000 in
theorem orders {a b c d e : H} (h : Bal a b c d e) :
    a*(b*(c*(d*e)))=1 ∧ a*(c*(e*(b*d)))=1 ∧
    a*(d*(b*(e*c)))=1 ∧ a*(e*(d*(c*b)))=1 := by
  obtain ⟨x,z,A,B,C,D,E⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  all_goals ext <;> simp only [mx,my,mz,ox,oy,oz,x,z,A,B,C,D,E] <;> ring

abbrev V := F → H
def shift : C →* MulAut V where
  toFun z :=
    { toFun := fun f i => f (i + -z.toAdd)
      invFun := fun f i => f (i + z.toAdd)
      left_inv := fun f => by funext i; simp
      right_inv := fun f => by funext i; simp
      map_mul' := fun _ _ => rfl }
  map_one' := by
    apply MulEquiv.ext
    intro f
    funext i
    change f (i + -(0:F)) = f i
    simp
  map_mul' z z' := by
    apply MulEquiv.ext
    intro f
    funext i
    change f (i + -(z.toAdd + z'.toAdd)) = f (i + -z.toAdd + -z'.toAdd)
    rw [neg_add,add_assoc]

abbrev W := SemidirectProduct V C shift
theorem shift_apply (z : C) (v : V) (i : F) : shift z v i = v (i + -z.toAdd) := rfl

def OK (g : W) := ∀ i : F, Bal (g.left i) (g.left (i+1)) (g.left (i+2))
  (g.left (i+3)) (g.left (i+4))

theorem ok_one : OK 1 := by intro i; change Bal 1 1 1 1 1; simp [Bal]

theorem ok_mul {g h : W} (e : OK g) (f : OK h) : OK (g*h) := by
  intro i
  simp only [SemidirectProduct.mul_left,Pi.mul_apply,shift_apply]
  have r := bal_mul (e i) (f (i + -g.right.toAdd))
  simpa only [add_right_comm i (-g.right.toAdd)] using r

theorem ok_five {g : W} (e : OK g) : g^5 = 1 := by
  apply SemidirectProduct.ext
  · funext i
    obtain ⟨e1,e2,e3,e4⟩ := orders (e i)
    simp only [pow_succ',pow_zero,mul_one,SemidirectProduct.mul_left,Pi.mul_apply,shift_apply,add_assoc]
    have w : -g.right.toAdd = 0 ∨ -g.right.toAdd = 1 ∨ -g.right.toAdd = 2 ∨
        -g.right.toAdd = 3 ∨ -g.right.toAdd = 4 := by
      generalize -g.right.toAdd = t
      revert t
      decide
    rcases w with r|r|r|r|r
    · simp only [r,add_zero]
      have h := h5 (g.left i)
      simp only [pow_succ',pow_zero,mul_one] at h
      exact h
    · rw [r]; exact e1
    · rw [r]; exact e2
    · rw [r]; exact e3
    · rw [r]; exact e4
  · change SemidirectProduct.rightHom (g^5) = (1:C)
    rw [map_pow]
    obtain ⟨n,hn⟩ := cyclic (SemidirectProduct.rightHom g)
    rw [hn,pow_right_comm,t_five,one_pow]

def Base : Subgroup W where
  carrier := {g | OK g}
  one_mem' := ok_one
  mul_mem' := ok_mul
  inv_mem' := by
    intro g hg
    have r := ok_five hg
    have t : g⁻¹ = g^4 := by
      change g^(4+1:ℕ) = 1 at r
      rw [pow_succ] at r
      exact (eq_inv_of_mul_eq_one_left r).symm
    rw [t]
    change OK (g^4)
    simp only [pow_succ,pow_zero,one_mul]
    exact ok_mul (ok_mul (ok_mul hg hg) hg) hg

theorem base_five : Five Base := fun g => Subtype.ext (ok_five g.property)
end Pentagon.Wreath

end Burnside5
