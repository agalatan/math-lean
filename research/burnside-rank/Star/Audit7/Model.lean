-- codex-2f29
import Audit7.Index
import Mathlib.Tactic.Ring

namespace Wheel125.Slots
open BurnsideFrontier Subgroup Wheel125.DirectStar Wheel125.Polygon Wheel125.Row
abbrev F := ZMod 5
@[ext] structure P where
  r : F
  s : F
  z : F

def o : P := ⟨0,0,0⟩
def pm (a b : P) : P := ⟨a.r+b.r, a.s+b.s, a.z+b.z+a.r*b.s⟩
def pi' (a : P) : P := ⟨-a.r,-a.s,a.r*a.s-a.z⟩
instance : Group P where
  one := o
  mul := pm
  inv := pi'
  one_mul := by intro a;change pm o a = a;ext <;> simp [pm,o]
  mul_one := by intro a;change pm a o = a;ext <;> simp [pm,o]
  mul_assoc := by intro a b c;change pm (pm a b) c = pm a (pm b c);ext <;> simp only [pm] <;> ring
  inv_mul_cancel := by intro a;change pm (pi' a) a = o;ext <;> simp only [pm,pi',o] <;> ring

def A : P := ⟨1,0,0⟩
def T : P := ⟨0,1,0⟩
def Z : P := ⟨1,0,1⟩
theorem mulP (a b : P) : a*b = ⟨a.r+b.r,a.s+b.s,a.z+b.z+a.r*b.s⟩ := rfl
theorem invP (a : P) : a⁻¹ = ⟨-a.r,-a.s,a.r*a.s-a.z⟩ := rfl
theorem unitP : (1:P) = ⟨0,0,0⟩ := rfl

theorem expP : IsExponentFive P := by
  intro a
  have i : (5:F) = 0 := by decide
  have j : (10:F) = 0 := by decide
  have t : a^5 = ⟨5*a.r,5*a.s,5*a.z+10*(a.r*a.s)⟩ := by
    ext <;> simp only [pow_succ,pow_zero,unitP,mulP] <;> ring
  rw [t,i,j,zero_mul,zero_mul,zero_mul,zero_mul,zero_add];rfl

theorem lawP (a b : P) : x5 a b = 1 := by
  have e : x3 a b = ⟨0,0,b.r*a.s-a.r*b.s⟩ := by
    ext <;> simp only [x3,One.comm,mulP,invP] <;> ring
  rw [x5,e]
  ext <;> simp only [One.comm,mulP,invP,unitP] <;> ring

def π : B →* P := burnside25Lift expP A T
theorem πx : π x = A := burnside25Lift_a _ _ _
theorem πy : π y = T := burnside25Lift_b _ _ _
theorem πb : π b = Z := by
  rw [b,turn,map_mul,map_mul,map_inv,πy,πx]
  rfl

def axis : Subgroup P where
  carrier := {u | u.s = 0 ∧ u.z = 0}
  one_mem' := ⟨rfl,rfl⟩
  mul_mem' := by
    rintro a b ⟨i,j⟩ ⟨k,l⟩
    change (a*b).s = 0 ∧ (a*b).z = 0
    simp [mulP,i,j,k,l]
  inv_mem' := by
    rintro a ⟨i,j⟩
    change (a⁻¹).s = 0 ∧ (a⁻¹).z = 0
    simp [invP,i,j]

theorem sub_axis : H ≤ axis.comap π := by
  apply (closure_le _).mpr
  intro w h
  change π w ∈ axis
  rcases h with rfl|⟨t,_,i,rfl⟩
  · rw [πx];exact ⟨rfl,rfl⟩
  · have m : ∀ a g, π (x5 a g) = 1 := by
      intro a g
      simpa only [x5,x3,One.comm,map_mul,map_inv] using lawP (π a) (π g)
    rw [m];exact axis.one_mem

theorem coords (ij : Fin 5 × Fin 5) :
    π (baseWord ij) = ⟨ij.2.val,ij.1.val,ij.2.val⟩ := by
  have i (n : ℕ) : T ^ n = ⟨0,n,0⟩ := by
    induction n with
    | zero => rw [pow_zero,Nat.cast_zero];rfl
    | succ n ih => rw [pow_succ,ih,mulP];simp [T]
  have j (n : ℕ) : Z ^ n = ⟨n,0,n⟩ := by
    induction n with
    | zero => rw [pow_zero,Nat.cast_zero];rfl
    | succ n ih => rw [pow_succ,ih,mulP];simp [Z]
  rw [baseWord,map_mul,map_pow,map_pow,πy,πb,i,j,mulP]
  simp

theorem distinct : Function.Injective point := by
  rintro ⟨i,j⟩ ⟨k,l⟩ e
  have r : π ((baseWord (i,j))⁻¹ * baseWord (k,l)) ∈ axis :=
    sub_axis (QuotientGroup.eq.mp e)
  rw [map_mul,map_inv,coords,coords] at r
  have same (a b : Fin 5) (m : -(a.val:F) + b.val = 0) : a=b := by
    have d := congrArg ZMod.val (neg_add_eq_zero.mp m)
    apply Fin.ext
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt] using d
  change _ ∧ _ at r
  obtain ⟨p,q⟩ := r
  simp only [mulP,invP] at p q
  obtain rfl := same i k p
  have m : -(j.val:F) + l.val = 0 := by
    calc
      _ = (j.val:F)*i.val-j.val+l.val + -(j.val:F)*i.val := by ring
      _ = 0 := q
  rw [same j l m]

theorem exact_index : H.index = 25 := by
  rw [index_eq_card, ← Nat.card_congr (Equiv.ofBijective point ⟨distinct,onto⟩)]
  simp

#print axioms distinct
#print axioms exact_index
end Wheel125.Slots
