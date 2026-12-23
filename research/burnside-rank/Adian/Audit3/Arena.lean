import Audit2.Limit

namespace Wheel125.Polynomial.Area
open BurnsideFrontier

abbrev X := Fin 4 → K
abbrev Z := Fin 7 → K

def sourceIndex (i : Fin 4) : Fin 5 := if i=0 then 0 else ⟨i.val+1, by omega⟩
def left (i : Fin 7) : Fin 4 := if i.val ≤ 3 then 0 else if i.val ≤ 5 then 1 else 2
def right (i : Fin 7) : Fin 4 := if i=0 then 0 else if i=1 then 1
  else if i=2 ∨ i=4 then 2 else 3

def cross (x y : X) : Z := fun i =>
  3 * (x (left i)*y (right i) - x (right i)*y (left i))

@[ext] structure N where
  x : X
  z : Z

instance : Group N where
  one := ⟨0,0⟩
  mul p q := ⟨p.x + q.x, p.z + q.z + cross p.x q.x⟩
  inv p := ⟨-p.x,-p.z⟩
  mul_assoc p q r := by
    apply N.ext
    · exact add_assoc _ _ _
    funext i
    change (p.z + q.z + cross p.x q.x + r.z + cross (p.x+q.x) r.x) i =
        (p.z + (q.z + r.z + cross q.x r.x) + cross p.x (q.x+r.x)) i
    simp only [cross,Pi.add_apply]
    ring
  one_mul p := by
    apply N.ext
    · exact zero_add _
    funext i
    change ((0 : Z) + p.z + cross 0 p.x) i = p.z i
    simp [cross]
  mul_one p := by
    apply N.ext
    · exact add_zero _
    funext i
    change (p.z + 0 + cross p.x 0) i = p.z i
    simp [cross]
  inv_mul_cancel p := by
    apply N.ext
    · exact neg_add_cancel _
    funext i
    change (-p.z + p.z + cross (-p.x) p.x) i = 0
    simp [cross]
    ring

def letter (j : Fin 5) : N :=
  ⟨fun i => (if j = sourceIndex i then 1 else 0) - weight (sourceIndex i) *
      (if j = 1 then 1 else 0),
    fun k => if k = 0 ∧ j = 1 then 1 else 0⟩

def tag : F →* N := FreeGroup.lift letter
theorem letterTag (j : Fin 5) : tag (FreeGroup.of j) = letter j :=
  FreeGroup.lift_apply_of

@[simp] theorem mulX (p q : N) : (p*q).x = p.x + q.x := rfl
@[simp] theorem mulZ (p q : N) : (p*q).z = p.z + q.z + cross p.x q.x := rfl
@[simp] theorem invX (p : N) : p⁻¹.x = -p.x := rfl
@[simp] theorem invZ (p : N) : p⁻¹.z = -p.z := rfl
@[simp] theorem oneX : (1 : N).x = 0 := rfl
@[simp] theorem oneZ : (1 : N).z = 0 := rfl
@[simp] theorem crossZero (x : X) : cross x 0 = 0 := by funext i; simp [cross]
@[simp] theorem zeroCross (x : X) : cross 0 x = 0 := by funext i; simp [cross]
@[simp] theorem crossNeg (x : X) : cross x (-x) = 0 := by
  funext i
  simp [cross]
  ring

theorem tagX (w : F) (i : Fin 4) : (tag w).x i = diff (sourceIndex i) w := by
  induction w using FreeGroup.induction_on with
  | one => simp [diff]
  | of j => simp [letterTag,letter,diff,digit,s123Chi]
  | inv_of j ih => rw [map_inv,invX,Pi.neg_apply,ih]; simp [diff,sub_eq_add_neg,add_comm]
  | mul v w hv hw =>
    rw [map_mul,mulX,Pi.add_apply,hv,hw]
    simp only [diff,map_mul,toAdd_mul]
    ring

theorem tagChi (w : F) : (tag w).z 0 = (s123Chi w).toAdd := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of j => simp [letterTag,letter,s123Chi]
  | inv_of j ih => simp [ih]
  | mul v w hv hw => simp [cross,hv,hw,show left 0 = right 0 by rfl]

theorem central {w : F} (h : embLevel2B25 w = 1) : (tag w).x = 0 := by
  funext i
  rw [tagX,diff,line h,sub_self]
  rfl

def defects : AddSubgroup Z where
  carrier := {t | ∃ w, embLevel2B25 w = 1 ∧ (tag w).z = t}
  zero_mem' := ⟨1,by simp⟩
  add_mem' := by
    rintro _ _ ⟨v,hv,rfl⟩ ⟨w,hw,rfl⟩
    exact ⟨v*w,by simp [hv,hw,central hv]⟩
  neg_mem' := by
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨w⁻¹,by simp [hw]⟩

theorem compare {v w : F} (h : embLevel2B25 v = embLevel2B25 w) :
    (tag v).z - (tag w).z ∈ defects := by
  have hw : embLevel2B25 (v*w⁻¹) = 1 := by simp [h]
  have e := central hw
  simp only [map_mul,map_inv,mulX,invX,← sub_eq_add_neg,sub_eq_zero] at e
  exact ⟨v*w⁻¹,hw,by simp [e,sub_eq_add_neg]⟩

#print axioms central
#print axioms compare
end Wheel125.Polynomial.Area
