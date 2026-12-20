import Burnside5.Core.Base

/-! A checker for products of fifth powers and invertible substitutions. -/
namespace Burnside5.Burnside.Moves
abbrev W := List (Bool × ℕ)
def digits : List ℕ → Bool → W
  | [], _ => []
  | a::w, b => (b,a)::digits w (!b)

def push (i : Bool) (a : ℕ) : W → W
  | [] => if a%5 = 0 then [] else [(i,a%5)]
  | (j,b)::w =>
    if i = j then
      if (a+b)%5 = 0 then w else (i,(a+b)%5)::w
    else if a%5 = 0 then (j,b)::w else (i,a%5)::(j,b)::w

def red : W → W
  | [] => []
  | (i,a)::w => push i a (red w)

def rot (s : W) (n : ℕ) := s.drop n ++ s.take n
def inv : W → W
  | [] => []
  | (i,a)::s => inv s ++ [(i,4*a)]
def five (s : W) := s ++ s ++ s ++ s ++ s
def power (w : W) (k : ℕ) : W :=
  match k%5 with
  | 0 => []
  | 1 => w
  | 2 => w ++ w
  | 3 => inv w ++ inv w
  | _ => inv w

def subst (u v : W) : W → W
  | [] => []
  | (i,k)::s => power (if i then v else u) k ++ subst u v s

def flip (b : Bool) (w : W) := if b then inv w else w
def shear (a : Bool) (b c : ℕ) : W × W :=
  let w := power [(a,1),(!a,b)] c
  if a then ([(false,1)],w) else (w,[(true,1)])

variable {G : Type*} [Group G]
def val (x y : G) : W → G
  | [] => 1
  | (i,a)::s => (if i then y else x)^a * val x y s
def law (G : Type*) [Group G] (s : W) := ∀ x y : G, val x y s = 1

theorem app (x y : G) (s t : W) : val x y (s++t) = val x y s * val x y t := by
  induction s with
  | nil => simp [val]
  | cons a s ih => rcases a with ⟨i,n⟩; simp [val,ih,mul_assoc]

theorem mod5 (h : Five G) (a : G) (k : ℕ) : a^(k%5) = a^k := by
  conv => rhs; rw [← Nat.mod_add_div k 5,pow_add,pow_mul,h,one_pow,mul_one]

theorem push_ok (h : Five G) (x y : G) (i : Bool) (a : ℕ) (t : W) :
    val x y (push i a t) = (if i then y else x)^a * val x y t := by
  have aux (n : ℕ) (g : G) (e : n%5 = 0) : g^n = 1 := by rw [← mod5 h g n,e,pow_zero]
  cases t with
  | nil =>
    simp only [push]
    split
    next e => rw [aux _ _ e,one_mul]
    next => simp only [val,mod5 h]
  | cons u w =>
    rcases u with ⟨j,b⟩
    simp only [push,val]
    split
    next eq =>
      subst j
      rw [← mul_assoc,← pow_add]
      split
      next e => rw [aux _ _ e,one_mul]
      next => rw [val,mod5 h]
    next =>
      split
      next e => rw [aux _ _ e,one_mul,val]
      next => rw [val,mod5 h,val]

theorem red_ok (h : Five G) (x y : G) (w : W) : val x y (red w) = val x y w := by
  induction w with
  | nil => rfl
  | cons u w ih =>
    rcases u with ⟨i,n⟩
    rw [red,push_ok h,ih,val]

theorem inv_ok (h : Five G) (x y : G) (w : W) : val x y (inv w) = (val x y w)⁻¹ := by
  have p (a : G) (k : ℕ) : a^(4*k) = (a^k)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add,show 4*k+k=5*k by omega,pow_mul,h,one_pow]
  induction w with
  | nil => simp [inv,val]
  | cons u w ih =>
    rcases u with ⟨i,k⟩
    rw [inv,app,ih,val,val,mul_one,p,val,mul_inv_rev]

theorem power_ok (h : Five G) (x y : G) (w : W) (n : ℕ) :
    val x y (power w n) = (val x y w)^n := by
  rw [← mod5 h _ n]
  unfold power
  have t := Nat.mod_lt n (by decide : 0 < 5)
  generalize n%5=k at *
  have e3 (g : G) : g⁻¹ * g⁻¹ = g^3 := by
    rw [← mul_inv_rev,inv_eq_iff_mul_eq_one,← pow_two,← pow_add]
    exact h g
  have e4 (g : G) : g⁻¹ = g^4 := by
    rw [inv_eq_iff_mul_eq_one,← pow_succ']
    exact h g
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact (pow_zero _).symm
  · exact (pow_one _).symm
  · exact (app x y w w).trans (pow_two _).symm
  · exact (app x y (inv w) (inv w)).trans (by rw [inv_ok h,e3])
  · exact (inv_ok h x y w).trans (e4 _)

theorem sub_ok (h : Five G) (x y : G) (u v w : W) :
    val x y (subst u v w) = val (val x y u) (val x y v) w := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    rcases z with ⟨i,k⟩
    rw [subst,app,power_ok h,ih,val]
    cases i <;> rfl

theorem rot_ok (x y : G) (s : W) (n : ℕ) :
    val x y (rot s n) = 1 ↔ val x y s = 1 := by
  rw [rot,app,mul_eq_one_comm,← app,List.take_append_drop]

def normalize (u v : W) (rev : Bool) (shift : ℕ) (s : W) :=
  red (rot (flip rev (red (subst u v s))) shift)

theorem normalized (h : Five G) {s : W} (l : law G s)
    (u v : W) (rev : Bool) (shift : ℕ) : law G (normalize u v rev shift s) := by
  intro x y
  rw [normalize,red_ok h,rot_ok]
  cases rev <;> simp [flip,inv_ok h,red_ok h,sub_ok h,show ∀ a b : G, val a b s = 1 from l]

theorem unred (h : Five G) {s : W} (n : ℕ) (l : law G (red (rot (red s) n))) :
    law G s := by
  intro x y
  have t := l x y
  rw [red_ok h,rot_ok,red_ok h] at t
  exact t

def addPower (s : W) (i m : ℕ) := inv (five ((rot s i).take m)) ++ rot s i

theorem undo_power (h : Five G) (s : W) (i m : ℕ) (l : law G (addPower s i m)) :
    law G s := by
  intro x y
  have e (w : W) : val x y (five w) = 1 := by
    simpa only [five,app,pow_succ,pow_zero,one_mul] using h (val x y w)
  have t := l x y
  rw [addPower,app,inv_ok h,e,inv_one,one_mul,rot_ok] at t
  exact t

theorem pull (h : Five G) (s u v a b : W)
    (p : red (subst a b u) = [(false,1)]) (q : red (subst a b v) = [(true,1)])
    (l : law G (subst u v s)) : law G s := by
  intro x y
  have e := l (val x y a) (val x y b)
  rw [sub_ok h,← sub_ok h x y a b u,← sub_ok h x y a b v,← red_ok h x y (subst a b u),
    ← red_ok h x y (subst a b v),p,q] at e
  simpa only [val,pow_one,mul_one,Bool.false_eq_true,↓reduceIte] using e

theorem nil_law (G : Type*) [Group G] : law G [] := fun _ _ => rfl

end Burnside5.Burnside.Moves
