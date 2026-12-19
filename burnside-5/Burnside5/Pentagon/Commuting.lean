-- Burnside5/Pentagon/Commuting.lean
import Burnside5.Pentagon.Phi

/-! A direct kernel-checkable fifth-power certificate in the free group.
No presentation of a finite quotient is involved. -/
namespace Pentagon.Commuting.Letters
inductive Letter where | a | b | Aa | B deriving DecidableEq
open Letter
abbrev Word := List Letter
def inverse : Letter → Letter
 | a => Aa | Aa => a | b => B | B => b

def push (l : Letter) : Word → Word
 | [] => [l]
 | t :: s => if l = inverse t then s else l :: t :: s

def run (r s : Word) : Word := r.foldr push s
def five (r s : Word) := run r (run r (run r (run r (run r s))))
def reduce (roots : List Word) (s : Word) : Word := roots.foldr five s

variable {G : Type*} [Group G] (x y : G)

def val : Letter → G
 | a => x | b => y | Aa => x⁻¹ | B => y⁻¹

def eval (w : Word) := (w.map (val x y)).prod
def product (rs : List Word) := (rs.map fun r => eval x y r ^ 5).prod

theorem eval_nil : eval x y [] = 1 := rfl
theorem eval_cons (l : Letter) (w : Word) :
    eval x y (l :: w) = val x y l * eval x y w := by simp [eval]

theorem eval_push (l : Letter) (w : Word) :
    eval x y (push l w) = val x y l * eval x y w := by
  cases w with
  | nil => exact eval_cons _ _ _ _
  | cons t w =>
    rw [push]
    split
    · rename_i h
      rw [h,eval_cons,show val x y (inverse t) = (val x y t)⁻¹ by cases t <;> simp [val,inverse],
          inv_mul_cancel_left]
    · exact eval_cons _ _ _ _

theorem eval_run (r s : Word) : eval x y (run r s) = eval x y r * eval x y s := by
  induction r with
  | nil => simp [run,eval_nil]
  | cons l r ih =>
    change eval x y (push l (run r s)) = _
    rw [eval_push,ih,eval_cons,mul_assoc]

theorem eval_five (r s : Word) : eval x y (five r s) = eval x y r ^ 5 * eval x y s := by
  simp only [five,eval_run,pow_succ,pow_zero,one_mul,mul_assoc]

theorem eval_reduce (rs : List Word) (s : Word) :
    eval x y (reduce rs s) = product x y rs * eval x y s := by
  induction rs with
  | nil => simp [reduce,product]
  | cons r rs ih =>
    change eval x y (five r (reduce rs s)) = _
    rw [eval_five,ih]
    simp only [product,List.map_cons,List.prod_cons,mul_assoc]
def raw : Word := [a,b,B,b,b,B,Aa,b,b,B,Aa,b,a,b,B,b,b,B,Aa,b,a,b,B,a,b,B,a,b,B,B,Aa,B,Aa,a,b,b,B,Aa,a,b,B,a,b,B,b,b,B,Aa,b,b,B,Aa,b,b,B,Aa,b,a,b,B,b,a,b,a,b,b,B,Aa,b,B,Aa,b,B,Aa,B,a,b,B,B,b,B,Aa,B,a,b,B,B,a,b,B,B,b,B,Aa,B,b,Aa,B,a,B,B,a,B,B,a,B,B,b,Aa,b,Aa,a,B,Aa]
def roots : List Word := [
  [a,b,Aa,b,Aa,b,a,b,Aa,b,a,a,b,Aa,b,Aa,b,a,b,a,b,a,b,Aa,B,Aa,B,Aa,B,Aa,B,a,B,a,B,Aa,Aa,B,a,B,Aa,B,a,B,a,B,Aa],
  [a,b,Aa,b,Aa,b,a,b,Aa,b,a,a,b,Aa,b,Aa,b,a,a,B,a,B,Aa,Aa,B,a,B,Aa,B,a,B,a,B,Aa],
  [a,b,Aa,Aa],
  [a,a,B,a,B,Aa,Aa],
  [a,a,b,Aa,b,b,Aa,b,b,Aa,b,b,Aa,b,a,a,B,a,B,B,a,B,B,a,B,Aa,Aa],
  [a,a,b,Aa,b,b,Aa,b,b,Aa,b,Aa,B,a,B,B,a,B,B,a,B,Aa,Aa],
  [a,a,b,Aa,b,b,Aa,b,b,Aa,b,a,a,a,B,a,B,Aa,Aa,B,a,B,Aa,b,Aa,b,a,a,b,Aa,b,Aa,Aa,Aa,B,a,B,B,a,B,B,a,B,Aa,Aa],
  [a,a,b,Aa,b,b,Aa,b,b,Aa,b,a,a,a,B,Aa,Aa,B,a,B,B,a,B,B,a,B,Aa,Aa],
  [a,a,b,Aa,b,b,Aa,b,b,Aa,b,a,a,b,Aa,b,Aa,b,Aa,B,a,B,a,B,Aa,Aa,B,a,B,B,a,B,B,a,B,Aa,Aa],
  [a,a,b,Aa,b,b,Aa,b,b,Aa,b,a,a,b,Aa,b,Aa,b,a,a,B,Aa,B,a,B,a,B,Aa,Aa,B,a,B,B,a,B,B,a,B,Aa,Aa]]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 65536 in
theorem check : run raw [] = reduce roots [] := by decide +kernel

variable {K : Type*} [Group K] {π : G →* K} {s : G}

theorem raw_one (h : Cover π x y s) : eval x y raw = 1 := by
  have ew : ∀ w : Word, π (eval x y w) = 1 := by
    intro w
    induction w with
    | nil => simp [eval_nil]
    | cons l w ih =>
        rw [eval_cons,map_mul,ih,mul_one]
        cases l <;> simp [val,h.proj_a,h.proj_b]
  have er : ∀ rs : List Word, product x y rs = 1 := by
    intro rs
    induction rs with
    | nil => rfl
    | cons l r ih =>
        change (eval x y l)^5 * product x y r = 1
        rw [h.ker _ (ew l),ih,one_mul]
  have t := congrArg (eval x y) check
  rwa [eval_run,eval_reduce,eval_nil,er,mul_one,mul_one] at t

#print axioms raw_one
end Pentagon.Commuting.Letters

namespace Pentagon.Commuting
variable {G K : Type*} [Group G] [Group K] {π : G →* K} {a b s : G}

def g (a s : G) := u a s 3 * u a s 2 * (u a s 0)⁻¹ * u a s 2 * (u a s 4)⁻¹
def k (a s : G) := u a s 1 * u a s 2 * (u a s 3)⁻¹ * (u a s 4)⁻¹
def l2 (a b : G) := a⁻¹*b⁻¹*a*b⁻¹
def l3 (a b : G) := a*a*b*a⁻¹*b*a⁻¹
def l4 (a b : G) := a*b*a⁻¹
def gn (a b s : G) := l3 a b * MulAut.conj s (l2 a b * l2 a b * (l4 a b)⁻¹)
def kn (a b s : G) := b⁻¹ * MulAut.conj s (l2 a b * (l3 a b)⁻¹) * (l4 a b)⁻¹

theorem u_three (h : Cover π a b s) : u a s 3 = l3 a b * s := by
  rw [show (3:ℤ)= -2+5 by rfl,u_period h]
  calc _ = a^2 * (MulAut.conj s a)⁻¹ * (MulAut.conj s a)⁻¹ * s := by
            simp only [u,show (-2:ℤ)= -(↑(2:ℕ) : ℤ) by rfl,zpow_neg,zpow_natCast,
              pow_two,MulAut.conj_apply]
            group
            rw [show (2:ℤ)=↑(2:ℕ) by rfl,zpow_natCast,pow_two]
       _ = _ := by rw [h.x,pow_two,l3]; group

theorem u_four (h : Cover π a b s) : u a s 4 = l4 a b * s := by
  rw [show (4:ℤ)= -1+5 by rfl,u_period h]
  exact u_neg_one h.toShear

theorem g_form (h : Cover π a b s) : g a s = gn a b s * s := by
  rw [g,u_three h,u_two h.toShear,u_zero,u_four h,gn,MulAut.conj_apply,l2]
  group

theorem k_form (h : Cover π a b s) : k a s = kn a b s := by
  rw [k,u_three h,u_two h.toShear,u_one h.toShear,u_four h,kn,MulAut.conj_apply,l2]
  group

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem expand (h : Cover π a b s) :
    MulAut.conj s⁻¹ ((gn a b s)⁻¹ * (kn a b s)⁻¹ * gn a b s) * kn a b s =
      Letters.eval a b Letters.raw := by
  simp only [gn,kn,l2,l3,l4,map_mul (MulAut.conj s),map_inv (MulAut.conj s),h.x,h.y]
  simp only [map_mul (MulAut.conj s⁻¹),map_inv (MulAut.conj s⁻¹),right_x h.toShear,
    right_y h.toShear,Letters.raw,Letters.eval_cons,Letters.eval_nil,Letters.val,
    mul_inv_rev,inv_inv,mul_one,mul_assoc]

theorem commutation (h : Cover π a b s) : Commute (g a s) (k a s) := by
  rw [g_form h,k_form h]
  have e := (expand h).trans (Letters.raw_one a b h)
  apply (mul_left_cancel (a := (gn a b s * s)⁻¹ * (kn a b s)⁻¹))
  calc _ = MulAut.conj s⁻¹ ((gn a b s)⁻¹ * (kn a b s)⁻¹ * gn a b s) * kn a b s := by
            rw [MulAut.conj_apply]; group
       _ = _ := by rw [e]; group

/-- Centered words, using the representatives 0 through 4 modulo five.
The central letter is raised directly to the zeroth coordinate. -/
def pal40214 (a s : G) :=
  u a s 4 ^ 2 * u a s 3 ^ 3 * (u a s 2 * u a s 0 ^ 4 * u a s 2) * u a s 3 ^ 3 * u a s 4 ^ 2
def pal01144 (a s : G) :=
  u a s 4 ^ 2 * u a s 3 ^ 2 * (u a s 2 ^ 3 * (u a s 1 ^ 3 * u a s 1 ^ 3) * u a s 2 ^ 3) *
    u a s 3 ^ 2 * u a s 4 ^ 2
def v (a s : G) := u a s 4 ^ 2 * u a s 3 ^ 2

theorem fourth {w : G} (h : w^5 = 1) : w^4 = w⁻¹ := by
  apply mul_right_cancel (b := w)
  rw [←pow_succ,h,inv_mul_cancel]

theorem sixth {w : G} (h : w^5 = 1) : w^3 * w^3 = w := by
  rw [←pow_add,show (3:ℕ)+3=5+1 by rfl,pow_succ,h,one_mul]

theorem center {z r : G} (l m : G) (hz : Commute z r) (hr : r^5=1) :
    MulAut.conj (r^2*z^2)⁻¹ (r^2*l*m*l*r^2) = (z^2)⁻¹*l*m*(l*z^2)*r⁻¹ := by
  calc _ = (z^2)⁻¹*l*m*l*((r^2*r^2)*z^2) := by
            simp only [MulAut.conj_apply,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left]
       _ = _ := by
            rw [← pow_add,show (2:ℕ)+2=4 by rfl,fourth hr,← (hz.inv_right.pow_left 2).eq]
            simp only [mul_assoc]

theorem reduce_g (h : Cover π a b s) : MulAut.conj (v a s)⁻¹ (pal40214 a s) = g a s := by
  have t := u_torsion h.toShear
  have e : Commute (u a s 3) (u a s 4) := adjacent h.toShear 3
  rw [v,pal40214,center _ _ e (t 4),fourth (t 0),
    ←pow_add,show (3:ℕ)+2=5 by rfl,t 3,mul_one,
    show (u a s 3)^3 = (u a s 3)^2 * u a s 3 by rw [←pow_succ],
    inv_mul_cancel_left,g]
  simp only [mul_assoc]

theorem reduce_k (h : Cover π a b s) : MulAut.conj (v a s)⁻¹ (pal01144 a s) = k a s := by
  have t := u_torsion h.toShear
  have e : Commute (u a s 3) (u a s 4) := adjacent h.toShear 3
  have w : Commute (u a s 2) (u a s 1) := (adjacent h.toShear 1).symm
  rw [v,pal01144,center _ _ e (t 4),inv_mul_cancel,one_mul,←pow_add (u a s 3),
    show (2:ℕ)+2=4 by rfl,fourth (t 3),sixth (t 1),(w.pow_left 3).eq,
    mul_assoc (u a s 1),sixth (t 2)]
  rfl

theorem pal_commutation (h : Cover π a b s) : Commute (pal40214 a s) (pal01144 a s) := by
  apply (MulAut.conj (v a s)⁻¹).injective
  rw [map_mul,map_mul,reduce_g h,reduce_k h]
  exact (commutation h).eq

theorem k_five (h : Cover π a b s) : k a s ^ 5 = 1 := by
  apply h.ker
  simp only [k,map_mul,map_inv,proj_u h,mul_inv_cancel_right,mul_inv_cancel]

theorem g_degree (h : Cover π a b s) : π (g a s) = π s := by
  simp only [g,map_mul,map_inv,proj_u h,mul_inv_cancel_right]

theorem mixed (h : Cover π a b s) (i : ℕ) :
    (g a s * k a s ^ i)^5 = g a s ^ 5 := by
  rw [((commutation h).pow_right i).mul_pow,pow_right_comm (k a s) i 5,
    k_five h,one_pow,mul_one]

#print axioms commutation
#print axioms pal_commutation
#print axioms mixed
end Pentagon.Commuting

namespace Pentagon.Realization
open Commuting
theorem signed_pair : Commute (g a s) (k a s) := commutation cover
theorem centered_pair : Commute (pal40214 a s) (pal01144 a s) := pal_commutation cover

#print axioms centered_pair
end Pentagon.Realization
