-- Burnside5/Directions/PowerDivided.lean
import Burnside5.Directions.Divided

namespace Burnside.Divided

theorem conv_scale (s : Int) (a b : A) (w : W) :
    conv (fun t => s*a t) b w = s*conv a b w := by
  induction w generalizing a with
  | nil => simp [conv, Int.mul_assoc]
  | cons x t ih =>
    simp only [conv]
    rw [ih (fun u => a (x::u)), Int.mul_assoc, Int.mul_add]

theorem conv_addr (a b c : A) (w : W) :
    conv a (fun t => b t+c t) w = conv a b w + conv a c w := by
  induction w generalizing a with
  | nil => simp [conv,Int.mul_add]
  | cons x t ih =>
    simp only [conv,Int.mul_add]
    rw [ih (fun u => a (x::u))]
    omega

theorem conv_assoc (a b c : A) (w : W) :
    conv (conv a b) c w = conv a (conv b c) w := by
  induction w generalizing a with
  | nil => simp [conv,Int.mul_assoc]
  | cons x t ih =>
    simp only [conv]
    rw [conv_add,conv_scale,ih (fun u => a (x::u)),Int.mul_assoc,Int.mul_add]
    omega

theorem mul_assoc (a b c : A) : mul (mul a b) c = mul a (mul b c) := by
  funext w
  unfold mul
  simp only [conv_add,conv_addr,conv_assoc]
  omega

def empty : A := fun _ => 0
theorem mul_empty (a : A) : mul a empty = a := by
  funext w
  have E : conv a empty w = 0 := by
    induction w generalizing a with
    | nil => simp [conv,empty]
    | cons x t ih => rw [conv,ih]; simp [empty]
  simp [mul,E,show empty w=0 from rfl]

theorem empty_mul (a : A) : mul empty a = a := by
  funext w
  have E : conv empty a w = 0 := by
    induction w with
    | nil => simp [conv,empty]
    | cons x t ih =>
      rw [conv]
      change 0*a (x::t) + conv empty a t = 0
      rw [ih,Int.zero_mul,Int.zero_add]
  simp [mul,E,show empty w=0 from rfl]

def pow (a : A) : Nat → A
  | 0 => empty
  | k+1 => mul (pow a k) a

theorem pow_add (a : A) (k l : Nat) :
    pow a (k+l) = mul (pow a k) (pow a l) := by
  induction l with
  | zero => simp [pow,mul_empty]
  | succ l ih =>
    rw [← Nat.add_assoc,pow,ih,pow.eq_2 a l,mul_assoc]

theorem fifth_pow (a : A) : fifth a = pow a 5 := by
  simp [pow,fifth,empty_mul]

theorem iterates (a : A) (k l : Nat) : pow (pow a k) l = pow a (k*l) := by
  induction l with
  | zero => simp [pow]
  | succ l ih => rw [pow,ih,Nat.mul_succ,pow_add]

theorem repeats (a : A) (k : Nat) : product (List.replicate k a) = pow a (5*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,product,ih,fifth_pow,Nat.mul_succ,Nat.add_comm,pow_add]

theorem normalized (a : A) (ha : a [] = 0) (k : Nat) :
    (∀ w : W, w.length ≤ 4 → 5 ∣ log4 (pow a k) w - (k:Int)*log4 a w) ∧
    5 ∣ charge (fifth (pow a k)) - (k:Int)*charge (fifth a) := by
  have z : pow a k [] = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [pow,mul,conv,ha,ih]
  apply power_scaling a (pow a k) ha z k
  intro w _
  rw [repeats,fifth_pow,iterates,Nat.mul_comm]

end Burnside.Divided
#print axioms Burnside.Divided.normalized
