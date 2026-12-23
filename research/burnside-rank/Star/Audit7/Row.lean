-- codex-2f29
import Audit7.DirectStar
import Audit7.Three

/-! One omitted HWW row and five explicit substitutions. -/
namespace Wheel125.Row
open BurnsideFrontier Subgroup Wheel125.One Wheel125.Polygon Wheel125.Ordinary
open Wheel125.DirectStar
variable {G : Type*} [Group G]

def x3 (q t : G) := comm t q
def x5 (q t : G) := comm (x3 q t) t
def x7 (q t : G) := comm (x5 q t) q
def x9 (q t : G) := comm (x7 q t) q
def x11 (q t : G) := comm (x9 q t) q
def row (q t : G) := comm (x11 q t) (x9 q t)

theorem reduce (h : IsExponentFive G) (q t : G) (r : row q t = 1) :
    Finite (pair q (x5 q t)) := by
  have a : Finite (pair q (x9 q t)) := by
    apply doubleEngel h
    have e : comm q (x9 q t) = (x11 q t)⁻¹ := by unfold x11 One.comm; group
    rw [e]
    calc
      _ = x11 q t * (row q t)⁻¹ * (x11 q t)⁻¹ := by unfold row One.comm;group
      _ = 1 := by rw [r,inv_one,mul_one,mul_inv_cancel]
  rw [flipPair,x9,reducePair h,x7,reducePair h] at a
  rwa [flipPair]

def minus (q t : G) := turn q t * (turn (turn q t) t)⁻¹ * turn q t

theorem minus_pair (l : Finite (pair x (x5 x y))) (h : IsExponentFive G) (q t : G) :
    Finite (pair q (minus q t)) := by
  have i := map_pair (burnside25Lift h q t) l
  simp only [x5,x3,One.comm,map_mul,map_inv,x,y,burnside25Lift_a,burnside25Lift_b] at i
  change Finite (pair q (x5 q t)) at i
  obtain ⟨j,k⟩ := genpair q (x5 q t)
  have e : minus q t = q * x5 q t := by unfold x5 x3 One.comm minus turn;group
  rw [e]
  exact Finite.of_injective _ (inclusion_injective (pair_le j ((pair q _).mul_mem j k)))

def f1 (q t : G) := minus q (q⁻¹*t)
def f2 (q t : G) := minus q (q⁻¹*t^2)
def f3 (q t : G) := minus q⁻¹ ((q⁻¹)^2*t⁻¹)
def f4 (q t : G) := minus q (q*t^2)
def f5 (q t : G) := minus (q^2) (q^2*t)
def product (q t : G) := f1 q t * f2 q t * f3 q t * f4 q t * f5 q t

theorem product_eq (h : IsExponentFive G) (q t : G) :
    product q t = turn q t * q⁻¹ * (turn q t)⁻¹ := by
  let b := turn q t
  let c := turn b t
  let e := turn q t⁻¹
  let d := turn e t⁻¹
  have p : t^4 = t⁻¹ := by apply eq_inv_of_mul_eq_one_left;rw [← pow_succ];exact h _
  have g : turn (turn q (t^2)) (t^2) = e := by
    calc
      _ = turn q (t^4) := by unfold turn;group
      _ = e := by rw [p]
  have i : f1 q t = b^2 * c⁻¹ := by
    unfold f1 minus c b turn
    simp only [pow_two]
    group
    simp [zpow_ofNat,pow_succ,mul_assoc]
  have j : f2 q t = c^2 * e⁻¹ := by
    rw [← g];unfold f2 minus c b turn;simp only [pow_two];group
  have k : f3 q t = e * d * e^2 := by
    calc
      _ = e * d * (e^3)⁻¹ := by unfold f3 minus d e turn;simp only [pow_succ,pow_zero];group
      _ = _ := by rw [show (e^3)⁻¹ = e^2 by
                    symm;apply eq_inv_of_mul_eq_one_left;rw [← pow_add];exact h e]
  have l : f4 q t = e⁻¹ * c^2 := by
    rw [← g];unfold f4 minus c b turn;simp only [pow_two];group
  have m : f5 q t = (c^2)⁻¹ * b⁻¹ := by
    calc
      _ = (c^2)⁻¹ * b^4 := by unfold f5 minus c b turn;simp only [pow_succ,pow_zero];group
                              simp [zpow_ofNat,pow_succ,mul_assoc]
      _ = _ := by rw [show b^4 = b⁻¹ by
                    apply eq_inv_of_mul_eq_one_left;rw [← pow_succ];exact h _]
  have r : b * c * d * e = q⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    simpa only [mul_assoc] using DirectStar.norm h q t
  rw [product,i,j,k,l,m,← r]
  change _ = b * _ * b⁻¹
  simp only [pow_two]
  group

#print axioms reduce
#print axioms minus_pair
#print axioms product_eq
end Wheel125.Row
