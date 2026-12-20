-- codex-8e3d · #158
import Mathlib.Tactic.Group
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Logic.Function.Iterate

/-! Ordered products for the order-three overlap in CYCLIC.md. -/

namespace CyclicOverlap

variable {G : Type*} [Group G]

/-- Successive factors are related by the map f. -/
def chain (f : G → G) (x : G) : ℕ → G
  | 0 => 1
  | k+1 => chain f x k * f^[k] x

/-- Split the increasing product at a given position. -/
theorem splitChain (f : G → G) (h : ∀ a b, f (a*b) = f a * f b)
    (x : G) (k l : ℕ) :
    chain f x (k+l) = chain f x k * f^[k] (chain f x l) := by
  have mul : ∀ (n : ℕ) (u v : G), f^[n] (u*v) = f^[n] u * f^[n] v := by
    intro n
    induction n with
    | zero => intros; rfl
    | succ n ih => intro a b; rw [Function.iterate_succ_apply, h, ih]; rfl
  have one : f^[k] 1 = 1 := by
    exact mul_left_cancel (show f^[k] 1 * f^[k] 1 = f^[k] 1 * 1 by rw [← mul, one_mul, mul_one])
  induction l with
  | zero => simp [chain, one]
  | succ l ih =>
    rw [← Nat.add_assoc, chain, ih, chain, mul, Function.iterate_add_apply, mul_assoc]

/-- Take the product in consecutive blocks. -/
theorem blocks (f : G → G) (h : ∀ a b, f (a*b) = f a * f b)
    (x : G) (k l : ℕ) :
    chain f x (k*l) = chain (f^[k]) (chain f x k) l := by
  induction l with
  | zero => simp [chain]
  | succ l ih =>
    rw [Nat.mul_succ, splitChain f h, ih, Function.iterate_mul, chain]

/-- A period of fifteen makes a length-76 product collapse. -/
theorem collapse (f : G → G) (h : ∀ a b, f (a*b) = f a * f b)
    (period : f^[15] = id) (five : ∀ a : G, a^5 = 1) (x : G) :
    chain f x 76 = x := by
  have h75 : f^[15*5] = id := by rw [Function.iterate_mul, period, Function.iterate_id]
  have hid (y : G) (k : ℕ) : chain id y k = y^k := by
    induction k with
    | zero => simp [chain]
    | succ k ih => simp [chain, ih, pow_succ]
  rw [show 76 = 15*5+1 from rfl, chain, h75, blocks f h x 15 5, period, hid, five, one_mul]
  rfl

/-- An explicit two-sided inverse for the product of the two coordinates. -/
theorem recover (θ : G ≃* G) (period : (⇑θ)^[15] = id)
    (five : ∀ a : G, a^5 = 1) (x : G) :
    let invProd := fun z ↦ chain ((⇑θ)^[2]) z 38
    invProd (x * θ x) = x ∧ invProd x * θ (invProd x) = x := by
  let f : G → G := θ
  have h : ∀ a b, f (a*b) = f a * f b := map_mul θ
  have two (z : G) : chain f z 2 = z * f z := by simp [chain]
  have sq : (f^[2])^[15] = id := by
    rw [← Function.iterate_mul, Nat.mul_comm, Function.iterate_mul, show f^[15] = id from period,
      Function.iterate_id]
  have back : (f^[2])^[38] = f := by
    rw [← Function.iterate_mul, show 2*38 = 15*5+1 from rfl, Function.iterate_add,
      Function.iterate_mul, show f^[15] = id from period, Function.iterate_id]
    rfl
  constructor
  · change chain (f^[2]) (x * f x) 38 = x
    rw [← two, ← blocks f h, collapse f h period five]
  · have hs : ∀ a b, (f^[2]) (a*b) = (f^[2]) a * (f^[2]) b := by
      intro a b
      change f (f (a*b)) = f (f a) * f (f b)
      rw [h, h]
    have eq := splitChain (f^[2]) hs x 38 38
    rw [back, collapse _ hs sq five] at eq
    exact eq.symm

/-- The order-three change of pair rotates the three letters. -/
theorem rotate (g s : G) : s⁻¹ * (g⁻¹*s⁻¹)⁻¹ = g := by group

/-- Agreement of the two shear coordinates at a fixed point of the lift. -/
theorem graph (α q : G ≃* G) (x : G) (hx : q x = x) :
    α.symm (q (α.symm (α x))) = α.symm x := by rw [α.symm_apply_apply, hx]

#print axioms splitChain
#print axioms blocks
#print axioms collapse
#print axioms recover
#print axioms rotate
#print axioms graph
end CyclicOverlap
