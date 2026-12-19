-- TwoSlopes.lean
import Mathlib.Tactic.Group
import Mathlib.Dynamics.PeriodicPts.Defs
namespace TwoSlopes
open Function
variable {G : Type*} [Group G]

def Exp5 (G : Type*) [Group G] := ∀ x : G, x^5 = 1

def zeroStep (y x : G) := (x^2)⁻¹ * y * (x^2)⁻¹
def oneStep (y x : G) := y * zeroStep y x * y
def edge (y x : G) := (y * (x^2)⁻¹)^3 * x
def coord (y x : G) := (x*y)^3

theorem six (h : Exp5 G) (x : G) : (x^3)^2 = x := by
  rw [←pow_mul, show (3:ℕ)*2=5+1 by rfl, pow_succ, h, one_mul]

theorem root (h : Exp5 G) (x : G) : (x^2)^3 = x := by
  rw [←pow_mul, show (2:ℕ)*3=5+1 by rfl, pow_succ, h, one_mul]

theorem edge_iff (h : Exp5 G) (y x u : G) :
    edge y x = u ↔ y = u * (x⁻¹ * u * x) := by
  constructor
  · intro e
    rw [←e,edge]
    let t := y * (x^2)⁻¹
    change y = t^3 * x * (x⁻¹ * (t^3*x) * x)
    calc y = (t^3)^2 * x^2 := by rw [six h]; unfold t; group
         _ = _ := by rw [pow_two x]; group
  · intro e
    rw [e,edge,show u * (x⁻¹*u*x) * (x^2)⁻¹ = (u*x⁻¹)^2 by rw [pow_two (u*x⁻¹)]; group,root h]
    group

theorem one_eq (y x : G) : oneStep y x = edge y x * x := by
  unfold oneStep zeroStep edge
  simp only [pow_succ,pow_zero,one_mul]; group

theorem edge_const (h : Exp5 G) (y x : G) :
    edge y (oneStep y x) = edge y x := by
  apply (edge_iff h _ _ _).mpr
  rw [one_eq]
  exact ((edge_iff h y x _).mp rfl).trans (by group)

theorem one_iter (h : Exp5 G) (y x : G) (n : ℕ) :
    (oneStep y)^[n] x = edge y x ^ n * x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply, ih, edge_const h, pow_succ, mul_assoc, ←one_eq]

theorem transfer (h : Exp5 G) (y : G) :
    Semiconj (coord y) (zeroStep y) (oneStep y) := by
  intro x
  change (zeroStep y x * y)^3 = y * ((((x*y)^3)^2)⁻¹ * y * (((x*y)^3)^2)⁻¹) * y
  rw [six h,show zeroStep y x * y = ((x^2)⁻¹ * y)^2 by unfold zeroStep; rw [pow_two ((x^2)⁻¹ * y)]; group,root h]
  group

theorem zero_iter (h : Exp5 G) (y x : G) (n : ℕ) :
    (zeroStep y)^[n] x = ((x^2 * coord y x)^n * coord y x)^2 * y⁻¹ := by
  have H := (transfer h y).iterate_right n x
  rw [one_iter h,show edge y (coord y x) = x^2 * coord y x by
    unfold edge coord
    rw [six h,show y * (x*y)⁻¹ = x⁻¹ by group,
        show (x⁻¹)^3 = x^2 by
          rw [inv_pow, inv_eq_iff_mul_eq_one, ←pow_add]; exact h x]] at H
  rw [←H,coord,six h,mul_inv_cancel_right]

theorem one_five (h : Exp5 G) (y x : G) : (oneStep y)^[5] x = x := by
  rw [one_iter h, h, one_mul]

theorem zero_five (h : Exp5 G) (y x : G) : (zeroStep y)^[5] x = x := by
  rw [zero_iter h, h, one_mul, coord,six h,mul_inv_cancel_right]

omit [Group G] in
private theorem five_period {f : G → G} {x : G} (e : f^[5] x = x) (ne : f x ≠ x) :
    minimalPeriod f x = 5 := by
  have d := (show IsPeriodicPt f 5 x from e).minimalPeriod_dvd
  have v : ∀ i : Fin 6, i.val ∣ 5 → i.val = 1 ∨ i.val = 5 := by decide
  exact (v ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide : 0 < 5) d)⟩ d).resolve_left
    (fun p => ne (minimalPeriod_eq_one_iff_isFixedPt.mp p))

theorem one_period (h : Exp5 G) {y : G} (ne : y ≠ 1) (x : G) :
    minimalPeriod (oneStep y) x = 5 := by
  apply five_period (one_five h y x)
  intro e
  have d : edge y x = 1 := mul_right_cancel ((one_eq y x).symm.trans (e.trans (one_mul x).symm))
  apply ne
  simpa using (edge_iff h _ _ _).mp d

theorem zero_period (h : Exp5 G) {y : G} (ne : y ≠ 1) (x : G) :
    minimalPeriod (zeroStep y) x = 5 := by
  apply five_period (zero_five h y x)
  intro e
  have d : oneStep y (coord y x) = coord y x := ((transfer h y) x).symm.trans (congrArg _ e)
  have f := (minimalPeriod_eq_one_iff_isFixedPt.mpr d)
  rw [one_period h ne] at f
  contradiction

#print axioms one_iter
#print axioms zero_iter
#print axioms one_period
#print axioms zero_period
end TwoSlopes
