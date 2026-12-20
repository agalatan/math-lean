-- codex-2f29
import Burnside5.Core.Mirror
import Burnside5.Core.Mid
import Burnside5.Core.FortyTwo

/-!
One vanishing commutator on a particular lift of generator 33 suffices.
The HWW evaluations of the two words are separate finite calculations.
-/
namespace Burnside5.Burnside.PairLift
open Subgroup Mirror

variable {G : Type*} [Group G]

def signal (x y : G) := D (M (D (M (D x y) y) y) y) y

theorem signal_inverts (h : Five G) (x y : G) :
    signal x y⁻¹ = (signal x y)⁻¹ := by
  unfold signal
  rw [D_symm x, M_symm h, D_symm (M (D x y) y) y, M_symm h, D_symm]

theorem signal_finite (h : Five G) (x y : G) : F (signal x y) y ↔ F x y := by
  rw [signal, D_finite h, M_finite h, D_finite h, M_finite h, D_finite h]

theorem signal_map {H : Type*} [Group H] (f : G →* H) (x y : G) :
    f (signal x y) = signal (f x) (f y) := by
  simp only [signal, M, D, z, root, cj, map_inv, map_mul, map_pow]

/-- At fixed y, two elements in C(y) whose quotient is a square
force the square root to lie in C(y). -/
theorem recover (h : Five G) {t v y : G}
    (a : Commute (t * v) y) (b : Commute (t * v⁻¹) y) : Commute v y := by
  have sq := (b.inv_left.mul_left a).pow_left 3
  rw [show (t * v⁻¹)⁻¹ * (t * v) = v^2 by rw [pow_two]; group] at sq
  exact (root_square h v) ▸ (show Commute (root (v^2)) y from sq)

theorem finite_of_two (h : Five G) {t x y : G}
    (a : Commute (t * signal x y) y)
    (b : Commute (t * signal x y⁻¹) y⁻¹) : F x y := by
  rw [signal_inverts h] at b
  have b' := b.inv_right
  rw [inv_inv] at b'
  apply (signal_finite h x y).mp
  apply Fibonacci.finite_pair h
  rw [Triangle.cj_fix (recover h a b')]

/-- Swap x and y in the reversal and omit its extra initial factor in the second input. -/
def side (x y : G) := FortyTwo.r (cm x y) (cm (cm x y) y)

def fixed (x y : G) := cm (mid (side x y) (side x y⁻¹)) (x^2)

def lift33 (x y : G) := fixed x y * signal x y

theorem fixed_symm (h : Five G) (x y : G) : fixed x y⁻¹ = fixed x y := by
  rw [fixed, inv_inv, mid_swap h, fixed]

theorem fixed_map {H : Type*} [Group H] (f : G →* H) (x y : G) :
    f (fixed x y) = fixed (f x) (f y) := by
  simp only [fixed, mid, side, FortyTwo.r, cm, cj, map_mul, map_inv, map_pow]

theorem finite_of_flip (h : Five G) {x y : G}
    (f : G →* G) (fx : f x = x) (fy : f y = y⁻¹)
    (e : cm (lift33 x y) y = 1) : F x y := by
  have a : Commute (fixed x y * signal x y) y := Square.cm_eq_one.mp e
  have b := a.map f
  rw [map_mul, fixed_map, signal_map, fx, fy, fixed_symm h] at b
  exact finite_of_two h a b

open Free

theorem free_finite_of_one (e : cm (lift33 x y) y = 1) : Finite B := by
  have fin := finite_of_flip five (Free.lift five x y⁻¹) (lift_x _ _ _) (lift_y _ _ _) e
  unfold F at fin
  rw [generated] at fin
  exact Finite.of_surjective (⊤ : Subgroup B).subtype
    (fun z ↦ ⟨⟨z, mem_top z⟩, rfl⟩)

#print axioms free_finite_of_one

end Burnside5.Burnside.PairLift
