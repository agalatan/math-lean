-- codex-2f29
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Abel

/-! Star. Relations among fifth powers that are valid for every radius. -/
namespace Star

variable {G A : Type} [Group G] [AddCommGroup A]

def orbit (z u : G) : G := z * u * z⁻¹

/-- Only the restriction to D matters. In applications D is the kernel of the first voltage
inside the current pointed subgroup, and h is the central entry of an arbitrary lift. -/
structure Charge (D : Subgroup G) (A : Type) [AddCommGroup A] where
  h : G → A
  mul : ∀ {a b}, a ∈ D → b ∈ D → h (a * b) = h a + h b

variable {D : Subgroup G}

structure Window (D : Subgroup G) (z u : G) : Prop where
  base : z ^ 5 ∈ D
  mid : u ∈ D
  left : orbit z⁻¹ u ∈ D
  right : orbit z u ∈ D
  farLeft : orbit (z⁻¹ ^ 2) u ∈ D
  farRight : orbit (z ^ 2) u ∈ D

theorem Window.flip {z u : G} (w : Window D z u) : Window D z⁻¹ u := by
  refine ⟨?_, w.mid, ?_, w.left, ?_, w.farLeft⟩
  · rw [inv_pow]
    exact D.inv_mem w.base
  · simpa only [inv_inv] using w.right
  · simpa only [inv_inv] using w.farRight

theorem Charge.inv (l : Charge D A) {a : G} (ha : a ∈ D) : l.h a⁻¹ = -l.h a := by
  have t := l.mul (D.inv_mem ha) ha
  have r := l.mul D.one_mem D.one_mem
  rw [one_mul] at r
  have zero : l.h 1 = 0 := by
    exact add_left_cancel (show l.h 1 + l.h 1 = l.h 1 + 0 by rw [← r, add_zero])
  rw [inv_mul_cancel, zero] at t
  exact eq_neg_of_add_eq_zero_left t.symm

def orbitSum (l : Charge D A) (z u : G) : A :=
  l.h (orbit (z⁻¹ ^ 2) u) + l.h (orbit z⁻¹ u) + l.h u + l.h (orbit z u) +
  l.h (orbit (z ^ 2) u)

theorem orbitSum_inv (l : Charge D A) (z u : G) : orbitSum l z⁻¹ u = orbitSum l z u := by
  simp only [orbitSum, inv_inv]
  abel

theorem norm_one (l : Charge D A) {z u : G} (w : Window D z u) :
    l.h ((z * u) ^ 5) = l.h (z ^ 5) + orbitSum l z u := by
  have eq : (z * u) ^ 5 =
      orbit z u * orbit (z ^ 2) u * z ^ 5 * orbit (z⁻¹ ^ 2) u * orbit z⁻¹ u * u := by
    unfold orbit
    simp only [pow_succ, pow_zero]
    group
  have a := D.mul_mem w.right w.farRight
  have b := D.mul_mem a w.base
  have c := D.mul_mem b w.farLeft
  rw [eq, l.mul (D.mul_mem c w.left) w.mid, l.mul c w.left, l.mul b w.farLeft,
    l.mul a w.base, l.mul w.right w.farRight]
  unfold orbitSum
  abel

theorem norm_two (l : Charge D A) {z u : G} (w : Window D z u) :
    l.h ((z ^ 2 * u) ^ 5) = l.h (z ^ 5) + l.h (z ^ 5) + orbitSum l z u := by
  have eq : (z ^ 2 * u) ^ 5 = orbit (z ^ 2) u * z ^ 5 * orbit z⁻¹ u * orbit z u *
      z ^ 5 * orbit (z⁻¹ ^ 2) u * u := by
    unfold orbit
    simp only [pow_succ, pow_zero]
    group
    simp only [show z ^ (2 : ℤ) = z * z from by simpa using pow_two z, mul_assoc]
  have a := D.mul_mem w.farRight w.base
  have b := D.mul_mem a w.left
  have c := D.mul_mem b w.right
  have d := D.mul_mem c w.base
  rw [eq, l.mul (D.mul_mem d w.farLeft) w.mid, l.mul d w.farLeft, l.mul c w.base,
    l.mul b w.right, l.mul a w.left, l.mul w.farRight w.base]
  unfold orbitSum
  abel

theorem norm_negative (l : Charge D A) {z u : G} (w : Window D z u) :
    l.h ((z⁻¹ * u) ^ 5) = -l.h (z ^ 5) + orbitSum l z u ∧
    l.h ((z⁻¹ ^ 2 * u) ^ 5) = -(l.h (z ^ 5) + l.h (z ^ 5)) + orbitSum l z u := by
  rw [norm_one l w.flip, norm_two l w.flip, inv_pow, l.inv w.base, orbitSum_inv]
  exact ⟨rfl, by abel⟩

end Star
