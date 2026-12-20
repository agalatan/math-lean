-- codex-2f29
import Paths

/-! Shift and reflection on the three-dimensional finite bracket kernel.
The kernel identification is an input from the HWW calculation. -/
namespace Star

structure Six where
  a : k
  b : k
  c : k
  d : k
  e : k
  g : k

namespace Six

def f (w : Six) := w.a - w.c
def star (w : Six) := w.b - w.c
def shift (w : Six) : Six :=
  ⟨w.c, w.e, w.g, w.a - w.c + w.e, w.b - w.c + w.g, w.d - w.e + w.g⟩
def reflect (w : Six) : Six :=
  ⟨-w.c, -w.b, -w.a, -w.b + w.c - w.g, -w.a + w.c - w.e, -w.a + w.b - w.d⟩

/-- Coordinates on the span of r, Z and (T - 1)^3 z, respectively. -/
def row (x y z : k) : Six :=
  ⟨x + 2*y - z, x + y, x + 2*y + z, x + y + 3*z, x + y + z, x + 2*y - 2*z⟩

def allowed (w : Six) : Prop := ∃ x y z, row x y z = w

theorem shift_row (x y z : k) : (row x y z).shift = row x (y + z) z := by
  unfold shift row
  congr 1 <;> ring_nf <;> simp [sub_eq_add_neg, show (4 : k) = -1 by decide,
    show (3 : k) = -2 by decide]

theorem reflect_row (x y z : k) : (row x y z).reflect = row (-x) (-y) z := by
  unfold reflect row
  congr 1 <;> ring

theorem transfer {w : Six} (hw : allowed w) :
    f w = 2 * (star w.shift - star w) := by
  obtain ⟨x, y, z, rfl⟩ := hw
  rw [shift_row]
  unfold f star row
  ring

theorem zero_iff_fixed {w : Six} (hw : allowed w) : f w = 0 ↔ shift w = w := by
  constructor
  · obtain ⟨x, y, z, rfl⟩ := hw
    have eq : f (row x y z) = -(2 * z) := by unfold f row; ring
    have kill : ∀ t : k, -(2 * t) = 0 → t = 0 := by decide
    rw [eq]
    intro h
    rw [shift_row, kill z h, add_zero]
  · intro h
    rw [transfer hw, h, sub_self, mul_zero]

theorem reflect_f (w : Six) : f (reflect w) = f w := by
  unfold f reflect
  ring

end Six

section Difference

variable {A : Type} [AddCommGroup A] [Module k A]
variable (T R : A →ₗ[k] A) (F S : A →ₗ[k] k) (Ω : A → Six)

/-- Only differences of reflection-even rows need a reduction in the second marking. -/
def testRow (u : A) : A := T (u + R u) - (u + R u)

theorem reduce_to_star (u : A)
    (hu : (Ω u).allowed) (ht : ∀ a, Ω (T a) = (Ω a).shift)
    (hr : Ω (R u) = (Ω u).reflect)
    (hf : ∀ a, F a = (Ω a).f) (hs : ∀ a, S a = (Ω a).star) :
    F u = S (testRow T R u) := by
  have hv : (Ω (R u)).allowed := by
    obtain ⟨x, y, z, heq⟩ := hu
    rw [hr, ← heq, Six.reflect_row]
    exact ⟨_, _, _, rfl⟩
  have aux (a : A) (h : (Ω a).allowed) : F a = 2 * (S (T a) - S a) := by
    rw [hf, hs, hs, ht, Six.transfer h]
  have symm : F (R u) = F u := by rw [hf, hf, hr, Six.reflect_f]
  have h₁ := aux u hu
  have h₂ := aux (R u) hv
  rw [symm] at h₂
  have inj : ∀ a b : k, 2 * a = 2 * b → a = b := by decide
  apply inj
  unfold testRow
  rw [map_sub, map_add, map_add, map_add]
  calc
    2 * F u = F u + F u := two_mul _
    _ = 2 * (S (T u) - S u) + 2 * (S (T (R u)) - S (R u)) := congrArg₂ (· + ·) h₁ h₂
    _ = _ := by ring

end Difference
end Star
