import OrbitColor
import Mathlib.Data.ZMod.Basic

/-! The age of all closed colors fails the extension property for partial
automorphisms, even if an infinite extension and fresh colors are allowed. -/
namespace OrbitColor.Gap
abbrev A := ZMod 5
abbrev Label := A × A × A × A × Bool

def tag : Color A Label := fun a b c d e =>
  (b-a, c-b, d-c, e-d, decide (a = 0 ∧ e = 4))

def inc : Equiv.Perm A := Equiv.addRight 1

theorem tag_closed : Closes tag := by
  intro a b c d e f h
  simp only [tag, Prod.mk.injEq] at h
  obtain ⟨i,j,k,l,_⟩ := h
  have eq : f-a = (b-a) + (c-b) + (d-c) + (e-d) + (f-e) := by abel
  rw [← l, ← k, ← j, ← i] at eq
  exact sub_eq_zero.mp (eq.trans ((by decide : ∀ x : A, x+x+x+x+x = 0) _))

/-- The restriction to the first four points is a partial automorphism. -/
theorem partial_inc (a b c d e : A) (ha : a ≠ 4) (he : e ≠ 4) :
    tag (inc a) (inc b) (inc c) (inc d) (inc e) = tag a b c d e := by
  have z : a + 1 ≠ 0 := (by decide : ∀ i : A, i ≠ 4 → i+1 ≠ 0) a ha
  change tag (a+1) (b+1) (c+1) (d+1) (e+1) = _
  simp [tag, z, he]

/-- No extension to an automorphism in any closed-color structure. -/
theorem no_extension {X Y : Type} (C : Color X Y) (hc : Closes C)
    (j : A → X) (k : Label ↪ Y)
    (em : ∀ a b c d e, C (j a) (j b) (j c) (j d) (j e) = k (tag a b c d e))
    (p : Equiv.Perm X) (hp : Keeps C p)
    (ep : ∀ i : A, i ≠ 4 → p (j i) = j (inc i)) : False := by
  have h := (hp (j 0) (j 1) (j 2) (j 3) (j 4)).symm
  rw [ep 0 (by decide), ep 1 (by decide), ep 2 (by decide), ep 3 (by decide)] at h
  change C (j 0) (j 1) (j 2) (j 3) (j 4) = C (j 1) (j 2) (j 3) (j 4) (p (j 4)) at h
  have last := hc _ _ _ _ _ _ h
  rw [last,em,em] at h
  exact (by decide : tag 0 1 2 3 4 ≠ tag 1 2 3 4 0) (k.injective h)

#print axioms tag_closed
#print axioms partial_inc
#print axioms no_extension
end OrbitColor.Gap
