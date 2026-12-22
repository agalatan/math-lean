-- codex-8e3d, #545
import Mathlib.Tactic.Group
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod

/-! Four corners of a reflected norm grid.
The quotient, finite probe families and partner criterion are inputs.
The palette in the last theorem is the entire record at one grid point. -/

namespace NormRectangle

variable {G : Type*} [Group G]

def cj (a t : G) : G := t⁻¹ * a * t

/-- Two rows of one column difference determine the displacement between the rows. -/
theorem corners (P : G → G → Prop)
    (adj : ∀ d g h, P (g * d * g⁻¹) (h * d * h⁻¹) → P (g⁻¹ * h) d)
    (l a t u w r b c x y : G)
    (hit : P
      (l * cj a (t * w) * r * x * b * (l * cj a (t * w) * r * y * b)⁻¹)
      (l * cj a (u * w) * r * x * c * (l * cj a (u * w) * r * y * c)⁻¹)) :
    P (cj ((cj a t)⁻¹ * cj a u) w) (r * (x * y⁻¹) * r⁻¹) := by
  let d := r * (x * y⁻¹) * r⁻¹
  let g := l * cj a (t * w)
  let h := l * cj a (u * w)
  have e : cj ((cj a t)⁻¹ * cj a u) w = g⁻¹ * h := by unfold g h cj; group
  rw [e]
  apply adj d g h
  convert hit using 1 <;> dsimp only [g, h, d] <;> group

variable {I J W X Z : Type*}

/-- The winning probe and position may depend on the right context.
The avoidance hypothesis is on the displaced columns, independently of the row. -/
theorem separate (P : G → G → Prop)
    (adj : ∀ d g h, P (g * d * g⁻¹) (h * d * h⁻¹) → P (g⁻¹ * h) d)
    (a t u : G) (z z' : Z) (hz : z ≠ z')
    (w : W → G) (l r : I → J → G) (b c : W → I → J → G)
    (f : I → J → Z → G) (j : W → I → J)
    (dist : ∀ x y, x ≠ y → ∀ k : I → J, ∃ i, f i (k i) x ≠ f i (k i) y)
    (avoid : ∀ d : G, d ≠ 1 → ∀ D : I → J → G,
      ∃ s, ∀ i k, D i k ≠ 1 → ¬P (cj d (w s)) (D i k))
    (hit : ∀ s i, let k := j s i
      let out := fun (v m : G) (p : Z) ↦ l i k * cj a (v * w s) * r i k * f i k p * m
      P (out t (b s i k) z * (out t (b s i k) z')⁻¹)
        (out u (c s i k) z * (out u (c s i k) z')⁻¹)) :
    cj a t = cj a u := by
  by_contra h
  have hd : (cj a t)⁻¹ * cj a u ≠ 1 := fun e ↦ h (inv_mul_eq_one.mp e)
  obtain ⟨s, hs⟩ := avoid _ hd (fun i k ↦ r i k * (f i k z * (f i k z')⁻¹) * (r i k)⁻¹)
  obtain ⟨i, hi⟩ := dist z z' hz (j s)
  apply hs i (j s i)
  · intro he
    apply hi
    have e := congrArg (fun g ↦ (r i (j s i))⁻¹ * g * r i (j s i)) he
    apply mul_inv_eq_one.mp
    group at e
    simpa using e
  · exact corners P adj _ _ _ _ _ _ _ _ _ _ (hit s i)

variable {C : Type*} [Fintype X] [Fintype Z] [Fintype C]

/-- More rows than colors give an injection of columns into row pairs with a color. -/
theorem count (color : X → Z → C) (more : Fintype.card C < Fintype.card X)
    (rect : ∀ x y z u, x ≠ y → color x z = color y z → color x u = color y u →
      color x z = color x u → z = u) :
    Fintype.card Z ≤ Fintype.card X * (Fintype.card X * Fintype.card C) := by
  classical
  have dup (z : Z) := Fintype.exists_ne_map_eq_of_card_lt (fun x ↦ color x z) more
  choose x y hxy hcol using dup
  let code : Z → X × X × C := fun z ↦ (x z, y z, color (x z) z)
  have inj : Function.Injective code := by
    intro z u e
    obtain ⟨ex, ey, ec⟩ : x z = x u ∧ y z = y u ∧ color (x z) z = color (x u) u := by
      simpa only [code, Prod.mk.injEq] using e
    apply rect (x z) (y z) z u (hxy z) (hcol z)
    · rw [ex, ey]; exact hcol u
    · rw [← ex] at ec; exact ec
  simpa only [Fintype.card_prod] using Fintype.card_le_of_injective code inj

#print axioms corners
#print axioms separate
#print axioms count

end NormRectangle
