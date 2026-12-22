-- codex-8e3d, #543
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Group

/-! Local algebra for S101. The finite-partner theorems are hypotheses. -/
namespace EdgePartners

variable {G : Type*} [Group G]

def cj (a b : G) : G := b⁻¹ * a * b
def shift (Y u t : G) : G := Y⁻¹ * (u * t)^2

/-- Write u=a^i and v=a^k. -/
theorem forward (Y u v t : G) (h : Commute u v) :
    (shift Y u t)⁻¹ * shift Y (u*v) t =
      cj (cj (cj v t) t * cj v t) (cj u t) := by
  simp only [shift, cj, pow_two]
  group
  rw [mul_assoc _ u v, h.eq, ← mul_assoc _ v u]

theorem backward (Y u v t : G) (h : Commute u v) :
    shift Y (u*v) t * (shift Y u t)⁻¹ =
      cj (cj (v * cj v t⁻¹) u⁻¹) Y := by
  simp only [shift, cj, pow_two, inv_inv]
  group
  rw [mul_assoc _ u v, h.eq, ← mul_assoc _ v u]
  group

theorem reverseMark (a b t : G) (ht : t = cj a b) :
    cj (cj a t)⁻¹ (t⁻¹ * b) = t⁻¹ ∧ cj (cj a t)⁻¹ t⁻¹ = a⁻¹ := by
  subst t
  constructor <;> unfold cj <;> group

theorem shear (a t : G) (i : ℕ) :
    cj a (a^i * t) = cj a t ∧ (a^i * t)⁻¹ = ((cj a t)⁻¹)^i * t⁻¹ := by
  have p : ((cj a t)⁻¹)^i = t⁻¹ * (a⁻¹)^i * t := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, ih, cj, pow_succ]; group
  rw [p]
  constructor <;> simp only [cj, mul_inv_rev] <;> group

def eng (c : G) : ℕ → G → G
  | 0, h => h
  | n+1, h => eng c n (h⁻¹ * cj h c)

/-- If c normalizes a subgroup, it contains the whole Engel sequence
starting from any of its elements. -/
theorem inside (D : Subgroup G) (c : G) (dc : ∀ x ∈ D, cj x c ∈ D)
    (n : ℕ) (h : G) (hd : h ∈ D) : eng c n h ∈ D := by
  induction n generalizing h with
  | zero => exact hd
  | succ n ih => exact ih _ (D.mul_mem (D.inv_mem hd) (dc h hd))

/-- U is the first residual, D the centralizer of the shifted residual.
A single sufficiently deep Engel term suffices. -/
theorem bridge (U D : Subgroup G) (c t h : G) (n : ℕ)
    (hd : h ∈ D) (deep : eng c n h ∈ U)
    (uc : ∀ x ∈ U, cj x c ∈ U) (dc : ∀ x ∈ D, cj x c ∈ D)
    (cent : ∀ x ∈ D, ∀ y ∈ U, Commute x (cj y t))
    (partner : G → G → Prop)
    (shifts : ∀ W : Subgroup G, (∀ x ∈ W, ∀ y ∈ W, Commute x (cj y t)) →
      ∀ x ∈ W, ∀ y ∈ W, partner x y)
    (adj : ∀ x, partner x (cj x c) → partner x c)
    (step : ∀ x, partner (x⁻¹ * cj x c) c → partner x c) :
    partner h c := by
  have down : ∀ m x, partner (eng c m x) c → partner x c := by
    intro m
    induction m with
    | zero => exact fun _ e => e
    | succ m ih => exact fun x e => step x (ih _ e)
  have e := inside D c dc n h hd
  apply down n h
  apply adj
  exact shifts (D ⊓ U) (fun x hx y hy => cent x hx.1 y hy.2)
    _ ⟨e, deep⟩ _ ⟨dc _ e, uc _ deep⟩

#print axioms forward
#print axioms backward
#print axioms reverseMark
#print axioms shear
#print axioms inside
#print axioms bridge

end EdgePartners
