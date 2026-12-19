-- Burnside5/Core/LogCriterion.lean
import Burnside5.Core.TruncLog
import Burnside5.Core.Short
import Mathlib.GroupTheory.Nilpotent

namespace Burnside5

/-!
Applying the product-to-sum identity to the literal 50-letter word.
Mathlib indexes the lower central series starting with the group at 0.
-/
namespace Burnside.TruncLog.Model
open scoped commutatorElement
variable {G R : Type*} [Group G] [Ring R] (m : Model G R)

/-- Congruence subgroup for the filtered representation. -/
def level (i : ℕ) : Subgroup G where
  carrier := {g | m.p g ∈ m.D i}
  one_mem' := by change m.p 1 ∈ m.D i; simp
  mul_mem' := by
    intro g h hg hh
    change m.p g ∈ m.D i at hg
    change m.p h ∈ m.D i at hh
    change m.p (g*h) ∈ m.D i
    rw [m.p_mul]
    exact (m.D i).add_mem ((m.D i).add_mem hg hh) (m.down (by omega : i ≤ i+i) (m.mul hg hh))
  inv_mem' := by
    intro g hg
    change m.p g ∈ m.D i at hg
    have hu : m.ρ g⁻¹ * m.p g = -m.p g⁻¹ := by
      unfold p
      rw [mul_sub, ← map_mul, inv_mul_cancel, map_one, mul_one, neg_sub]
    have hx := m.rep_mem g⁻¹ _ hg
    rw [hu] at hx
    exact (m.D i).neg_mem_iff.mp hx

theorem lower (n : ℕ) : (⊤ : Subgroup G).lowerCentralSeries n ≤ m.level (n+1) := by
  induction n with
  | zero => intro g _; exact m.aug g
  | succ n ih =>
    rw [Subgroup.lowerCentralSeries_succ]
    apply Subgroup.commutator_le.mpr
    intro g hg h _
    have ht : m.p g⁻¹ ∈ m.D (n+1) := (m.level (n+1)).inv_mem (ih hg)
    have hu : m.p h⁻¹ ∈ m.D 1 := m.aug h⁻¹
    rw [show ⁅g,h⁆ = cm g⁻¹ h⁻¹ by rw [commutatorElement_def]; unfold cm cj; group]
    exact m.comm_order ht hu

theorem conjugate_order {g : G} (h : G) {n : ℕ} (hg : m.p g ∈ m.D n) :
    m.p (cj g h) ∈ m.D n := by
  have hd := m.down (by omega : n ≤ n+1)
    (m.action_order hg (show m.p h ∈ m.D 1 from m.aug h))
  simpa only [sub_add_cancel] using (m.D n).add_mem hd hg

theorem engel_order (x y : G) (n : ℕ) : m.p (Engel.seq y x n) ∈ m.D (n+1) := by
  induction n with
  | zero => exact m.aug y
  | succ n ih => exact m.comm_order ih (m.aug x)

theorem word_order (x y : G) : m.p (Short.word x y) ∈ m.D 9 := by
  have hx := m.comm_order (m.engel_order x y 3) (m.engel_order x y 4)
  rw [Short.expansion] at hx
  have ht := m.conjugate_order ((x^3)⁻¹) hx
  rw [show cj (cj (Short.word x y) (x^3)) ((x^3)⁻¹) = Short.word x y by
    unfold cj
    group] at ht
  exact ht

theorem congruence {n : ℕ} (cut : ∀ a ∈ m.D (n+1), a = 0)
    {g h : G} (he : g * h⁻¹ ∈ (⊤ : Subgroup G).lowerCentralSeries n) :
    m.ρ g = m.ρ h := by
  have hg : m.p (g * h⁻¹) ∈ m.D (n+1) := m.lower n he
  have ht : m.ρ (g * h⁻¹) = 1 := sub_eq_zero.mp (cut _ hg)
  calc
    m.ρ g = m.ρ (g * h⁻¹) * m.ρ h := by rw [← map_mul, mul_assoc, inv_mul_cancel, mul_one]
    _ = _ := by rw [ht, one_mul]

theorem shortCriterion {n : ℕ} (cut : ∀ a ∈ m.D (n+1), a = 0)
    {l : List G} {x y : G}
    (he : fifths l * (Short.word x y)⁻¹ ∈ (⊤ : Subgroup G).lowerCentralSeries n) :
    m.sumLog (adjusted l) = m.p (Short.word x y) :=
  m.target (m.word_order x y) (m.congruence cut he)

theorem classFourteen {l : List G} {x y : G}
    (he : fifths l * (Short.word x y)⁻¹ ∈ (⊤ : Subgroup G).lowerCentralSeries 14) :
    m.sumLog (adjusted l) = m.p (Short.word x y) :=
  m.shortCriterion (fun _ h => m.cutoff h) he

end Burnside.TruncLog.Model

end Burnside5
