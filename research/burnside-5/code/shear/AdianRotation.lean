-- codex-8e3d, #600
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Basic.Finite.Defs
import Mathlib.Tactic.Group

/-! Local proof of the short pair criterion with adjacency as an explicit
argument. The instantiated adjacency theorem is in Burnside5.Core.Single. -/
namespace AdianRotation

open Subgroup

variable {G : Type*} [Group G]

def cj (a b : G) := b⁻¹ * a * b
def pair (a b : G) : Prop := Finite (closure ({a,b} : Set G))

theorem swap (a b : G) : pair a b ↔ pair b a := by
  unfold pair
  rw [Set.pair_comm]

theorem change (a b c : G) (f : ∀ H : Subgroup G, a ∈ H → (b ∈ H ↔ c ∈ H)) :
    pair a b ↔ pair a c := by
  unfold pair
  have e : closure ({a,b} : Set G) = closure ({a,c} : Set G) := by
    apply le_antisymm
    · apply (closure_le _).mpr
      exact Set.pair_subset_iff.mpr ⟨subset_closure (by simp),
        (f _ (subset_closure (by simp))).mpr (subset_closure (by simp))⟩
    · apply (closure_le _).mpr
      exact Set.pair_subset_iff.mpr ⟨subset_closure (by simp),
        (f _ (subset_closure (by simp))).mp (subset_closure (by simp))⟩
  rw [e]

def step (x y : G) := x⁻¹ * y * x * y⁻¹
def short (x y : G) := x⁻¹ * y * x * y * x⁻¹ * y⁻¹ * x * y⁻¹
def long (x y : G) := y * x⁻¹ * y⁻¹ * x * y * x⁻¹ * y * x * y⁻¹ * y⁻¹

theorem words (x y : G) :
    short x y = step x y * (cj (step x y) y⁻¹)⁻¹ ∧
    long x y = (cj (short x y) (step x y))⁻¹ := by
  unfold short long step cj
  constructor <;> group

theorem criterion (adj : ∀ a b : G, pair a (cj a b) ↔ pair a b) (x y : G) :
    pair (short x y) (long x y) ↔ pair x y := by
  let t := step x y
  let w := short x y
  calc
    _ ↔ pair w (cj w t) := by
      apply change
      intro H _
      rw [(words x y).2, H.inv_mem_iff]
    _ ↔ pair w t := adj _ _
    _ ↔ pair t w := swap _ _
    _ ↔ pair t (cj t y⁻¹) := by
      apply change
      intro H ht
      change short x y ∈ H ↔ _
      rw [(words x y).1, H.mul_mem_cancel_left ht, H.inv_mem_iff]
    _ ↔ pair t y⁻¹ := adj _ _
    _ ↔ pair t y := change _ _ _ (fun H _ => H.inv_mem_iff)
    _ ↔ pair y t := swap _ _
    _ ↔ pair y (cj y x) := by
      apply change
      intro H hy
      exact H.mul_mem_cancel_right (H.inv_mem hy)
    _ ↔ pair y x := adj _ _
    _ ↔ pair x y := swap _ _

#print axioms words
#print axioms criterion

end AdianRotation
