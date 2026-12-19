-- burnside-5/Burnside5/MainResult.lean
import Burnside5.Statement
import Burnside5.Directions.TheoremOne
import Burnside5.Pentagon.Cycles

/-! The exact reductions and a separate dynamical consequence. -/
namespace Burnside5

theorem finite_iff_exact : Finiteness ↔ ExactProduct :=
  Burnside.FreeBridge.finite_iff_list

theorem finite_iff_five_directions :
    Finiteness ↔ ∃ roots : List F, factors roots = target ∧
      5 ≤ (Burnside.Directions.occupied (roots.map Burnside.Directions.project)).length := by
  rw [finite_iff_exact]
  constructor
  · rintro ⟨l, h⟩
    exact ⟨l, h, Burnside.Directions.exact_product l h⟩
  · rintro ⟨l, h, _⟩
    exact ⟨l, h⟩

theorem engel_eq {G : Type*} [Group G] (x y : G) (n : ℕ) :
    engel x y n = Burnside.Engel.seq x y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [engel, Burnside.Engel.seq, ih]
    rfl

theorem pair_criterion {G : Type} [Group G] (h : ∀ a : G, a ^ 5 = 1) (x y : G) :
    Finite (Subgroup.closure ({x,y} : Set G)) ↔ engel x y 6 = 1 := by
  rw [engel_eq]
  exact Burnside.Engel.pair_iff_six h x y

theorem periods {G : Type*} [Group G] (h : ∀ a : G, a ^ 5 = 1)
    (p : G × G) (hp : p.2 ≠ 1) :
    Function.minimalPeriod step p = 20 ∨ Function.minimalPeriod step p = 100 :=
  Pentagon.Period.cycles h p hp

end Burnside5
