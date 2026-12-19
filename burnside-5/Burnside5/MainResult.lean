-- burnside-5/Burnside5/MainResult.lean
import Burnside5.Statement
import Burnside5.Directions.TheoremOne
import Burnside5.Pentagon.FinitePeriod
import Burnside5.Pentagon.RootInvariant
import Burnside5.Pentagon.ShortLift
import Burnside5.Core.Backwards
import Burnside5.Core.BackwardsFour
import Burnside5.Core.BackwardsNorm
import Burnside5.Pentagon.TwistCycles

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

theorem finite_period {G : Type} [Group G] (h : ∀ a : G, a ^ 5 = 1)
    (p : G × G) (hp : p.2 ≠ 1) (hf : Finite (Subgroup.closure ({p.1,p.2} : Set G))) :
    Function.minimalPeriod step p = 20 :=
  Pentagon.Period.period_of_finite_pair h p hp hf

theorem hundred_implies_infinite {G : Type} [Group G] (h : ∀ a : G, a ^ 5 = 1)
    (p : G × G) (he : Function.minimalPeriod step p = 100) : ¬ Finiteness :=
  Pentagon.Period.infinite_of_hundred h p he

theorem infinite_iff_reverse :
    ¬ Finiteness ↔ ∃ (H : Type) (_ : Group H), (∀ a : H, a ^ 5 = 1) ∧ IsSimpleGroup H ∧
      ∃ u : ℕ → H, Burnside.Backwards.Chain u ∧ u 0 ≠ 1 ∧
        Subgroup.closure (Set.range u) = ⊤ :=
  Burnside.Backwards.simple_criterion

end Burnside5
