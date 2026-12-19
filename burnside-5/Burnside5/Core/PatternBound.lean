-- Burnside5/Core/PatternBound.lean
import Burnside5.Core.Basepoint
import Burnside5.Core.SmallClasses
import Burnside5.Core.UniversalColoring

namespace Burnside5

namespace Burnside.Fibers
open Subgroup Residual
variable {G : Type} [Group G] {E : Set G} {r d : ℕ}

/-- A quantitative obstruction to a small universal pattern, for every
lower bound d on the number of internal normal generators. -/
theorem pattern_bound (e : ∀ p ∈ E, ∀ q ∈ E, p⁻¹*q ∈ K G) (fe : E.Finite)
    (hr : 0 < r) (win : ∀ c : G → Fin r, ∃ i, normalClosure (pairs E c i) = ⊤)
    (nt : K G ≠ ⊥)
    (weight : ∀ t : Finset (K G), normalClosure (t : Set (K G)) = ⊤ → d ≤ t.card) :
    r * d + 1 ≤ E.ncard := by
  by_contra! h
  obtain ⟨c,hc⟩ := small_classes fe hr (d := d) (by omega)
  obtain ⟨i,hi⟩ := win c
  obtain ⟨s,eq,le⟩ := hc i
  obtain ⟨t,gen,lt⟩ := basepoint e hi s eq nt
  exact (weight t gen).not_gt (lt.trans_le le)

theorem finite_of_small_pattern [(K G).FiniteIndex]
    (e : ∀ p ∈ E, ∀ q ∈ E, p⁻¹*q ∈ K G) (fe : E.Finite)
    (hr : 0 < r) (win : ∀ c : G → Fin r, ∃ i, normalClosure (pairs E c i) = ⊤)
    (small : E.ncard ≤ r) : Finite G := by
  apply finite_iff_K_eq_bot.mpr
  by_contra nt
  have lower (t : Finset (K G)) (gen : normalClosure (t : Set (K G)) = ⊤) : 1 ≤ t.card := by
    have : Nontrivial (K G) := (K G).nontrivial_iff_ne_bot.mpr nt
    apply Finset.card_pos.mpr
    by_contra no
    rw [Finset.not_nonempty_iff_eq_empty.mp no,Finset.coe_empty,normalClosure_empty] at gen
    exact bot_ne_top gen
  have := pattern_bound e fe hr win nt lower
  omega

end Burnside.Fibers

end Burnside5
