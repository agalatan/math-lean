-- group-betti/GroupBetti/Applications.lean
import GroupBetti.BetaIff
import GroupBetti.WordAtomsBeta
import GroupBetti.AllTimesExponential
import GroupBetti.Persistence
import GroupBetti.Existence

/-! # Bounded exponent versus unbounded 5-power orders -/
noncomputable section
namespace GroupBetti.MW
open Burnside Finset Overlap Filter Real BP
open scoped ENNReal Classical
variable {G : Type*} [Group G] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Includes the endpoint p = 1. No cardinality or generation restriction. -/
theorem bounded_exponent_zero (hp : 1 ≤ p.toReal) {m : ℕ} (hm : 0 < m)
    (hexp : ∀ g : G, g ^ m = 1) : Subsingleton (ReducedLp G p) := by
  rcases hp.eq_or_lt with he|hlt
  · have hpt : p ≠ ⊤ := by rintro rfl; simp at he
    have h1 : p = 1 :=
      (ENNReal.toReal_eq_toReal_iff' hpt ENNReal.one_ne_top).mp (by simpa using he.symm)
    subst p
    exact torsion_one_zero (fun g => isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,hexp g⟩)
  exact vanishing_of_exponent_gt_one hlt hm hexp

/-- At the Hilbert exponent the vanishing theorem also kills the harmonic trace. -/
theorem betaOne_zero [Group.FG G] {m : ℕ} (hm : 0 < m)
    (hexp : ∀ g : G, g ^ m = 1) : betaOne G = 0 :=
  betaOne_eq_zero_iff.mpr (bounded_exponent_zero (p := 2) (by norm_num) hm hexp)

/-- The same group and pair work for every finitely supported generating walk. -/
theorem unbounded_five :
    ∃ (G : Type) (_ : Group G) (_ : Group.FG G),
      Group.ResiduallyFinite G ∧ IsPGroup 5 G ∧
      (∀ m : ℕ, 0 < m → ∃ g : G, g ^ m ≠ 1) ∧
      0 < betaOne G ∧ BadRegular G ∧ ¬ BPzero G ∧
      ∃ a b : G, Subgroup.closure ({a,b} : Set G) = ⊤ ∧
        (19:ℝ) / 10 ≤ dim (liftPair (Z a b)) ∧
        ∀ (Ω : Type*) [Fintype Ω] (μ : Law Ω) (step : Ω → G),
          Generates μ step → (∀ i, 0 < μ.w i) →
          ∃ (L : G → ℕ) (B : ℕ) (d c : ℝ), Positive.WordMetric μ step L ∧ 0 < d ∧ 0 < c ∧
            ∀ᶠ n : ℕ in atTop,
            (μ.iid (Fin n)).pr (fun ω => ¬Marking.Good L (B*n) (exp (d*n))
              (Girth.triple a b (walk step ω n))) ≤ exp (-(c*n)) := by
  obtain ⟨G,inst,hfg,hr,ht,⟨a,b,hab,hd⟩,hp,hb,hbp⟩ :=
    LO.torsion_counterexample (l := 5) (by decide)
  refine ⟨G,inst,hfg,hr,ht,?_,hp,hb,hbp,a,b,hab,?_,?_⟩
  · intro m hm
    by_contra! h
    exact hp.ne' (betaOne_zero hm h)
  · norm_num at hd
    linarith
  · intro Ω _ μ step hg hw
    exact Positive.torsion5 hp hg hw a b hab ht
end GroupBetti.MW
