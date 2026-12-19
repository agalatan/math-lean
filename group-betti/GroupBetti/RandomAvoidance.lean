-- group-betti/GroupBetti/RandomAvoidance.lean
import GroupBetti.Dictionary
import GroupBetti.OverlapTuple

/-! # The finite probability inequality for arbitrary mixed equations -/
noncomputable section
namespace GroupBetti.MW
open Finset Overlap
open scoped Classical
variable {G Ω : Type*} [Group G] [Fintype Ω] {μ : Law Ω}
    {P : Ω → ℕ → G} {A S : Finset G} {n M T t q : ℕ} {len : G → ℕ}
    {f : G → ℝ} {y : G} {ε L r v : ℝ}

/-- The probability of failure of *simultaneous* word avoidance. -/
def risk (μ : Law Ω) (X : Ω → G) (I : Type*) [Fintype I] [DecidableEq I]
    (A : Finset G) (M : ℕ) :=
  (μ.iid I).pr (fun ω => ¬Avoid (fun i => X (ω i)) A M)

theorem risk_bound (h : Control f len q L) (he : 0 < ε)
    (hl : Length len) (ha : ∀ a ∈ A, len a ≤ T) (hs : ∀ a ∈ S, len a ≤ 1)
    (ht : 1 ≤ t) (htn : t ≤ n)
    (hp : ∀ ω, P ω 0 = 1) (hm : ∀ ω j, j < n → (P ω j)⁻¹ * P ω (j+1) ∈ S)
    (hh : AtomBounds μ P len n t (radius n M T) r)
    (hv : μ.pr (fun ω => ¬ 2 * (2 * (4 * t + 1)) <
        (level f P y n (threshold n M ε) ω).card) ≤ v)
    (I : Type*) [Fintype I] [DecidableEq I] :
    risk μ (fun ω => P ω n) I A M ≤
      cost (Fintype.card I) n A.card (labelBudget S.card A.card
        (cap L ε (1+T+radius n M T) q)) * r + Fintype.card I * v := by
  obtain ⟨D,E,J,hD,hE⟩ := h.labels he y (radius n M T) hl ha hs
  let V (ω : Ω) := ¬ 2 * (2 * (4 * t + 1)) < (level f P y n (threshold n M ε) ω).card
  let U (ω : I → Ω) := ∃ i, V (ω i)
  have hu : (μ.iid I).pr U ≤ Fintype.card I * v := by
    rw [← card_univ]
    apply Law.cover _ _ (fun i ω => V (ω i))
    · rintro ω ⟨i,hi⟩; exact ⟨i,mem_univ _,hi⟩
    · intro i _
      rw [μ.marginal i V]; exact hv
  have H := hh.tuple ht htn hp I y A E
  refine le_trans ?_ (((μ.iid I).union _ U).trans ((add_le_add H hu).trans ?_))
  · apply Law.mono
    intro ω hbad
    by_contra! hgood
    obtain ⟨hgood,hvis⟩ := hgood
    apply hbad
    exact hD.avoid (P := fun i => P (ω i)) hl ha hs he.le ht
      (fun i => hp _) (fun i => hm _) hgood.endpts
      (fun i => by by_contra hn; exact hvis ⟨i,hn⟩) hgood.fixed hgood.off hgood.self
  · have := hh.nonneg
    unfold cost
    gcongr

theorem risk_lt_one {X : Ω → G} {I : Type*} [Fintype I] [DecidableEq I]
    (hh : risk μ X I A M < 1) : ∃ ω : I → Ω, Avoid (fun i => X (ω i)) A M := by
  by_contra! he
  simp [risk, Law.pr, he, Law.total] at hh

end GroupBetti.MW
