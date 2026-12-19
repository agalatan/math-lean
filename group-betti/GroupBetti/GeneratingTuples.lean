-- group-betti/GroupBetti/GeneratingTuples.lean
import GroupBetti.DictionaryEstimates
import Mathlib.GroupTheory.Rank

/-! # Generating tuples at the full cohomological exponent
The number of markers is the minimum generator rank of the original
group. These results hold for every positive generating alphabet, at
p = 1 away from virtually cyclic groups, and for all 1 < p < ∞.
-/
noncomputable section
namespace GroupBetti.MW
open Real Overlap FC Finset Filter Marking
open scoped ENNReal Classical

variable {G Ω : Type*} [Group G] [Fintype Ω] {μ : Law Ω} {step : Ω → G}
  {p : ℝ≥0∞} {θ : ℝ} {q : ℕ}

theorem LpConclusion.marking (h : LpConclusion μ step θ) (ht : 0 < θ) :
    Infinite (Q G) ∧ Supply μ (proj G ∘ step) θ := by
  obtain ⟨X,hX⟩ := h.finite_avoid ht (Fin 1) {1} 1
  have hn : X 0 ≠ 1 := by
    simpa [Girth.eval] using (hX.ordinary (by simp))
      [(0,true)] (by simp) (by simp) (by simp)
  have hi : Infinite (Q G) := by
    apply not_finite_iff_infinite.mp
    intro hf
    exact h.2.1 _ hn (Set.toFinite _)
  obtain ⟨_,_,_,_,_,_,_,hr⟩ := h
  exact ⟨hi,supply_of_polynomial hr ht⟩

theorem rank_tuple (G : Type*) [Group G] [Group.FG G] :
    ∃ s : Fin (Group.rank G) → G, Subgroup.closure (Set.range s) = ⊤ := by
  obtain ⟨S,hS,hg⟩ := Group.rank_spec G
  let e : Fin (Group.rank G) ≃ S := (Fintype.equivFinOfCardEq (by simpa using hS)).symm
  have he : Set.range (fun i => (e i).val) = (S : Set G) := by
    ext x
    exact ⟨by rintro ⟨i,rfl⟩; exact (e i).property,
      fun hx => ⟨e.symm ⟨x,hx⟩,by simp⟩⟩
  exact ⟨_,he.symm ▸ hg⟩

variable [Group.FG G] [DecidableEq G] [Fact (1 ≤ p)]

/-- The triangular construction itself, with one common choice of the
minimal generating markers for all times. -/
theorem fixed_size_girth (hp : 1 ≤ p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hg : Generates μ step) (hw : ∀ i, 0 < μ.w i)
    (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G) :
    let a := theta G
    ∃ (L : G → ℕ) (s : Fin (Group.rank G) → G) (B : ℕ) (α b c : ℝ),
      (∀ g n, L g ≤ n ↔ g ∈ wordBall step n) ∧ Subgroup.closure (Set.range s) = ⊤ ∧
      0 < α ∧ 0 < b ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ((μ.iid (Fin n)).iid (Fin (extra α a n + 1))).pr (fun ω =>
      ¬Good L (B*n) (exp (b*(n:ℝ)^a))
        (Girth.Triangle.chain s (fun i => walk step (ω i) n) 2)) ≤ exp (-(c*(n:ℝ)^a)) := by
  obtain ⟨L,_,hl,hst,_,hm⟩ := actual_metric hg hw
  obtain ⟨hi,h⟩ := (quantitative hp hne hg hw hn).marking (theta_pos G)
  obtain ⟨s,hs⟩ := rank_tuple G
  obtain ⟨t,ht,ht1,hti⟩ := Girth.choose_generators (proj G) onto s hs
  obtain ⟨B,α,hα,b,hb,c,hc,he⟩ := chain_rate (proj G) h (theta_pos G) hl hst t ht ht1 hti
  exact ⟨L,t,B,α,b,c,hm,ht,hα,hb,hc,he⟩

end GroupBetti.MW
