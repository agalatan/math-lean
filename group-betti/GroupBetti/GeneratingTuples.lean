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


/-- Proposition 11 with explicit ranks, for the radius in the walk alphabet.
The second assertion simultaneously covers every real desired power b
and every integer m+1 strictly greater than it. -/
theorem growing_girth (hp : 1 ≤ p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hg : Generates μ step) (hw : ∀ i, 0 < μ.w i)
    (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G) :
    let l := Group.rank G
    let a := theta G
    ∃ L : G → ℕ, (∀ g n, L g ≤ n ↔ g ∈ wordBall step n) ∧
      (∃ (B : ℕ) (d b : ℝ), 0 < d ∧ 0 < b ∧ ∀ᶠ n : ℕ in atTop,
        ∃ (m : ℕ) (t : Fin (m+1) ⊕ Fin l → G),
          ((m+1+l:ℕ):ℝ) ≤ d*(n:ℝ)^a ∧ Good L (B*n) (exp (b*(n:ℝ)^a)) t) ∧
      (∀ (m : ℕ) (b : ℝ), 0 < b → b < (m:ℝ)+1 → ∀ᶠ R : ℕ in atTop,
        ∃ t : Fin (m+1) ⊕ Fin l → G, Good L R ((R:ℝ)^b) t) := by
  obtain ⟨L,_,hl,hst,_,hm⟩ := actual_metric hg hw
  obtain ⟨hi,h⟩ := (quantitative hp hne hg hw hn).marking (theta_pos G)
  obtain ⟨s,hs⟩ := rank_tuple G
  exact ⟨L,hm,Marking.growing_rank (proj G) onto h (theta_pos G) hl hst s hs,
    fun m _ hb hm' => Marking.fixed_rank (proj G) onto h (theta_pos G) hl hst s hs m hb hm'⟩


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

/-- Corollary 12 at fixed q. For every large n a single endpoint Y supplies
the tuple Y^q, s₁Y, …, sₗY^l of rank l+1. -/
theorem coprime_girth (hp : 1 ≤ p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hg : Generates μ step) (hw : ∀ i, 0 < μ.w i)
    (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G)
    (hq : Group.rank G < q) (hcop : ∀ Y : G, Nat.Coprime q (orderOf Y)) :
    let a := theta G
    ∃ (L : G → ℕ) (s : Fin (Group.rank G) → G) (B : ℕ) (b c : ℝ),
      (∀ g n, L g ≤ n ↔ g ∈ wordBall step n) ∧ Subgroup.closure (Set.range s) = ⊤ ∧
      0 < b ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      (μ.iid (Fin n)).pr (fun ω => ¬Good L (B*n) (exp (b*(n:ℝ)^a))
        (Girth.shifted s (walk step ω n) q)) ≤ exp (-(c*(n:ℝ)^a)) ∧
      ∃ Y ∈ wordBall step n, Good L (B*n) (exp (b*(n:ℝ)^a)) (Girth.shifted s Y q) := by
  obtain ⟨L,_,hl,hst,_,hm⟩ := actual_metric hg hw
  obtain ⟨hi,h⟩ := (quantitative hp hne hg hw hn).marking (theta_pos G)
  obtain ⟨s,hs⟩ := rank_tuple G
  obtain ⟨t,ht,ht1,hti⟩ := Girth.choose_generators (proj G) onto s hs
  obtain ⟨B,b,hb,c,hc,he⟩ := shifted_rate (proj G) h (theta_pos G) hl hst t ht ht1 hti hq hcop
  refine ⟨L,t,B,b,c,hm,ht,hb,hc,?_⟩
  filter_upwards [he,eventually_ge_atTop (1:ℕ)] with n hr hs'
  have hn0 : (0:ℝ) < n := by exact_mod_cast hs'
  obtain ⟨ω,hω⟩ := exists_good hr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))
  exact ⟨hr,_,(hm _ n).mp (walk_length hl hst ω n),hω⟩


/-- With finitely many prime divisors among element orders, the coprime
prime q can be chosen beyond any prescribed cutoff. -/
theorem finite_primes_girth (hp : 1 ≤ p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hg : Generates μ step) (hw : ∀ i, 0 < μ.w i)
    (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G)
    (hpr : {p : ℕ | Nat.Prime p ∧ ∃ x : G, p ∣ orderOf x}.Finite) (N : ℕ) :
    let a := theta G
    ∃ (L : G → ℕ) (s : Fin (Group.rank G) → G) (q B : ℕ) (b c : ℝ),
      (∀ g n, L g ≤ n ↔ g ∈ wordBall step n) ∧ Subgroup.closure (Set.range s) = ⊤ ∧
      Group.rank G < q ∧ N < q ∧ Nat.Prime q ∧ (∀ Y : G, Nat.Coprime q (orderOf Y)) ∧
      0 < b ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      (μ.iid (Fin n)).pr (fun ω => ¬Good L (B*n) (exp (b*(n:ℝ)^a))
        (Girth.shifted s (walk step ω n) q)) ≤ exp (-(c*(n:ℝ)^a)) ∧
      ∃ Y ∈ wordBall step n, Good L (B*n) (exp (b*(n:ℝ)^a)) (Girth.shifted s Y q) := by
  obtain ⟨q,hq,hprime⟩ :=
    Nat.exists_infinite_primes (N + Group.rank G + hpr.toFinset.sup id + 1)
  have hc (Y : G) : Nat.Coprime q (orderOf Y) := by
    refine hprime.coprime_iff_not_dvd.mpr ?_
    intro hqY
    have hu : q ∈ hpr.toFinset := hpr.mem_toFinset.mpr ⟨hprime,Y,hqY⟩
    have hv : q ≤ hpr.toFinset.sup id := Finset.le_sup (f:=id) hu
    omega
  obtain ⟨L,t,B,b,c,hL,ht,hb,hc',h⟩ :=
    coprime_girth hp hne hg hw hn (by omega : Group.rank G < q) hc
  exact ⟨L,t,q,B,b,c,hL,ht,by omega,by omega,hprime,hc,hb,hc',h⟩

end GroupBetti.MW
