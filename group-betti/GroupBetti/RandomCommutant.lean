-- group-betti/GroupBetti/RandomCommutant.lean
import GroupBetti.RandomISR

/-! # Returns of group unitaries and the relative commutant

For each group unitary in a sample algebra we obtain conjugates in that
algebra with all prescribed finite alternating tests. Conjugation by
these returning elements moves every nontrivial Fourier index to infinity.
-/
noncomputable section
namespace GroupBetti.MW.VN
open Filter MeasureTheory Fourier
open scoped ENNReal Classical Topology lp

variable {G Ω : Type*} [Group G] [MeasurableSpace Ω] {P : Measure Ω}
    {K : Subgroup G} (B : RandomVN G P K)

/-- Membership of an individual group unitary is a measurable event. -/
theorem RandomVN.unitary_event (h : G) : MeasurableSet {ω | lhs h ∈ B.N ω} := by
  obtain ⟨k,hk⟩ := exists_nat_ge ‖lhs h‖
  let U (n : ℕ) := Metric.ball (e h) (1/((n:ℝ)+1))
  have he : {ω | lhs h ∈ B.N ω} =
      ⋂ n : ℕ, {ω | ∃ a ∈ B.N ω, ‖a‖ ≤ k ∧ vec a ∈ U n} := by
    ext ω
    rw [Set.mem_iInter]
    constructor
    · intro hm n
      exact ⟨_,hm,hk,by rw [vec_lhs]; exact Metric.mem_ball_self (by positivity)⟩
    · intro hm
      have hs : Standard (B.N ω) := fun a ha => standard_groupVN ⊤ a (B.sub ω ha)
      apply (lhs_mem_iff hs _).mpr
      change e h ∈ closure (columns (B.N ω) : Set (V G))
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨n,hn⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε).exists
      obtain ⟨a,ha,_,hd⟩ := hm n
      exact ⟨vec a,mem_columns_iff.mpr ⟨a,ha,rfl⟩,by
        rw [dist_comm]; exact lt_trans (Metric.mem_ball.mp hd) hn⟩
  rw [he]
  exact MeasurableSet.iInter fun n => B.hits k (U n) Metric.isOpen_ball

variable [Countable G] [IsProbabilityMeasure P] [K.Normal]

/-- Every group unitary in the sample has returning conjugates with
the alternating word property, simultaneously on a single conull set. -/
theorem RandomVN.alternating_returns (hk : K ≠ ⊥)
    (hicc : ∀ g : G, g ≠ 1 → (FC.orbit g).Infinite)
    (ha : ∀ (I : Type) [Fintype I] (A : Finset G) (M : ℕ), ∃ X : I → G, Avoid X A M) :
    ∀ᵐ ω ∂P, ∀ h : G, lhs h ∈ B.N ω → ∃ u : ℕ → G, Alternates u ∧
      (∀ n, u n ∈ K) ∧ ∀ᶠ n in atTop, lhs (Fourier.conj (u n) h) ∈ B.N ω := by
  obtain ⟨Y,hy,hY⟩ := exists_sparse hk hicc ha
  let Z : ∀ n, Idx n → K := fun n i => ⟨Y n i,hY n i⟩
  apply ae_all_iff.mpr
  intro h
  filter_upwards [B.returns Z (B.unitary_event h)] with ω hr hh
  have he := hr hh
  let i (n : ℕ) : Ed n := if e : ∃ j : Ed n, lhs h ∈ B.N (B.T (diffAt Z n j)⁻¹ ω)
    then e.choose else Classical.choice (ed_nonempty n)
  refine ⟨fun n => diffAt Y n (i n),(hy.1 i).1,fun n => (diffAt Z n (i n)).property,?_⟩
  filter_upwards [he] with n hh'
  have hm : lhs h ∈ B.N (B.T (diffAt Z n (i n))⁻¹ ω) := by
    change ∃ j : Ed n, lhs h ∈ B.N (B.T (diffAt Z n j)⁻¹ ω) at hh'
    rw [show i n = hh'.choose from dite_eq_left hh']
    exact hh'.choose_spec
  have hc := B.equiv (diffAt Z n (i n)) _ _ hm
  rw [← B.mul,mul_inv_cancel,B.one,translate,lhs_mul,lhs_mul] at hc
  exact hc

omit [Countable G] in
private theorem escape_conjugates {u : ℕ → G} (hu : Alternates u)
    {h x : G} (hh : h ≠ 1) (hx : x ≠ 1) :
    Tendsto (fun n => Fourier.conj (Fourier.conj (u n) h) x) atTop cofinite := by
  intro S hS
  have hf : Sᶜ.Finite := hS
  have he : ∀ᶠ n in atTop, ∀ z ∈ hf.toFinset, Fourier.conj (Fourier.conj (u n) h) x ≠ z := by
    refine (Finset.eventually_all _).mpr ?_
    intro z _
    filter_upwards [hu h [(x,h⁻¹)] z⁻¹ hh (by simp [hh,hx])] with n hn eq
    apply hn
    rw [← eq]
    simp [Fourier.conj,mul_assoc]
  change ∀ᶠ n in atTop, Fourier.conj (Fourier.conj (u n) h) x ∈ S
  filter_upwards [he] with n hn
  by_contra hn'
  exact hn _ (hf.mem_toFinset.mpr hn') rfl

/-- In a nonscalar sample the relative commutant inside L(G) is scalar. -/
theorem RandomVN.relative_commutant (hk : K ≠ ⊥)
    (hicc : ∀ g : G, g ≠ 1 → (FC.orbit g).Infinite)
    (ha : ∀ (I : Type) [Fintype I] (A : Finset G) (M : ℕ), ∃ X : I → G, Avoid X A M) :
    ∀ᵐ ω ∂P, B.N ω ≠ groupVN (⊥ : Subgroup G) →
      ∀ a ∈ groupVN (⊤ : Subgroup G), a ∈ (B.N ω).commutant → a ∈ groupVN (⊥ : Subgroup G) := by
  filter_upwards [B.rigidity hk hicc ha,B.alternating_returns hk hicc ha] with ω hr he
  intro hn a ha' hc
  obtain ⟨J,hJ,_⟩ := hr
  obtain ⟨h,hh⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp
    (show J ≠ ⊥ from fun e => hn (hJ.trans (congrArg groupVN e)))
  obtain ⟨u,hu,_,hm⟩ := he h (by rw [hJ]; exact lhs_mem_groupVN h.property)
  have hs := standard_groupVN ⊤ a ha'
  refine (mem_groupVN_iff ⊥).mpr ⟨hs,?_⟩
  intro x hx
  change x = 1
  by_contra hne
  let d (n : ℕ) := Fourier.conj (u n) h.val
  have ht := escape_conjugates hu (show h.val ≠ 1 from fun eq => hh (Subtype.ext eq)) hne
  have hsumm : Summable (fun z => ‖vec a z‖^2) :=
    summable_of_sum_le (fun z => sq_nonneg _) (energy (vec a))
  have hlim := hsumm.tendsto_cofinite_zero.comp ht
  have heq : ∀ᶠ n in atTop, ‖vec a (Fourier.conj (d n) x)‖^2 = ‖vec a x‖^2 := by
    filter_upwards [hm] with n hm'
    have hcomm : lhs (d n) * a = a * lhs (d n) :=
      VonNeumannAlgebra.mem_commutant_iff.mp hc _ hm'
    have hfix : translate (d n) a = a := by
      rw [translate,hcomm,mul_assoc,lhs_mul,mul_inv_cancel,lhs_one,mul_one]
    have eq := hs.translate_apply (d n) (Fourier.conj (d n) x)
    rw [hfix] at eq
    rw [eq]
    simp [Fourier.conj,mul_assoc]
  have hz : ‖vec a x‖^2 = 0 := tendsto_nhds_unique tendsto_const_nhds (hlim.congr' heq)
  exact hx (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))

end GroupBetti.MW.VN
