-- group-betti/GroupBetti/RandomCommutant.lean
import GroupBetti.RandomISR

/-! # Returns of group unitaries and the relative commutant

We find conjugates within each nonscalar algebra satisfying all finite
alternating tests. For a fixed algebra a net works in any cardinality.
For random algebras we use countability and recurrence. Conjugation by
these elements moves every nontrivial Fourier index to infinity.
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

variable [K.Normal] {N : VonNeumannAlgebra (V G)}

private theorem nonscalar_unitary {J : Subgroup G} (hJ : N = groupVN J)
    (hn : N ≠ groupVN (⊥ : Subgroup G)) : ∃ h : G, h ≠ 1 ∧ lhs h ∈ N := by
  obtain ⟨h,hh⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp
    (show J ≠ ⊥ from fun e => hn (hJ.trans (congrArg groupVN e)))
  exact ⟨h,fun e => hh (Subtype.ext e),by rw [hJ]; exact lhs_mem_groupVN h.property⟩

section Random
variable [Countable G] [IsProbabilityMeasure P]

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

/-- In every nonscalar sample outside a common null set, a nonidentity
group element has returning conjugates with all alternating tests. -/
theorem RandomVN.nonscalar_returns (hk : K ≠ ⊥)
    (hicc : ∀ g : G, g ≠ 1 → (FC.orbit g).Infinite)
    (ha : ∀ (I : Type) [Fintype I] (A : Finset G) (M : ℕ), ∃ X : I → G, Avoid X A M) :
    ∀ᵐ ω ∂P, B.N ω ≠ groupVN (⊥ : Subgroup G) →
      ∃ h : G, h ≠ 1 ∧ ∃ u : ℕ → G, Alternates u ∧
        ∀ᶠ n in atTop, lhs (Fourier.conj (u n) h) ∈ B.N ω := by
  filter_upwards [B.rigidity hk hicc ha,B.alternating_returns hk hicc ha] with ω hr he
  intro hn
  obtain ⟨J,hJ,_⟩ := hr
  obtain ⟨h,hh,hm⟩ := nonscalar_unitary hJ hn
  obtain ⟨u,hu,_,hu'⟩ := he h hm
  exact ⟨h,hh,u,hu,hu'⟩

end Random

/-! A fixed algebra admits such a net in arbitrary cardinality. -/

private theorem fixed_net
    (hs : N ≤ groupVN (⊤ : Subgroup G)) (hK : Stable K N) (hk : K ≠ ⊥)
    (ha : ∀ (A : Finset G) (M : ℕ), ∃ X : Unit → G, Avoid X A M)
    (hn : N ≠ groupVN (⊥ : Subgroup G)) :
    ∃ h : G, h ≠ 1 ∧ ∃ u : Finset G × ℕ → G, Alternates u ∧
      ∀ n, lhs (Fourier.conj (u n) h) ∈ N := by
  obtain ⟨t,ht⟩ := Fourier.net (G:=G) (fun A _ M => ha A M)
  obtain ⟨J,⟨_,hJ⟩,_⟩ := rigidity hs hK hk ht
  obtain ⟨h,hh,hm⟩ := nonscalar_unitary hJ hn
  obtain ⟨k,hk'⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hk
  have hk1 : k.val ≠ 1 := fun e => hk' (Subtype.ext e)
  refine ⟨h,hh,_,ht.alternates hk1,fun n => ?_⟩
  have he := hK _ (Subgroup.Normal.conj_mem _ k.property (t n)) _ hm
  rw [translate,lhs_mul,lhs_mul] at he
  exact he

/-- Countability allows a single sequence of conjugates in a fixed algebra. -/
theorem fixed_alternating_returns [Countable G]
    (hs : N ≤ groupVN (⊤ : Subgroup G)) (hK : Stable K N) (hk : K ≠ ⊥)
    (ha : ∀ (I : Type) [Fintype I] (A : Finset G) (M : ℕ), ∃ X : I → G, Avoid X A M)
    (hn : N ≠ groupVN (⊥ : Subgroup G)) :
    ∃ h : G, h ≠ 1 ∧ ∃ u : ℕ → G, Alternates u ∧
      ∀ᶠ n in atTop, lhs (Fourier.conj (u n) h) ∈ N := by
  obtain ⟨h,hh,u,hu,hm⟩ := fixed_net hs hK hk (ha Unit) hn
  obtain ⟨f,hf⟩ := exists_seq_tendsto (atTop : Filter (Finset G × ℕ))
  refine ⟨h,hh,u ∘ f,?_,Eventually.of_forall (fun n => hm (f n))⟩
  intro a l z ha' hl
  exact hf.eventually (hu a l z ha' hl)

section Escape
variable {ι : Type*} [Preorder ι]

private theorem escape_conjugates {u : ι → G} (hu : Alternates u)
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

/-- Fourier coefficients of a commuting operator are constant along each
escaping family of conjugates. Square summability forces them to vanish. -/
private theorem scalar_of_returns [Nonempty ι] [IsDirectedOrder ι]
    {h : G} (hh : h ≠ 1) {u : ι → G} (hu : Alternates u)
    (hm : ∀ᶠ n in atTop, lhs (Fourier.conj (u n) h) ∈ N)
    (a : Op G) (ha' : a ∈ groupVN (⊤ : Subgroup G)) (hc : a ∈ N.commutant) :
    a ∈ groupVN (⊥ : Subgroup G) := by
  have hs := standard_groupVN ⊤ a ha'
  refine (mem_groupVN_iff ⊥).mpr ⟨hs,?_⟩
  intro x hx
  change x = 1
  by_contra hne
  let d (n : ι) := Fourier.conj (u n) h
  have ht := escape_conjugates hu hh hne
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

end Escape

/-- Relative irreducibility for a fixed invariant algebra, without countability. -/
theorem relative_irreducible_of_lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hicc : ∀ g : G, g ≠ 1 → (FC.orbit g).Infinite)
    (hs : N ≤ groupVN (⊤ : Subgroup G)) (hK : Stable K N) (hk : K ≠ ⊥)
    (hn : N ≠ groupVN (⊥ : Subgroup G)) :
    ∀ a ∈ groupVN (⊤ : Subgroup G), a ∈ N.commutant → a ∈ groupVN (⊥ : Subgroup G) := by
  obtain ⟨h,hh,u,hu,hm⟩ := fixed_net hs hK hk
    (((hasLpClass_iff hp.le).mpr hne).avoid_icc hp hicc Unit) hn
  exact scalar_of_returns hh hu (Eventually.of_forall hm)

variable [Countable G] [IsProbabilityMeasure P]

/-- In a nonscalar sample the relative commutant inside L(G) is scalar. -/
theorem RandomVN.relative_commutant (hk : K ≠ ⊥)
    (hicc : ∀ g : G, g ≠ 1 → (FC.orbit g).Infinite)
    (ha : ∀ (I : Type) [Fintype I] (A : Finset G) (M : ℕ), ∃ X : I → G, Avoid X A M) :
    ∀ᵐ ω ∂P, B.N ω ≠ groupVN (⊥ : Subgroup G) →
      ∀ a ∈ groupVN (⊤ : Subgroup G), a ∈ (B.N ω).commutant → a ∈ groupVN (⊥ : Subgroup G) := by
  filter_upwards [B.nonscalar_returns hk hicc ha] with ω hr
  intro hn
  obtain ⟨h,hh,u,hu,hm⟩ := hr hn
  exact scalar_of_returns hh hu hm

end GroupBetti.MW.VN
