-- group-betti/GroupBetti/MainResult.lean
import GroupBetti.Statement
import GroupBetti.Applications
import GroupBetti.ClosedCoboundaries
import GroupBetti.Family
import GroupBetti.GeneratingTuples
import GroupBetti.GirthMoments
import GroupBetti.HaarMoments
import GroupBetti.HarmonicPair
import GroupBetti.Inclusion
import GroupBetti.Independent
import GroupBetti.OrderBall
import GroupBetti.OrderEndpoints
import GroupBetti.PathIntersections
import GroupBetti.Persistence
import GroupBetti.PrimeTests
import GroupBetti.RandomCommutant
import GroupBetti.StrongLimit

/-! # Mixed words, regular cohomology and their consequences

The principal claims are defined in GroupBetti.Statement. The sections
after the main proofs collect applications that use several of the proof modules.
-/

noncomputable section
namespace GroupBetti
open MW Hilbert
open scoped ENNReal
variable {G Ω : Type*} [Group G] [Fintype Ω] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The positive trace version of exponential avoidance. -/
theorem mixed_words [DecidableEq G] [Group.FG G] (μ : MW.Overlap.Law Ω) (step : Ω → G) :
    TraceClaim μ step := by
  intro hb hg hw
  have H := MW.exponential_of_trace hb hg hw
  exact ⟨H.1,H.2.1,H.all_times⟩

/-- Exponential avoidance throughout the range up to the Hilbert exponent. -/
theorem mixed_words_le_two [DecidableEq G] (μ : MW.Overlap.Law Ω) (step : Ω → G) :
    MixedWordsClaim μ step p := by
  intro hp h2 hc hn hg hw
  have H := MW.exponential_of_hilbert_class (MW.hilbert_of_le_two hp h2 hc hn) hg hw
  exact ⟨H.1,H.2.1,H.all_times⟩

theorem dictionary [DecidableEq G] (μ : MW.Overlap.Law Ω) (step : Ω → G) :
    DictionaryClaim μ step p := by
  intro hp hc hg hw hn
  exact (MW.quantitative hp hc hg hw hn).uniform (MW.theta_pos G).le

theorem vanishing_of_law {I : Type*} [Fintype I] (w : FreeGroup I) :
    LawClaim G p w := by
  rintro hp hn ⟨hw,hlaw⟩
  by_contra h
  have hc := not_subsingleton_iff_nontrivial.mp h
  obtain ⟨_,_,hl,hq⟩ := above_one hp hc (law_range hp hc hn)
  obtain ⟨X,hX⟩ := ((hasLpClass_iff hl.le).mpr hq).lawless_global hl I w hw
  exact hX (hlaw X)

end GroupBetti

/-! ## Torsion at one and the bounded-exponent application -/

namespace GroupBetti.MW
open Finset
open scoped ENNReal Classical lp
variable {G : Type*} [Group G] {p : ℝ≥0∞}

/-- No cardinality, generation or uniform order bound is required. -/
theorem torsion_one_zero : TorsionClaim G := by
  intro ht
  apply (reducedLp_subsingleton_iff (by norm_num)).mpr
  intro hc
  obtain ⟨T,hT⟩ := hc.local_detection (by norm_num)
  let H := Subgroup.closure (T : Set G)
  have : Group.FG H := (Group.fg_iff_subgroup_fg _).mpr
    ((Subgroup.fg_iff _).mpr ⟨_,rfl,T.finite_toSet⟩)
  obtain ⟨_,hi,hj,ha⟩ := (hT H (fun x hx => Subgroup.subset_closure hx)).one_cut
  obtain ⟨_,_,_,_,t,ht',x,hx,hn⟩ := Ends.Cut.nest ha hi hj
  exact Ends.crossing_infinite ht' hx hn (ht.subgroup H t)

/-- Includes the endpoint p = 1. No cardinality or generation restriction. -/
theorem bounded_exponent_zero [Fact (1 ≤ p)] {m : ℕ} : BoundedExponentClaim G p m := by
  intro hp hm hexp
  rcases hp.eq_or_lt with he|hlt
  · have hpt : p ≠ ⊤ := by rintro rfl; simp at he
    have h1 : p = 1 :=
      (ENNReal.toReal_eq_toReal_iff' hpt ENNReal.one_ne_top).mp (by simpa using he.symm)
    subst p
    exact torsion_one_zero (G := G) (fun g => isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,hexp g⟩)
  exact vanishing_of_exponent_gt_one hlt hm hexp

end GroupBetti.MW

namespace GroupBetti
open MW Burnside
open scoped ENNReal
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem burnside : BurnsideClaim p := by
  intro hp
  exact bounded_exponent_zero (G := FreeBurnside 2 5) (p := p) (m := 5) hp
    (by decide : 0 < 5) (FreeBurnside.pow_eq_one 2 5)

end GroupBetti

/-! ## Independence of the marking -/

namespace GroupBetti.MW
open Hilbert Finset
open scoped ENNReal lp Classical RealInnerProductSpace
variable {G : Type*} [Group G] {S : Finset G}

/-- Only positivity enters the walk theorem. It is independent of the marking. -/
theorem harmonicTrace_pos_independent {T : Finset G} : TraceIndependenceClaim S T := by
  intro hs hg ht hk
  exact (harmonicTrace_pos_iff hs hg).trans (harmonicTrace_pos_iff ht hk).symm

end GroupBetti.MW

/-! ## Harmonic representatives, visibility and path intersections -/

namespace GroupBetti.MW
open HeatTransfer
open scoped ENNReal Classical

variable {G Ω : Type*} [Group G] [Fintype Ω] {μ : Overlap.Law Ω}
    {step : Ω → G} {p r : ℝ≥0∞} [Fact (1 ≤ r)]

/-- Lemmas 4 and 5, including matching of the original and descended
nonzero cocycles and vanishing on the FC-centre. -/
theorem harmonic_pair [DecidableEq G] [Fact (1 ≤ p)] (hp : 1 ≤ p.toReal)
    (hne : Nontrivial (ReducedLp G p)) (hg : Generates μ step)
    (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G) (hr : p.toReal < r.toReal) :
    OrdinaryDecay μ step (theta G) ∧ OrdinaryDecay μ (FC.proj G ∘ step) (theta G) ∧
    (FC.centre G : Set G).Finite ∧ (∀ x : FC.Q G, x ≠ 1 → (FC.orbit x).Infinite) ∧
    ∃ (B : lpCocycles G r) (D : lpCocycles (FC.Q G) r), B ≠ 0 ∧ D ≠ 0 ∧
      (∑ i, μ.w i • B.val (step i)) = 0 ∧
      (∑ i, μ.w i • D.val (FC.proj G (step i))) = 0 ∧
      (∀ g ∈ FC.centre G, B.val g = 0) ∧
      (∀ g x, D.val (FC.proj G g) (FC.proj G x) = B.val g x) := by
  obtain ⟨heat,h⟩ := regular_harmonic_replacement hp hne hg hn
  obtain ⟨b,hb,hh,hm,hne⟩ := h r hr
  obtain ⟨hf,hi,hz,hb',hh',hm',⟨i,x,_,hne'⟩,hd⟩ :=
    finite_fc_descent hg (r:=r) (by linarith) hb hh hm hne
  obtain ⟨B,hB,hBh,hBe⟩ := typed_harmonic hb hh hm hne
  obtain ⟨D,hD,hDh,hDe⟩ := typed_harmonic (step:=FC.proj G ∘ step) (μ:=μ)
    hb' hh' hm' ⟨FC.proj G (step i),x,hne'⟩
  refine ⟨heat,heat.quotient hf,hf,hi,B,D,hB,hD,hBh,hDh,?_,?_⟩
  · intro g h
    apply lp.ext
    funext y
    exact (hBe g y).trans (hz g h y)
  · intro g y
    rw [hDe,hd,hBe]

end GroupBetti.MW

namespace GroupBetti.MW
open Real Overlap FC Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

variable {G Ω : Type*} [Group G] [Fintype Ω] [DecidableEq G]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {μ : Overlap.Law Ω} {step : Ω → G} {p : ℝ≥0∞} [Fact (1 ≤ p)] {r : ℝ}

/-- Proposition 6 with the actual joint event and independent target. -/
theorem independent_target_visibility (hp : 1 ≤ p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hg : Generates μ step) (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G)
    (hr : p.toReal < r) :
    ∃ b : Q G → Q G → ℝ, HeatTransfer.RegularCocycle b ∧
      (∀ x, ∑ i, μ.w i * b (proj G (step i)) x = 0) ∧
      (∀ g, Memℓp (b g) (ENNReal.ofReal r)) ∧
      (∃ i x, 0 < μ.w i ∧ b (proj G (step i)) x ≠ 0) ∧
      Visible.JointTests μ (proj G ∘ step) b (theta G) := by
  obtain ⟨b,hb,hc,hm,hn',ht⟩ := fixed_target_visibility hp hne hg hn hr
  exact ⟨b,hb,hc,hm,hn',ht.joint⟩

end GroupBetti.MW

namespace GroupBetti.MW
open Real MeasureTheory FC Overlap
open scoped ENNReal Classical
variable {G Ω Λ : Type*} [Group G] [Fintype Ω] {μ : Law Ω} {step : Ω → G}
  {p : ℝ≥0∞} [DecidableEq G] [Fact (1 ≤ p)]

/-- The same constants work for every independent random finite label set
of deterministically bounded size, without a metric bound on the labels. -/
theorem independent_set_overlap (hp : 1 ≤ p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hg : Generates μ step) (hw : ∀ i, 0 < μ.w i)
    (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ PathBound μ (proj G ∘ step) (theta G) C c ∧
    ∀ (Λ : Type*) [MeasurableSpace Λ] (ρ : Measure Λ) [IsProbabilityMeasure ρ]
      (n t B K : ℕ), 1 ≤ t → ∀ (y : Q G) (D : Finset (Q G))
      (X : Λ → Fin n → Ω) (E : Λ → Finset (Q G)),
      IndependentLabels ρ μ X E → (∀ x, (E x).card ≤ K) →
      ρ {x | Crowded (walk (proj G ∘ step) (X x)) (proj G ∘ step) n t B y (E x) D} ≤
        ENNReal.ofReal (C * ((2+n+K+D.card+B:ℕ):ℝ)^C * exp (-(c*(t:ℝ)^(theta G)))) := by
  obtain ⟨C,c,hC,hc,h⟩ := fixed_set_overlap hp hne hg hw hn
  have : Group.FG G := Group.fg_iff'.mpr ⟨_,(HeatTransfer.push μ step).S,rfl,hg⟩
  have : Countable G := fg_countable G
  have : Countable (Q G) := FC.onto.countable
  refine ⟨C,c,hC,hc,h,?_⟩
  intro Λ _ ρ _ n t B K ht y D X E hi hk
  exact h.independent hC ht y D hi hk

end GroupBetti.MW

/-! ## Discrimination and rigidity -/

namespace GroupBetti.MW
open FC Hilbert MeasureTheory
open scoped ENNReal
variable {G : Type*} [Group G] {p : ℝ≥0∞} [Fact (1 ≤ p)]
/-- Theorem 13, simultaneously for every finite family in the free product. -/
theorem mixed_discrimination (hp : 1 ≤ p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G) :
    (centre G : Set G).Finite ∧ Mixed.MIF (Q G) ∧
      (∀ (I : Type*) [Fintype I] (F : Finset (Mixed.FP (Q G) I)),
        ∃ X : I → Q G, ∀ u ∈ F, u ≠ 1 → Mixed.subst X u ≠ 1) ∧
      (∀ (I : Type*) [Fintype I] (w : FreeGroup I), w ≠ 1 →
        ∃ X : I → G, FreeGroup.lift X w ≠ 1) := by
  obtain ⟨_,_,hl,hc⟩ := above_one hp hne hn
  obtain ⟨hf,hm,_,hw⟩ := finite_dictionary_discrimination.{_,0,_} hl hc
  exact ⟨hf,hm,((hasLpClass_iff hl.le).mpr hc).discriminate_global hl,hw⟩

namespace VN

theorem relative_rigidity {K : Subgroup G} [K.Normal] {N : VonNeumannAlgebra (V G)}
    (hp : 1 ≤ p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G)
    (hicc : ∀ g : G, g ≠ 1 → (FC.orbit g).Infinite)
    (hs : N ≤ groupVN (⊤ : Subgroup G)) (hK : Stable K N) (hk : K ≠ ⊥) :
    FixedRigidity K N := by
  obtain ⟨_,_,hl,hc⟩ := above_one hp hne hn
  exact relative_rigidity_of_lp hl hc hicc hs hK hk

/-- Intermediate von Neumann algebras correspond to intermediate subgroups. -/
theorem intermediate_rigidity {K : Subgroup G} [K.Normal] {N : VonNeumannAlgebra (V G)}
    (hp : 1 ≤ p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G)
    (hicc : ∀ g : G, g ≠ 1 → (FC.orbit g).Infinite)
    (hk : K ≠ ⊥) (hl : groupVN K ≤ N) (hs : N ≤ groupVN (⊤ : Subgroup G)) :
    ∃! J : Subgroup G, K ≤ J ∧ N = groupVN J := by
  have stable : Stable K N := by
    intro k h a ha
    exact N.mul_mem (N.mul_mem (hl (lhs_mem_groupVN h)) ha)
      (hl (lhs_mem_groupVN (K.inv_mem h)))
  obtain ⟨J,⟨_,hJ⟩,_⟩ := relative_rigidity hp hne hn hicc hs stable hk
  refine ⟨J,⟨groupVN_le_iff.mp (hl.trans hJ.le),hJ⟩,fun L hL => ?_⟩
  exact groupVN_injective (hL.2.symm.trans hJ)

theorem RandomVN.rigidity_of_regular_class [Countable G] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : Subgroup G} [K.Normal]
    (B : RandomVN G P K) (hk : K ≠ ⊥)
    (hp : 1 ≤ p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G)
    (hicc : ∀ g : G, g ≠ 1 → (FC.orbit g).Infinite) :
    RandomRigidity B := by
  obtain ⟨_,_,hl,hc⟩ := above_one hp hne hn
  exact B.rigidity_lp hk hl hc hicc

/-- Almost surely, a nonscalar sample has scalar commutant inside the ambient group algebra. -/
theorem RandomVN.irreducible_of_regular_class [Countable G] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : Subgroup G} [K.Normal]
    (B : RandomVN G P K) (hk : K ≠ ⊥)
    (hp : 1 ≤ p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G)
    (hicc : ∀ g : G, g ≠ 1 → (FC.orbit g).Infinite) :
    ∀ᵐ ω ∂P, B.N ω ≠ groupVN (⊥ : Subgroup G) →
      ScalarCommutant (B.N ω) := by
  obtain ⟨_,_,hl,hc⟩ := above_one hp hne hn
  exact B.relative_commutant hk hicc
    (fun I _ A M => ((hasLpClass_iff hl.le).mpr hc).avoid_icc hl hicc I A M)

/-- For a fixed algebra the net argument gives irreducibility in any cardinality. -/
theorem relative_irreducible {K : Subgroup G} [K.Normal] {N : VonNeumannAlgebra (V G)}
    (hp : 1 ≤ p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G)
    (hicc : ∀ g : G, g ≠ 1 → (FC.orbit g).Infinite)
    (hs : N ≤ groupVN (⊤ : Subgroup G)) (hK : Stable K N) (hk : K ≠ ⊥)
    (hnonscalar : N ≠ groupVN (⊥ : Subgroup G)) : ScalarCommutant N := by
  obtain ⟨_,_,hl,hc⟩ := above_one hp hne hn
  exact relative_irreducible_of_lp hl hc hicc hs hK hk hnonscalar

/-- A fixed nonscalar invariant algebra contains a sequence asymptotically
free from the entire ambient algebra. -/
theorem relative_free_haar [Countable G] {K : Subgroup G} [K.Normal]
    {N : VonNeumannAlgebra (V G)}
    (hp : 1 ≤ p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G)
    (hicc : ∀ g : G, g ≠ 1 → (FC.orbit g).Infinite)
    (hs : N ≤ groupVN (⊤ : Subgroup G)) (hK : Stable K N) (hk : K ≠ ⊥)
    (hnonscalar : N ≠ groupVN (⊥ : Subgroup G)) : HasFreeHaarLimit N := by
  obtain ⟨_,_,hl,hc⟩ := above_one hp hne hn
  obtain ⟨h,hh,u,hu,hm⟩ := fixed_alternating_returns hs hK hk
    (fun I _ A M => ((hasLpClass_iff hl.le).mpr hc).avoid_icc hl hicc I A M) hnonscalar
  exact haar_of_returns hh hu hm

/-- Almost surely the sample sequence works for all mixed *-moments. -/
theorem RandomVN.free_haar_of_regular_class [Countable G] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : Subgroup G} [K.Normal]
    (B : RandomVN G P K) (hk : K ≠ ⊥)
    (hp : 1 ≤ p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G)
    (hicc : ∀ g : G, g ≠ 1 → (FC.orbit g).Infinite) :
    ∀ᵐ ω ∂P, B.N ω ≠ groupVN (⊥ : Subgroup G) → HasFreeHaarLimit (B.N ω) := by
  obtain ⟨_,_,hl,hc⟩ := above_one hp hne hn
  filter_upwards [B.nonscalar_returns hk hicc
    (fun I _ A M => ((hasLpClass_iff hl.le).mpr hc).avoid_icc hl hicc I A M)] with ω hr
  intro hnonscalar
  obtain ⟨h,hh,u,hu,hm⟩ := hr hnonscalar
  exact haar_of_returns hh hu hm

universe v

/-- The full countable cohomological version of Theorem C on one conull set. -/
theorem subalgebra_rigidity [Countable G] (K : Subgroup G) [K.Normal] :
    RigidityClaim.{_,v} G p K := by
  intro hk hp hne hn hicc
  constructor
  · intro N hs hK
    exact ⟨relative_rigidity hp hne hn hicc hs hK hk,fun h =>
      ⟨relative_irreducible hp hne hn hicc hs hK hk h,relative_free_haar hp hne hn hicc hs hK hk h⟩⟩
  intro Ω _ P _ B
  have hr : ∀ᵐ ω ∂P, ∃! J : Subgroup G, B.N ω = groupVN J :=
    B.rigidity_of_regular_class hk hp hne hn hicc
  filter_upwards [hr,B.irreducible_of_regular_class hk hp hne hn hicc,
    B.free_haar_of_regular_class hk hp hne hn hicc] with ω hr' hc hf
  exact ⟨hr',fun h => ⟨hc h,hf h⟩⟩

/-- Independent walks give free joint moments with arbitrary coefficients
in L(G/FC), with no rapid decay assumption. -/
theorem walk_free_moments [DecidableEq G] {Ω Λ : Type*} [Fintype Ω] [MeasurableSpace Λ]
    {P : Measure Λ} {μ : Overlap.Law Ω} {step : Ω → G} {k : ℕ} {Y : Λ → ℕ → Fin k → Q G}
    (hp : 1 ≤ p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hg : Generates μ step) (hw : ∀ i, 0 < μ.w i)
    (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G)
    (hy : Coupled P μ (proj G ∘ step) Y) :
    ∀ᵐ ω ∂P, FreeMoments (Y ω) := by
  obtain ⟨L,D,hl,hs,hb,_,hr⟩ := (quantitative hp hne hg hw hn).metric hg hw
  obtain ⟨A,hA,hD⟩ := hb 0
  have hd : 1 ≤ D := by
    have hc : 1 ≤ A.card := Finset.card_pos.mpr ⟨1,(hA 1).mpr hl.one.le⟩
    simpa using hc.trans hD
  filter_upwards [ae_separates hr (theta_pos G) hd hb hl hs hy] with ω h
  exact free_moments h

/-- Rapid decay gives norm convergence for all fixed reduced coefficients
together with moment convergence for all von Neumann coefficients. -/
theorem walk_strong_limit [DecidableEq G] {Ω Λ : Type*} [Fintype Ω] [MeasurableSpace Λ]
    {P : Measure Λ} {μ : Overlap.Law Ω} {step : Ω → G} {k : ℕ} {Y : Λ → ℕ → Fin k → Q G}
    {D : Q G → ℕ} {C s : ℝ}
    (hp : 1 ≤ p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hg : Generates μ step) (hw : ∀ i, 0 < μ.w i)
    (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G)
    (hy : Coupled P μ (proj G ∘ step) Y)
    (hD : Length D) (hRD : RD.RapidDecay D C s) (hC : 0 < C) (hS : 0 ≤ s) :
    ∀ᵐ ω ∂P, StrongLimit (Y ω) := by
  filter_upwards [walk_free_moments hp hne hg hw hn hy,
    strong_convergence hp hne hg hw hn hy hD hRD hC hS] with ω hm hj
  exact strong_of_joint hm hj

end VN

end GroupBetti.MW

/-! ## Orders in torsion groups -/

namespace GroupBetti.MW.Order
open Finset Filter Real Overlap MeasureTheory
open scoped ENNReal Classical Topology

variable {G Ω T : Type*} [Group G] [Fintype Ω] {μ : Law Ω}
    {step : Ω → G}
variable [DecidableEq G] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The order remark in one statement. The same scale works in the
one-time estimate, for every coupling, and in every sufficiently large
word ball. The exponent is one in the nonamenable case and 1/3 otherwise. -/
theorem torsion_orders (hp : 1 ≤ p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hg : Generates μ step) (hw : ∀ i, 0 < μ.w i) (htor : ∀ x : G, IsOfFinOrder x) :
    ∃ a c C : ℝ, 0 < a ∧ 0 < c ∧ 0 < C ∧
      (∀ n : ℕ, (μ.iid (Fin n)).pr (fun ω =>
        Short (exp (a * (n:ℝ)^(theta G))) (FC.proj G (endpt step n ω))) ≤
          C * exp (-(c * (n:ℝ)^(theta G)))) ∧
      (∀ (P : OuterMeasure T) (W : ℕ → T → G), Marginals μ step P W →
        ∀ᵐ x ∂P, ∀ᶠ n : ℕ in atTop, a * (n:ℝ)^(theta G) < log (orderOf (FC.proj G (W n x))) ∧
          log (orderOf (FC.proj G (W n x))) ≤ log (orderOf (W n x))) ∧
      (∀ᶠ n : ℕ in atTop, ∃ m M : ℕ,
        IsGreatest ((fun g => orderOf (FC.proj G g)) '' wordBall step n) m ∧
        IsGreatest (orderOf '' wordBall step n) M ∧
        a*(n:ℝ)^(theta G) < log m ∧ m ≤ M) := by
  obtain ⟨a,c,ha,hc,h⟩ := torsion_stretched hp hne hg hw htor
  obtain ⟨C,hC,hb⟩ := h.all_times (theta_pos G) hc
  exact ⟨a,c,C,ha,hc,hC,hb,fun _ _ => h.ae_log (theta_pos G) hc htor,
    h.maxima hc hg hw htor⟩

end GroupBetti.MW.Order

/-! ## Residually finite torsion examples -/

namespace GroupBetti.MW
open Hilbert BP
open scoped ENNReal

/-- Each prime gives a single marked group exhibiting both behaviours.
The choice of the group precedes the quantifier over exponents. -/
theorem torsion_profile {l : ℕ} (hl : l.Prime) :
    ∃ (G : Type) (_ : Group G) (_ : Group.FG G),
      Group.ResiduallyFinite G ∧ IsPGroup l G ∧
      (∀ m : ℕ, 0 < m → ∃ g : G, g ^ m ≠ 1) ∧ 0 < chosenTrace G ∧ ¬ BPzero G ∧
      Subsingleton (ReducedLp G 1) ∧
      (∀ (q : ℝ≥0∞) [Fact (1 ≤ q)], 2 ≤ q.toReal → Nontrivial (ReducedLp G q)) ∧
      ∃ a b : G, Subgroup.closure ({a,b} : Set G) = ⊤ ∧
        1 - 1 / (2*(l:ℝ)) ≤ dim (reducedPairs a b) ∧ HasKernelFamily a b l := by
  obtain ⟨G,inst,hfg,hr,ht,hb,hbp,hpair⟩ := BP.family hl
  refine ⟨G,inst,hfg,hr,ht,?_,hb,hbp,torsion_one_zero (G := G) (ht.isOfFinOrder hl.ne_zero),?_,hpair⟩
  · intro m hm
    by_contra! h
    exact hb.ne' (chosenTrace_zero hm h)
  intro q _ hq
  have hc := reduced_two_iff.mp (class_of_beta hb).reduced
  rcases hq.eq_or_lt with he | hlt
  · have hqt : q ≠ ⊤ := by rintro rfl; norm_num at hq
    have hq2 : q = 2 := (ENNReal.toReal_eq_toReal_iff' hqt (by norm_num)).mp
      (by simpa using he.symm)
    subst q
    exact hc
  exact persistence_le_two (by norm_num) (by norm_num) hc (.inl (by norm_num))
    (by simpa using hlt)

open Filter Real Overlap
open scoped Classical
universe u

/-- The same group and pair work for every finitely supported generating walk. -/
theorem unbounded_five :
    ∃ (G : Type) (_ : Group G) (_ : Group.FG G),
      Group.ResiduallyFinite G ∧ IsPGroup 5 G ∧
      (∀ m : ℕ, 0 < m → ∃ g : G, g ^ m ≠ 1) ∧
      0 < chosenTrace G ∧ BadRegular G ∧ ¬ BPzero G ∧
      ∃ a b : G, Subgroup.closure ({a,b} : Set G) = ⊤ ∧
        (19:ℝ) / 10 ≤ dim (liftPair (Z a b)) ∧
        ∀ (Ω : Type u) [Fintype Ω] (μ : Law Ω) (step : Ω → G),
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
    exact hp.ne' (chosenTrace_zero hm h)
  · norm_num at hd
    linarith
  · intro Ω _ μ step hg hw
    exact Positive.torsion5 hp hg hw a b hab ht

/-- The generating triple of Theorem A. Generation is deterministic. The
positive prefactor absorbs the finitely many initial times of the walk. -/
theorem five_girth : FiveGirthClaim.{u} := by
  obtain ⟨G,inst,hfg,hr,ht,_,_,_,_,a,b,hab,_,hw⟩ := unbounded_five.{u}
  refine ⟨G,inst,hfg,hr,ht,a,b,hab,?_,?_⟩
  · intro y
    obtain ⟨m,hm⟩ := ht y
    have hc : Nat.Coprime 3 (orderOf y) :=
      Nat.Coprime.of_dvd_right (orderOf_dvd_iff_pow_eq_one.mpr hm)
        ((show Nat.Coprime 3 5 from by decide).pow_right m)
    exact Girth.shifted_generates (s := Girth.pair a b) (by rwa [Girth.pair_range]) y hc
  intro Ω _ μ step hg hp
  obtain ⟨L,B,d,c,_,hd,hc,h⟩ := hw Ω μ step hg hp
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨d,c,exp (c*N),hd,hc,exp_pos _,fun n => ?_⟩
  by_cases hn : N ≤ n
  · refine le_trans ?_ ((hN n hn).trans (le_mul_of_one_le_left (exp_pos _).le
      (one_le_exp_iff.mpr (by positivity))))
    apply Law.mono
    rintro ω ⟨w,hw',hred,hlen,heq⟩ hgood
    exact hgood.2.2 w hw' hred hlen heq
  · refine (probability_le_one _ _).trans ?_
    rw [← exp_add,one_le_exp_iff]
    have hn' : (n:ℝ) ≤ N := Nat.cast_le.mpr (by omega)
    linarith [mul_le_mul_of_nonneg_left hn' hc.le]

/-- The example of Theorem B with a single witness for all exponents. -/
theorem torsion_nonvanishing {l : ℕ} (hl : l.Prime) : TorsionProfileClaim l := by
  obtain ⟨G,inst,hfg,hr,ht,hub,_,_,h1,hq,a,b,hab,_⟩ := torsion_profile hl
  exact ⟨G,inst,hfg,hr,ht,hub,h1,hq,a,b,hab⟩

end GroupBetti.MW
