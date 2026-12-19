-- group-betti/GroupBetti/MainResult.lean
import GroupBetti.Statement
import GroupBetti.Applications
import GroupBetti.Family
import GroupBetti.GeneratingTuples
import GroupBetti.HarmonicPair
import GroupBetti.Inclusion
import GroupBetti.Independent
import GroupBetti.OrderBall
import GroupBetti.OrderEndpoints
import GroupBetti.PathIntersections
import GroupBetti.Persistence
import GroupBetti.RandomISR

/-! # Mixed words, regular cohomology and their consequences

The five propositions in GroupBetti.Statement are proved first. The remaining
sections give the cohomology comparisons, the two independent-target
bounds, the girth and rigidity results and the order and torsion applications.
-/

noncomputable section
namespace GroupBetti
open MW Burnside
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
theorem torsion_one_zero (ht : IsMulTorsion G) : Subsingleton (ReducedLp G 1) := by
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
theorem bounded_exponent_zero [Fact (1 ≤ p)] (hp : 1 ≤ p.toReal) {m : ℕ} (hm : 0 < m)
    (hexp : ∀ g : G, g ^ m = 1) : Subsingleton (ReducedLp G p) := by
  rcases hp.eq_or_lt with he|hlt
  · have hpt : p ≠ ⊤ := by rintro rfl; simp at he
    have h1 : p = 1 :=
      (ENNReal.toReal_eq_toReal_iff' hpt ENNReal.one_ne_top).mp (by simpa using he.symm)
    subst p
    exact torsion_one_zero (fun g => isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,hexp g⟩)
  exact vanishing_of_exponent_gt_one hlt hm hexp

end GroupBetti.MW

namespace GroupBetti
open MW Burnside
open scoped ENNReal
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem burnside : BurnsideClaim p := by
  intro hp
  exact bounded_exponent_zero hp (by decide : 0 < 5) (FreeBurnside.pow_eq_one 2 5)

end GroupBetti

/-! ## Changing generators and exponents -/

namespace GroupBetti.MW
open Burnside Finset
open scoped ENNReal lp Classical RealInnerProductSpace
variable {G : Type*} [Group G] {S : Finset G}

/-- Only positivity enters the walk theorem. It is independent of the marking. -/
theorem harmonicTrace_pos_independent {T : Finset G}
    (hs : ∀ s ∈ S, s⁻¹ ∈ S) (hg : Subgroup.closure (S : Set G) = ⊤)
    (ht : ∀ t ∈ T, t⁻¹ ∈ T) (hk : Subgroup.closure (T : Set G) = ⊤) :
    0 < harmonicTrace S ↔ 0 < harmonicTrace T :=
  (harmonicTrace_pos_iff hs hg).trans (harmonicTrace_pos_iff ht hk).symm

end GroupBetti.MW

namespace GroupBetti.MW
open HeatTransfer
open scoped ENNReal Classical
variable {G : Type*} [Group G] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

theorem includeReduced_injective_le_two (hp : 1 ≤ p.toReal) (h2 : p.toReal ≤ 2)
    (hq : p.toReal < q.toReal) (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G) :
    Function.Injective (includeReduced G hp hq) := by
  rcases subsingleton_or_nontrivial (ReducedLp G p) with h | h
  · exact fun _ _ _ => h.elim _ _
  exact includeReduced_injective hp hq (expansion_le_two hp h2 h hn)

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

/-! ## Generating tuples and the coprime construction -/

namespace GroupBetti.MW
open Real Overlap FC Finset Filter Marking
open scoped ENNReal Classical

variable {G Ω : Type*} [Group G] [Fintype Ω] {μ : Law Ω} {step : Ω → G}
  {p : ℝ≥0∞} {q : ℕ}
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

/-! ## Discrimination and rigidity -/

namespace GroupBetti.MW
open FC Burnside MeasureTheory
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
    ∃! H : Subgroup G, K ≤ Subgroup.normalizer (H : Set G) ∧ N = groupVN H := by
  obtain ⟨_,_,hl,hc⟩ := above_one hp hne hn
  exact relative_rigidity_of_lp hl hc hicc hs hK hk

theorem RandomVN.rigidity_of_regular_class [Countable G] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (B : RandomVN G P)
    (hp : 1 ≤ p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G)
    (hicc : ∀ g : G, g ≠ 1 → (FC.orbit g).Infinite) :
    ∀ᵐ ω ∂P, ∃! H : Subgroup G, B.N ω = groupVN H := by
  obtain ⟨_,_,hl,hc⟩ := above_one hp hne hn
  exact B.rigidity_lp hl hc hicc

end VN

end GroupBetti.MW

/-! ## Strong convergence and order rates -/

namespace GroupBetti.MW
open Real Overlap FC Finset Filter MeasureTheory
open scoped ENNReal Pointwise Classical

variable {G Ω : Type*} [Group G] [Fintype Ω] {μ : Law Ω} {step : Ω → G}
  {p : ℝ≥0∞}
variable [DecidableEq G] [Fact (1 ≤ p)]
section
variable {Λ : Type*} [MeasurableSpace Λ] {P : Measure Λ} {k : ℕ}
    {Y : Λ → ℕ → Fin k → Q G} {D : Q G → ℕ} {C s : ℝ}

/-- Almost sure joint norm and trace convergence under rapid decay. -/
theorem strong_convergence (hp : 1 ≤ p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hg : Generates μ step) (hw : ∀ i, 0 < μ.w i)
    (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G)
    (hy : Coupled P μ (proj G ∘ step) Y)
    (hD : Length D) (hRD : RD.RapidDecay D C s) (hC : 0 < C) (hS : 0 ≤ s) :
    ∀ᵐ ω ∂P, Joint (Y ω) :=
  (quantitative hp hne hg hw hn).joint (theta_pos G) hy hD hRD hC hS

end

namespace Order

/-- Lemma 15 and Theorem 16 under the nonamenability hypothesis alone
in addition to the walk and reduced class assumptions. -/
theorem order_rates (hp : 1 ≤ p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hg : Generates μ step) (ha : Nonamenable G) :
    let Y := proj G ∘ step
    0 < kappa μ Y ∧ kappa μ Y < 1 ∧
    (∀ v : ℝ, 0 < v → 2*(p.toReal-1)*v < log (1/kappa μ Y) →
      FastOrder μ Y v ∧ FastOrder μ step v) ∧
    (∀ d : ℕ, 0 < d → 0 < returnMass μ Y d →
      ∃ hm : returnMass μ Y d < 1,
        let a := returnMass μ Y d
        let ρ := retained μ Y d hm
        let Z := endpt Y d
        ρ.pr (fun ω => Z ω = 1) = 0 ∧ Deleted μ Y ρ Z d a ∧
        0 < kappa ρ Z ∧ kappa ρ Z < 1 ∧ kappa μ Y ^ d = a + (1-a)*kappa ρ Z ∧
        log (1/kappa μ Y) < (1-a)/d * log (1/kappa ρ Z) ∧
        ∀ v : ℝ, 0 < v → 2*(p.toReal-1)*v < (1-a)/d * log (1/kappa ρ Z) →
          FastOrder μ Y v ∧ FastOrder μ step v) ∧
    ((¬∃ d : ℕ, 0 < d ∧ 0 < returnMass μ Y d) → NoPositiveTorsion μ Y) :=
  order_rates_of_expansion ((hasLpClass_iff hp).mpr hne) hp hg (ha.expansion hg)

end Order

end GroupBetti.MW

namespace GroupBetti.MW.Order
open Real Overlap Filter MeasureTheory
open scoped ENNReal Classical

variable {G Ω T : Type*} [Group G] [Fintype Ω] {μ : Law Ω}
    {X : Ω → G} {P : OuterMeasure T} {W : ℕ → T → G}
variable [DecidableEq G] {Z : ℕ → T → FC.Q G}

/-- A single countable intersection handles all finite rates on both groups.
There is no independence hypothesis on the family indexed by time. -/
theorem one_ae (hc : Nontrivial (ReducedLp G 1)) (hg : Generates μ X)
    (he : Nonamenable G) (hw : Marginals μ X P W) (hz : Marginals μ (FC.proj G ∘ X) P Z) :
    ∀ᵐ x ∂P, liminf (fun n => orderExponent n (W n x)) atTop = ⊤ ∧
      liminf (fun n => orderExponent n (Z n x)) atTop = ⊤ := by
  obtain ⟨hl,hu,hr,_⟩ := order_rates (by norm_num) hc hg he
  have ht : 0 < log (1/kappa μ (FC.proj G ∘ X)) := by
    rw [one_div,log_inv]
    exact neg_pos.mpr (log_neg hl hu)
  have both (v : ℝ) (hv : 0 < v) := hr v hv (by simpa using ht)
  exact (ae_diverges (fun v hv => (both v hv).2) hw).and
    (ae_diverges (fun v hv => (both v hv).1) hz)

end GroupBetti.MW.Order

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
open Burnside BP
open scoped ENNReal

/-- Each prime gives a single marked group exhibiting both behaviours.
The choice of the group precedes the quantifier over exponents. -/
theorem torsion_profile {l : ℕ} (hl : l.Prime) :
    ∃ (G : Type) (_ : Group G) (_ : Group.FG G),
      Group.ResiduallyFinite G ∧ IsPGroup l G ∧
      (∀ m : ℕ, 0 < m → ∃ g : G, g ^ m ≠ 1) ∧ 0 < betaOne G ∧ ¬ BPzero G ∧
      Subsingleton (ReducedLp G 1) ∧
      (∀ (q : ℝ≥0∞) [Fact (1 ≤ q)], 2 ≤ q.toReal → Nontrivial (ReducedLp G q)) ∧
      ∃ a b : G, Subgroup.closure ({a,b} : Set G) = ⊤ ∧
        1 - 1 / (2*(l:ℝ)) ≤ dim (reducedPairs a b) ∧ HasKernelFamily a b l := by
  obtain ⟨G,inst,hfg,hr,ht,hb,hbp,hpair⟩ := BP.family hl
  refine ⟨G,inst,hfg,hr,ht,?_,hb,hbp,torsion_one_zero (ht.isOfFinOrder hl.ne_zero),?_,hpair⟩
  · intro m hm
    by_contra! h
    exact hb.ne' (betaOne_zero hm h)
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

end GroupBetti.MW
