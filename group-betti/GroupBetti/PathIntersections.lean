-- group-betti/GroupBetti/PathIntersections.lean
import GroupBetti.DictionaryEstimates

/-! # Lemma 8 with the exact stretched exponent for arbitrary generating laws
The one-letter and conjugating two-letter cases of the mixed atom estimate
give all block bounds. The adaptive translates are quantified inside the
event, and the base point can be chosen arbitrarily before walking.
-/
noncomputable section
namespace GroupBetti.MW
open Real Overlap FC Finset Filter MeasureTheory
open scoped ENNReal Classical

namespace Overlap
variable {G Ω : Type*} [Group G] [Fintype Ω] {μ : Law Ω} {step : Ω → G}
  {L : G → ℕ} {θ : ℝ}

/-- The endpoint and conjugation atom estimates needed on every block. -/
theorem blocks (hr : PolynomialRisk μ step L θ) (ht : 0 < θ)
    (hl : Length L) (hs : ∀ i, L (step i) ≤ 1) :
    ∃ (C c : ℝ) (d : ℕ), 0 < C ∧ 0 < c ∧
      ∀ n t B : ℕ, AtomBounds (μ.iid (Fin n)) (walk step) L n t B
        (C * (2+((B+2*n+2:ℕ):ℝ))^d * exp (-(c*(t:ℝ)^θ))) := by
  obtain ⟨C,c,d,hC,hc,H⟩ := WordAtoms.atom_spelling hr hl hs ht
  refine ⟨C,c,d,hC,hc,fun n t B => ?_⟩
  have he (k : ℕ) (hk : t ≤ k) :
      exp (-(c*(k:ℝ)^θ)) ≤ exp (-(c*(t:ℝ)^θ)) :=
    exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by positivity) (Nat.cast_le.mpr hk) ht.le) hc.le))
  refine atoms_of_endpoints μ step L n t B (by positivity) hl.one hl.mul hl.inv hs ?_ ?_
  · intro k hk _ z
    rw [← Law.marginal _ ()]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (he k hk) (by positivity))
    simpa [read,part,signed] using H (B+2*n+2) k 1 [(1,(),true)]
      (by simp) (by simp) (by simp [WordAtoms.total,hl.one]) z
  · intro k hk _ a b ha hab
    rw [← Law.marginal _ ()]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (he k hk) (by positivity))
    simpa [read,part,signed,mul_assoc] using H (B+2*n+2) k 1 [(1,(),true),(a,(),false)]
      (by simp) (by simp [Linked,ha]) (by simp [WordAtoms.total,hl.one]; omega) b

/-- Either a translate contains too many hits, or one of the nonidentity
translates of the labelled path has too many collisions. -/
def Crowded (P : ℕ → G) (step : Ω → G) (n t B : ℕ) (y : G) (E D : Finset G) :=
  (∃ g : G, t < ((range (n+1)).filter fun j =>
    ∃ a ∈ E, P j * y = g * a).card) ∨
  (∃ g : G, g ≠ 1 ∧ g ∈ wordBall step B ∧ 2 * (4 * t + 1) <
    ((range (n+1)).filter fun j => ∃ i ≤ n, ∃ a ∈ D, P j * y = g * P i * a).card)

def PathBound (μ : Law Ω) (step : Ω → G) (θ C c : ℝ) :=
  ∀ (n t B : ℕ), 1 ≤ t → ∀ (y : G) (E D : Finset G),
    (μ.iid (Fin n)).pr (fun ω => Crowded (walk step ω) step n t B y E D) ≤
      C * ((2+n+E.card+D.card+B:ℕ):ℝ)^C * exp (-(c*(t:ℝ)^θ))


private theorem prefactor {K : ℝ} (hK : 0 < K) (n i j B d : ℕ) :
    let C : ℝ := 2*K*2^d + (6+d:ℕ)
    (((n:ℝ)+1)^2 * (i:ℝ)^2 + ((n:ℝ)+1)^4 * (j:ℝ)^2) *
      (K * (2+((B+2*n+2:ℕ):ℝ))^d) ≤ C * ((2+n+i+j+B:ℕ):ℝ)^C := by
  intro C
  let X := ((2+n+i+j+B:ℕ):ℝ)
  have hX : 1 ≤ X := by unfold X; norm_cast; omega
  have hx : 0 ≤ X := zero_le_one.trans hX
  have hn : (n:ℝ)+1 ≤ X := by unfold X; norm_cast; omega
  have hi : (i:ℝ) ≤ X := by unfold X; norm_cast; omega
  have hj : (j:ℝ) ≤ X := by unfold X; norm_cast; omega
  have hb : 2+((B+2*n+2:ℕ):ℝ) ≤ 2*X := by unfold X; norm_cast; omega
  have ha : ((n:ℝ)+1)^2 * (i:ℝ)^2 ≤ X^6 := calc
    _ ≤ X^2*X^2 := by gcongr
    _ = X^4 := by ring
    _ ≤ X^6 := pow_le_pow_right₀ hX (by decide)
  have hd : ((n:ℝ)+1)^4 * (j:ℝ)^2 ≤ X^6 := calc
    _ ≤ X^4*X^2 := by gcongr
    _ = X^6 := by ring
  have hC : 0 < C := by unfold C; positivity
  calc
    _ ≤ (X^6 + X^6)*(K * (2*X)^d) := by
      exact mul_le_mul (add_le_add ha hd)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb _) hK.le)
        (by positivity) (by positivity)
    _ = (2*K*2^d) * X^(6+d) := by rw [mul_pow,pow_add]; ring
    _ ≤ C * X^C := by
      have h₁ : 2*K*2^d ≤ C := le_add_of_nonneg_right (by positivity)
      have h₂ : ((6+d:ℕ):ℝ) ≤ C := le_add_of_nonneg_left (by positivity)
      rw [← Real.rpow_natCast X (6+d)]
      exact mul_le_mul h₁ (Real.rpow_le_rpow_of_exponent_le hX h₂)
        (Real.rpow_nonneg hx _) hC.le


theorem path_bound (hr : PolynomialRisk μ step L θ) (ht : 0 < θ)
    (hl : Length L) (hs : ∀ i, L (step i) ≤ 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ PathBound μ step θ C c := by
  obtain ⟨K,c,d,hK,hc,h⟩ := blocks hr ht hl hs
  refine ⟨2*K*2^d + (6+d:ℕ),c,by positivity,hc,?_⟩
  intro n t B ht' y E D
  refine le_trans ?_ ((h n t B).failure ht' y E D |>.trans ?_)
  · apply Law.mono
    rintro ω (h₁ | ⟨g,hg,hB,hg'⟩)
    · exact .inl h₁
    · exact .inr ⟨g,hg,hl.on_ball hs B hB,hg'⟩
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (prefactor hK n E.card D.card B d) (exp_pos _).le

end Overlap

variable {G Ω : Type*} [Group G] [Fintype Ω] {μ : Law Ω} {step : Ω → G}
  {p : ℝ≥0∞} [DecidableEq G] [Fact (1 ≤ p)]

/-- Lemma 8 with the exact word ball and the virtually cyclic endpoint exception. -/
theorem fixed_set_overlap (hp : 1 ≤ p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hg : Generates μ step) (hw : ∀ i, 0 < μ.w i)
    (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ PathBound μ (proj G ∘ step) (theta G) C c := by
  obtain ⟨_,_,hl,hs,_,_,hr⟩ := (quantitative hp hne hg hw hn).metric hg hw
  exact path_bound hr (theta_pos G) hl hs

end GroupBetti.MW

namespace GroupBetti.MW.Overlap
open Real MeasureTheory
open scoped Classical ENNReal
variable {G Ω Λ : Type*} [Group G] [Fintype Ω] {μ : Law Ω} {step : Ω → G}
  {θ C c : ℝ} {n t B K : ℕ} [MeasurableSpace Λ] {ρ : Measure Λ} [IsProbabilityMeasure ρ]

/-- Joint law in the random-label version. Each finite path has its
specified iid law independently of the finite set of labels. -/
def IndependentLabels (ρ : Measure Λ) (μ : Law Ω) (X : Λ → Fin n → Ω)
    (E : Λ → Finset G) : Prop :=
  (∀ A, MeasurableSet {x | E x = A}) ∧
  ∀ (A : Finset G) (D : (Fin n → Ω) → Prop),
    ρ {x | E x = A ∧ D (X x)} =
      ENNReal.ofReal ((μ.iid (Fin n)).pr D) * ρ {x | E x = A}

theorem PathBound.independent [Countable G] (h : PathBound μ step θ C c)
    (hC : 0 < C) (ht : 1 ≤ t) (y : G) (D : Finset G)
    {X : Λ → Fin n → Ω} {E : Λ → Finset G}
    (hi : IndependentLabels ρ μ X E) (hk : ∀ x, (E x).card ≤ K) :
    ρ {x | Crowded (walk step (X x)) step n t B y (E x) D} ≤
      ENNReal.ofReal (C * ((2+n+K+D.card+B:ℕ):ℝ)^C * exp (-(c*(t:ℝ)^θ))) := by
  let L := ENNReal.ofReal (C * ((2+n+K+D.card+B:ℕ):ℝ)^C * exp (-(c*(t:ℝ)^θ)))
  let F (A : Finset G) := {x | E x = A}
  let H (A : Finset G) (ω : Fin n → Ω) := Crowded (walk step ω) step n t B y A D
  let U (A : Finset G) := {x | E x = A ∧ H A (X x)}
  have sub : {x | Crowded (walk step (X x)) step n t B y (E x) D} ⊆ ⋃ A, U A :=
    fun x hx => Set.mem_iUnion.mpr ⟨E x,rfl,hx⟩
  have hfull : (⋃ A, F A) = Set.univ := Set.eq_univ_of_forall fun x =>
    Set.mem_iUnion.mpr ⟨E x,rfl⟩
  have hdis : Pairwise (Function.onFun Disjoint F) := by
    intro A A' hne
    exact Set.disjoint_left.mpr fun x hx hx' => hne
      ((show E x = A from hx).symm.trans hx')
  refine (measure_mono sub).trans ((measure_iUnion_le U).trans ?_)
  have hf : (∑' A, ρ (F A)) = 1 := by rw [← measure_iUnion hdis hi.1,hfull,measure_univ]
  have hu (A : Finset G) : ρ (U A) ≤ L * ρ (F A) := by
    rw [show ρ (U A) = _ from hi.2 A (H A)]
    by_cases hA : A.card ≤ K
    · refine mul_le_mul_of_nonneg_right ?_ zero_le
      refine ENNReal.ofReal_le_ofReal ((h n t B ht y A D).trans ?_)
      gcongr
    have hz : F A = ∅ := by
      exact Set.eq_empty_of_forall_notMem fun x hx => hA ((show E x = A from hx) ▸ hk x)
    change _ * ρ (F A) ≤ _
    rw [hz,measure_empty,mul_zero,mul_zero]
  exact (tsum_le_tsum (g := fun A => L * ρ (F A)) hu).trans_eq (by rw [ENNReal.tsum_mul_left,hf,mul_one])

end GroupBetti.MW.Overlap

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
