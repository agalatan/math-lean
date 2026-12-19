-- group-betti/GroupBetti/Endpoint.lean
import GroupBetti.Applications
import GroupBetti.Persistence
import GroupBetti.Family
import GroupBetti.RandomISR

/-! # Simultaneous discrimination, rigidity and torsion at the endpoint -/
namespace GroupBetti.MW
open FC Burnside MeasureTheory
open scoped ENNReal
variable {G : Type*} [Group G] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Use the Hilbert exponent only when the conjugacy averaging estimate
at the original exponent would fail. -/
theorem above_one (hp : 1 ≤ p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G) :
    ∃ (q : ℝ≥0∞) (_ : Fact (1 ≤ q)), 1 < q.toReal ∧ Nontrivial (ReducedLp G q) := by
  rcases hp.eq_or_lt with he | hl
  · exact ⟨2,inferInstance,by norm_num,
      persistence_le_two hp (by linarith) hne hn (by norm_num; linarith)⟩
  exact ⟨p,inferInstance,hl,hne⟩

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
open BP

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
