-- group-betti/GroupBetti/Paper.lean
import GroupBetti.Ends
import GroupBetti.FolnerCriterion
import GroupBetti.RandomUnitaries
import GroupBetti.WordAtomsBeta
import GroupBetti.OrderTheorem

/-! # The finite-dictionary theorem and applications for the full range of p
The growth and spectral gap alternatives are discharged within Lean. At p = 1
the exclusion of virtually cyclic groups suffices. For 1 < p < ∞ no growth
or group-type hypothesis is required. All lengths in the applications below
are certified by actual word balls in the indicated alphabet.
-/
noncomputable section
namespace MW
open Real Overlap FC Finset Filter MeasureTheory
open scoped ENNReal Pointwise Classical

variable {G Ω : Type*} [Group G] [Fintype Ω] {μ : Law Ω} {step : Ω → G}
  {p : ℝ≥0∞} {θ : ℝ}

section
variable [DecidableEq G]

def theta (G : Type*) [Group G] [DecidableEq G] : ℝ :=
  if Nonamenable G then 1 else 1/3

theorem theta_pos (G : Type*) [Group G] [DecidableEq G] : 0 < theta G := by
  unfold theta
  split <;> norm_num

theorem Generates.projected (hg : Generates μ step) : Generates μ (proj G ∘ step) := by
  apply top_unique
  rw [← FC.closure_image_top (φ := proj G) FC.onto
    (show Subgroup.closure ((HeatTransfer.push μ step).S : Set G) = ⊤ from hg)]
  apply Subgroup.closure_mono
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  exact mem_image_of_mem _ ha

theorem actual_metric (hg : Generates μ step) (hw : ∀ i, 0 < μ.w i) :
    ∃ (L : G → ℕ) (D : ℕ), Length L ∧ (∀ i, L (step i) ≤ 1) ∧ Balls L D ∧
      ∀ g n, L g ≤ n ↔ g ∈ wordBall step n := by
  obtain ⟨h1,hs,hgen⟩ := hg.hull
  obtain ⟨L,hL,hst,hb,hr⟩ := HeatTransfer.word_length_power h1 hs hgen
  have hw' (i : Ω) : L (step i) ≤ 1 :=
    hst _ (mem_insert_of_mem (mem_union_left _
      (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hw i⟩))))
  let S := HeatTransfer.symmetric (HeatTransfer.push μ step)
  have he (n : ℕ) (x : G) (hx : x ∈ S^n) : x ∈ wordBall step n := by
    induction n generalizing x with
    | zero =>
      simp at hx
      exact ⟨[],by simp [hx],by simp,by simp⟩
    | succ n ih =>
      rw [pow_succ'] at hx
      obtain ⟨s,h, y,hy,rfl⟩ := mem_mul.mp hx
      obtain ⟨l,rfl,hl,hh⟩ := ih _ hy
      rcases mem_insert.mp h with rfl | h
      · exact ⟨l,(one_mul _).symm,by omega,hh⟩
      have hletter : ∃ i : Ω, s = step i ∨ s = (step i)⁻¹ := by
        rcases mem_union.mp h with h | h
        · obtain ⟨i,_,rfl⟩ := mem_image.mp h
          exact ⟨i,.inl rfl⟩
        obtain ⟨z,hz,rfl⟩ := mem_inv.mp h
        obtain ⟨i,_,rfl⟩ := mem_image.mp hz
        exact ⟨i,.inr rfl⟩
      refine ⟨s :: l,rfl,by simpa,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hletter
      exact hh z hz
  exact ⟨L,_,hL,hw',hb,fun g n => ⟨fun h => he n g
    (pow_subset_pow_right h1 h (hr g)), fun h => hL.on_ball hw' n h⟩⟩

end


variable [DecidableEq G] [Fact (1 ≤ p)]

/-- The endpoint exclusion is relevant only when p is one. -/
theorem quantitative (hp : 1 ≤ p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hg : Generates μ step) (hw : ∀ i, 0 < μ.w i)
    (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G) :
    LpConclusion μ step (theta G) := by
  have h := (hasLpClass_iff hp).mpr hne
  unfold theta
  split
  · next ha => exact theorem_two_expansion h hp hg hw (ha.expansion hg)
  rcases hn with hp' | hn
  · exact theorem_two h hp' hg hw
  have : Group.FG G := Group.fg_iff'.mpr ⟨_,(HeatTransfer.push μ step).S,rfl,hg⟩
  exact theorem_two_all h hp hg hw hn

/-- Strengthening of Theorem 2 with the virtually cyclic exception. -/
theorem theorem2_strong (hp : 1 ≤ p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hg : Generates μ step) (hw : ∀ i, 0 < μ.w i)
    (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G) :
    UniformResult μ step (theta G) :=
  (quantitative hp hne hg hw hn).uniform (theta_pos G).le

/-- Theorem 2, all times. Generation by the finite alphabet supplies finite generation. -/
theorem theorem2 (hp : 1 ≤ p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hg : Generates μ step) (hw : ∀ i, 0 < μ.w i)
    (hn : ¬Group.IsVirtuallyNilpotent G) : UniformResult μ step (theta G) :=
  theorem2_strong hp hne hg hw (.inr (fun _ => hn Group.IsVirtuallyCyclic.isVirtuallyNilpotent))

theorem LpConclusion.metric (h : LpConclusion μ step θ)
    (hg : Generates μ step) (hw : ∀ i, 0 < μ.w i) :
    ∃ (L : Q G → ℕ) (D : ℕ), Length L ∧ (∀ i, L (proj G (step i)) ≤ 1) ∧ Balls L D ∧
      (∀ g n, L g ≤ n ↔ g ∈ wordBall (proj G ∘ step) n) ∧
      PolynomialRisk μ (proj G ∘ step) L θ := by
  obtain ⟨L,D,hL,hs,hb,hm⟩ := actual_metric hg.projected hw
  obtain ⟨_,_,len,_,hl,hst,_,C,R,d,hC,hR,hr⟩ := h
  refine ⟨L,D,hL,hs,hb,hm,C,R,d,hC,hR,?_⟩
  filter_upwards [hr] with n hn
  exact fun k m T A ha => hn k m T A (fun x hx =>
    hl.on_ball (step:=proj G ∘ step) hst T ((hm x T).mp (ha _ hx)))


/-- Corollaries 3 and 10 together at the precise exponent. The word metric
on the quotient is realized in the projected walk alphabet. -/
theorem quantitative_scales (hp : 1 ≤ p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hg : Generates μ step) (hw : ∀ i, 0 < μ.w i)
    (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G) :
    let a := theta G
    ∃ (L : Q G → ℕ), (∀ g n, L g ≤ n ↔ g ∈ wordBall (proj G ∘ step) n) ∧
    (∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
      ∀ {I : Type*} [Fintype I] [DecidableEq I] (m n : ℕ) (z : Q G)
        (w : List (Letter (Q G) I)),
      w ≠ [] → w.IsChain Linked → WordAtoms.total L z w ≤ m → ∀ t : Q G,
      ((μ.iid (Fin n)).iid I).pr (fun ω =>
        read (fun i => proj G (walk step (ω i) n)) z w = t) ≤
          C * (2+(m:ℝ))^C * exp (-(c*(n:ℝ)^a))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ {I : Type*} [Fintype I] (m : ℕ) (u : Mixed.FP (Q G) I),
      u ∈ Mixed.Ball L m → u ≠ 1 → ∃ X : I → Q G, Mixed.subst X u ≠ 1 ∧
      ∀ i, (L (X i):ℝ) ≤ C * (log (2+m))^a⁻¹) ∧
    (∀ (I : Type*) [Fintype I], ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ∃ X : I → Q G,
      (∀ i, (L (X i):ℝ) ≤ C*(m:ℝ)^a⁻¹) ∧
      (∀ g, Mixed.subst X (Monoid.Coprod.inl g) = g) ∧
      Set.InjOn (Mixed.subst X) (Mixed.Ball L m) ∧
      (∀ u ∈ Mixed.Ball L m, u ≠ 1 → Mixed.subst X u ≠ 1) ∧
      (∀ u ∈ Mixed.Ball L m, (L (Mixed.subst X u):ℝ) ≤ C*(m:ℝ)^(1+a⁻¹))) := by
  obtain ⟨L,_,hl,hs,hB,hm,hr⟩ := (quantitative hp hne hg hw hn).metric hg hw
  refine ⟨L,hm,?_,WordAtoms.individual hr hl hs (theta_pos G),
    fun I _ => WordAtoms.simultaneous hr hl hs (theta_pos G) hB I⟩
  obtain ⟨C,c,d,hC,hc,H⟩ := WordAtoms.atom_spelling hr hl hs (theta_pos G)
  refine ⟨C+d,c,by positivity,hc,?_⟩
  intro I _ _ m n z w hw hred ht t
  simp_rw [map_walk]
  refine (H m n z w hw hred ht t).trans ?_
  rw [← Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (by simp) (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
      (by positivity) (by positivity)) (exp_pos _).le


section
variable {Λ : Type*} [MeasurableSpace Λ] {P : Measure Λ} {k : ℕ}
    {Y : Λ → ℕ → Fin k → Q G} {D : Q G → ℕ} {C s : ℝ}

/-- Almost sure convergence in trace without any rapid decay assumption. -/
theorem paper_trace (hp : 1 ≤ p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hg : Generates μ step) (hw : ∀ i, 0 < μ.w i)
    (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G)
    (hy : Coupled P μ (proj G ∘ step) Y) :
    ∀ᵐ ω ∂P, ExactTrace (Y ω) :=
  (quantitative hp hne hg hw hn).exactTrace (theta_pos G) hy

/-- Almost sure joint norm and trace convergence under rapid decay. -/
theorem paper_unitaries (hp : 1 ≤ p.toReal) (hne : Nontrivial (ReducedLp G p))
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
theorem paper_orders (hp : 1 ≤ p.toReal) (hne : Nontrivial (ReducedLp G p))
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
  theorem16 ((hasLpClass_iff hp).mpr hne) hp hg (ha.expansion hg)

end Order
end MW
