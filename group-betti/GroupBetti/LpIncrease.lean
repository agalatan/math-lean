-- group-betti/GroupBetti/LpIncrease.lean
import GroupBetti.ReducedLp
import GroupBetti.LpLarge

/-! # Persistence of real regular cohomology under increasing the exponent

Vertex expansion yields a quantitative lower bound in every finite
ℓᵖ norm, including ℓ¹. A Cauchy argument closes the coboundary range.
Soft truncation then detects the same nonzero class at every larger
finite exponent. -/

namespace GroupBetti.MW
open HeatTransfer Filter Finset
open scoped ENNReal Pointwise Topology
noncomputable section

variable {G : Type*} [Group G] {S : Finset G} {p q : ℝ≥0∞}

section
variable [Fact (1 ≤ q)]

/-- Direct power-sum Poincaré inequality from vertex expansion. -/
theorem lp_gap_power [DecidableEq G] (hq : 0 < q.toReal) (he : Hilbert.Expands S) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ v : Seq G q,
      κ * ‖v‖^q.toReal ≤ ∑ s ∈ S, ‖v - lpRegular G q s v‖^q.toReal := by
  obtain ⟨ε,hε,h⟩ := he
  let δ := ε/2
  have hd : 0 < δ := half_pos hε
  obtain ⟨B,hB,hpoint⟩ := HeatTransfer.two_term hq hd
  refine ⟨δ/B,by positivity,?_⟩
  intro v
  let f (x : G) := ‖v x‖^q.toReal
  let D (s : G) := v - lpRegular G q s v
  let g (x : G) := (1+δ)*f x + B*(∑ s ∈ S, ‖D s x‖^q.toReal)
  have hf : HasSum f (‖v‖^q.toReal) := lp.hasSum_norm hq v
  have hg : HasSum g ((1+δ)*‖v‖^q.toReal + B*(∑ s ∈ S, ‖D s‖^q.toReal)) :=
    (hf.mul_left _).add ((hasSum_sum (s := S) (f := fun s x => ‖D s x‖^q.toReal)
      (a := fun s => ‖D s‖^q.toReal) (fun s _ => lp.hasSum_norm hq (D s))).mul_left _)
  have hfg (s : G) (hs : s ∈ S) (x : G) : f x ≤ g (s*x) := by
    refine (hpoint (v x) (v (s*x))).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hB.le))
    have ha : ‖v x - v (s*x)‖ = ‖D s (s*x)‖ := by
      change ‖v x - v (s*x)‖ = ‖v (s*x) - lpRegular G q s v (s*x)‖
      rw [lpRegular_apply, inv_mul_cancel_left]
      exact norm_sub_rev _ _
    rw [ha]
    exact single_le_sum (f := fun t => ‖D t (s*x)‖^q.toReal)
      (fun t _ => Real.rpow_nonneg (norm_nonneg _) _) hs
  have ht : Tendsto (fun A : Finset G => (1+ε) * ∑ x ∈ A, f x)
      atTop (𝓝 ((1+ε) * ‖v‖^q.toReal)) := hf.const_mul _
  have hb : (1+ε) * ‖v‖^q.toReal ≤
      (1+δ)*‖v‖^q.toReal + B*(∑ s ∈ S, ‖D s‖^q.toReal) := by
    refine le_of_tendsto ht (Eventually.of_forall fun A => ?_)
    refine (Hilbert.layer_bound h A f g (fun x _ => by unfold f; positivity)
      (fun s hs x _ => hfg s hs x)).trans ?_
    exact (hg.summable.sum_le_tsum (S*A) (fun x _ => by unfold g f; positivity)).trans_eq hg.tsum_eq
  change δ / B * ‖v‖^q.toReal ≤ ∑ s ∈ S, ‖D s‖^q.toReal
  rw [div_mul_eq_mul_div, div_le_iff₀ hB]
  unfold δ at hb ⊢
  linarith


/-- Closedness in the topology of simultaneous approximation on all
finite tests. The approximants are indexed by tests and accuracies,
so no countability or generation hypothesis is required. -/
theorem lp_inner_of_almostInner [DecidableEq G] (hq : 0 < q.toReal) (he : Hilbert.Expands S)
    {B : G → G → ℝ} (hB : ∀ g, Memℓp (B g) q) (ha : AlmostInner q B) :
    ∃ v : G → ℝ, Memℓp v q ∧ ∀ g x, B g x = v x - v (g⁻¹*x) := by
  obtain ⟨κ,hκ,hgap⟩ := lp_gap_power hq he
  let δ (n : ℕ) := 1 / ((n:ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have hd : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose v hv he' using fun i : Finset G × ℕ => ha i.1 (δ i.2) (hδ i.2)
  let w (i : Finset G × ℕ) : Seq G q := ⟨v i,hv i⟩
  let b (g : G) : Seq G q := ⟨B g,hB g⟩
  have herr (i : Finset G × ℕ) (g : G) (hg : g ∈ i.1) :
      ‖b g - (w i - lpRegular G q g (w i))‖ < δ i.2 := by
    apply (Real.rpow_lt_rpow_iff (norm_nonneg _) (hδ _).le hq).mp
    rw [lp.norm_rpow_eq_tsum hq]
    exact he' i g hg
  have hw : CauchySeq w := by
    refine Metric.cauchySeq_iff.mpr (fun ε hε => ?_)
    have ht : Tendsto (fun n => (S.card:ℝ) * (δ n + δ n)^q.toReal) atTop (𝓝 0) := by
      have h := (Real.continuous_rpow_const hq.le).continuousAt.tendsto.comp (hd.add hd)
      simpa only [Function.comp_apply,add_zero,Real.zero_rpow hq.ne',mul_zero] using
        h.const_mul (S.card:ℝ)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually_lt_const
      (show 0 < κ * ε^q.toReal by positivity))
    refine ⟨(S,N),fun i hi j hj => ?_⟩
    rw [dist_eq_norm]
    apply (Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le hq).mp
    apply lt_of_mul_lt_mul_left _ hκ.le
    refine (hgap _).trans_lt ?_
    have hstep (s : G) (hs : s ∈ S) :
        ‖(w i - w j) - lpRegular G q s (w i - w j)‖ ≤ δ i.2 + δ j.2 := by
      let T := lpRegular G q s
      have h := norm_sub_le (b s - (w i - T (w i))) (b s - (w j - T (w j)))
      change ‖(w i - w j) - T (w i - w j)‖ ≤ _
      rw [← norm_neg, map_sub, show -(w i - w j - (T (w i) - T (w j))) =
        (b s - (w i - T (w i))) - (b s - (w j - T (w j))) by abel]
      exact h.trans (add_le_add (herr i s (hi.1 hs)).le (herr j s (hj.1 hs)).le)
    have hmin : (S.card:ℝ) * (δ i.2 + δ j.2)^q.toReal < κ * ε^q.toReal := by
      rcases le_total (δ i.2) (δ j.2) with hij | hij
      · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
          (add_nonneg (hδ _).le (hδ _).le) (add_le_add hij le_rfl) hq.le) (by positivity))
          (hN j.2 hj.2)
      · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
          (add_nonneg (hδ _).le (hδ _).le) (add_le_add le_rfl hij) hq.le) (by positivity))
          (hN i.2 hi.2)
    refine lt_of_le_of_lt ?_ hmin
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun s hs => Real.rpow_le_rpow (norm_nonneg _) (hstep s hs) hq.le
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete hw
  refine ⟨u, u.property, fun g x => ?_⟩
  have hb : Tendsto (fun i => w i - lpRegular G q g (w i)) atTop (𝓝 (b g)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hd.eventually_lt_const hε)
    apply eventually_atTop.mpr
    refine ⟨({g},N), fun i hi => ?_⟩
    rw [dist_comm,dist_eq_norm]
    exact (herr i g (hi.1 (mem_singleton_self _))).trans (hN i.2 hi.2)
  have eq := tendsto_nhds_unique hb (hu.sub (((lpRegular G q g).continuous.tendsto u).comp hu))
  exact congrArg (fun z : Seq G q => z x) eq
end

/-- Injectivity on reduced classes in coordinate form. -/
theorem lp_trivial_of_larger [DecidableEq G] (hp : 1 ≤ p.toReal) (hq : p.toReal < q.toReal)
    (he : Hilbert.Expands S) {B : G → G → ℝ} (hm : ∀ g, Memℓp (B g) p)
    (ha : AlmostInner q B) : AlmostInner p B := by
  have hp0 : 0 < p.toReal := zero_lt_one.trans_le hp
  have hq0 := hp0.trans hq
  have hpt := (ENNReal.toReal_pos_iff.mp hp0).2.ne
  have hqt := (ENNReal.toReal_pos_iff.mp hq0).2.ne
  have hpq := (ENNReal.toReal_le_toReal hpt hqt).mp hq.le
  have : Fact (1 ≤ q) := ⟨(ENNReal.toReal_le_toReal ENNReal.one_ne_top hqt).mp
    (by rw [ENNReal.toReal_one]; exact hp.trans hq.le)⟩
  obtain ⟨v,hv,hB⟩ := lp_inner_of_almostInner hq0 he
    (fun g => (hm g).of_exponent_ge hpq) ha
  exact almostInner_of_potential hp0 hq0 hv hB hm

/-- Upward persistence of a nonzero reduced regular class on every group
with an expanding finite set. This includes p = 1. -/
theorem HasLpClass.increase [DecidableEq G] (h : HasLpClass G p) (hp : 1 ≤ p.toReal)
    (hq : p.toReal < q.toReal) (he : Hilbert.Expands S) : HasLpClass G q := by
  obtain ⟨B,hB,hm,hn⟩ := h
  have hp0 : 0 < p.toReal := zero_lt_one.trans_le hp
  have hpq := (ENNReal.toReal_le_toReal (ENNReal.toReal_pos_iff.mp hp0).2.ne
    (ENNReal.toReal_pos_iff.mp (hp0.trans hq)).2.ne).mp hq.le
  exact ⟨B,hB,fun g => (hm g).of_exponent_ge hpq,
    fun ha => hn (lp_trivial_of_larger hp hq he hm ha)⟩

end
end GroupBetti.MW
