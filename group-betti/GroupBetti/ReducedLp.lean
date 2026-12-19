-- group-betti/GroupBetti/ReducedLp.lean
import GroupBetti.Statement.Cohomology
import GroupBetti.General

/-! # The real topological reduced cohomology quotient

The regular action is a homomorphism to linear isometric automorphisms
of the actual Banach space. The topology on cocycles is the subspace
topology from pointwise convergence in norm, hence uniform convergence
on finite sets. For finite p ≥ 1 we identify the zero class exactly
with the pointwise power-sum criterion used in the probability estimates.
-/

noncomputable section
namespace GroupBetti.MW
open HeatTransfer Filter
open scoped ENNReal Topology

variable {G : Type*} [Group G] {p : ℝ≥0∞} [Fact (1 ≤ p)]

@[simp] theorem lpRegular_apply (g : G) (v : Seq G p) (x : G) :
    lpRegular G p g v x = v (g⁻¹*x) := rfl

theorem mem_lpCocycles (b : G → Seq G p) :
    b ∈ lpCocycles G p ↔ RegularCocycle (fun g x => b g x) := by
  constructor
  · intro h g k x
    exact congrArg (fun v : Seq G p => v x) (h g k)
  · intro h g k
    exact lp.ext (funext (h g k))

theorem lp_class_zero_iff (hp : 0 < p.toReal) (c : lpCocycles G p) :
    (Submodule.Quotient.mk c : ReducedLp G p) = 0 ↔
      AlmostInner p (fun g x => c.val g x) := by
  classical
  rw [Submodule.Quotient.mk_eq_zero]
  change c ∈ closure (LinearMap.range (lpCoboundary G p) : Set (lpCocycles G p)) ↔ _
  have hn (g : G) (v : Seq G p) :
      ‖c.val g - (lpCoboundary G p v).val g‖ ^ p.toReal =
        ∑' x, ‖c.val g x - (v x - v (g⁻¹*x))‖ ^ p.toReal :=
    lp.norm_rpow_eq_tsum hp _
  constructor
  · intro hc T ε hε
    have hf : ∀ᶠ u in 𝓝 c, ∀ t ∈ T, ‖c.val t - u.val t‖ < ε := by
      refine (Finset.eventually_all T).mpr ?_
      intro t _
      have ht : Continuous (fun u : lpCocycles G p => u.val t) :=
        (continuous_apply t).comp continuous_subtype_val
      apply ((tendsto_const_nhds (x:=c.val t)).sub (ht.tendsto c)).norm.eventually_lt_const
      simpa
    obtain ⟨_,⟨v,rfl⟩,hv⟩ := ((mem_closure_iff_frequently.mp hc).and_eventually hf).exists
    refine ⟨v,v.property,fun g hg => ?_⟩
    rw [← hn g v]
    exact Real.rpow_lt_rpow (norm_nonneg _) (hv g hg) hp
  · intro h
    let δ (n : ℕ) := 1 / ((n:ℝ) + 1)
    have hδ (n : ℕ) : 0 < δ n := by unfold δ; positivity
    choose v hv he using fun i : Finset G × ℕ => h i.1 (δ i.2) (hδ i.2)
    let w (i : Finset G × ℕ) : Seq G p := ⟨v i,hv i⟩
    have ht : Tendsto (fun i => lpCoboundary G p (w i)) atTop (𝓝 c) := by
      apply tendsto_subtype_rng.mpr
      apply tendsto_pi_nhds.mpr
      intro g
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      have hlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      obtain ⟨n,hn'⟩ := eventually_atTop.mp (hlim.eventually_lt_const hε)
      apply eventually_atTop.mpr
      refine ⟨({g},n),fun i hi => ?_⟩
      rw [dist_comm,dist_eq_norm]
      refine lt_trans ?_ (hn' i.2 hi.2)
      apply (Real.rpow_lt_rpow_iff (norm_nonneg _) (hδ i.2).le hp).mp
      rw [hn g (w i)]
      exact he i g (hi.1 (Finset.mem_singleton_self g))
    exact mem_closure_of_tendsto ht (Eventually.of_forall fun i => ⟨w i,rfl⟩)

/-- The coordinate formulation detects exactly the nonzero topological
quotient. This includes the endpoint p = 1. -/
theorem hasLpClass_iff (hp : 1 ≤ p.toReal) :
    HasLpClass G p ↔ Nontrivial (ReducedLp G p) := by
  have hp0 : 0 < p.toReal := by linarith
  constructor
  · rintro ⟨b,hb,hm,hn⟩
    let c : lpCocycles G p := ⟨fun g => ⟨b g,hm g⟩,(mem_lpCocycles _).mpr hb⟩
    exact ⟨(Submodule.Quotient.mk c : ReducedLp G p),0,mt (lp_class_zero_iff hp0 c).mp hn⟩
  · intro h
    obtain ⟨x,hx⟩ := (nontrivial_iff_exists_ne (0 : ReducedLp G p)).mp h
    obtain ⟨c,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨fun g x => c.val g x,(mem_lpCocycles _).mp c.property,
      fun g => (c.val g).property,mt (lp_class_zero_iff hp0 c).mpr hx⟩

theorem reducedLp_subsingleton_iff (hp : 1 ≤ p.toReal) :
    Subsingleton (ReducedLp G p) ↔ ¬ HasLpClass G p := by
  rw [hasLpClass_iff hp,← not_subsingleton_iff_nontrivial,not_not]

end GroupBetti.MW
