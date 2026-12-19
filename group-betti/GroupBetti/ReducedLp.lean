-- group-betti/GroupBetti/ReducedLp.lean
import GroupBetti.General

/-! # The real topological reduced cohomology quotient

The regular action is a homomorphism to linear isometric automorphisms
of the actual Banach space. The topology on cocycles is the subspace
topology from pointwise convergence in norm, hence uniform convergence
on finite sets. For finite p ≥ 1 we identify the zero class exactly
with the pointwise power-sum criterion used in the probability estimates.
-/

noncomputable section
namespace MW
open HeatTransfer Filter
open scoped ENNReal Topology

variable {G : Type*} [Group G] {p : ℝ≥0∞} [Fact (1 ≤ p)]

private def lpTranslate (g : G) (v : Seq G p) : Seq G p :=
  ⟨fun x => v (g⁻¹*x), by
    by_cases ht : p = ∞
    · subst p
      apply memℓp_infty
      obtain ⟨C,hC⟩ := memℓp_infty_iff.mp v.property
      refine ⟨C,?_⟩
      rintro _ ⟨x,rfl⟩
      exact hC ⟨g⁻¹*x,rfl⟩
    · have h0 := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le
        (show 1 ≤ p from Fact.out))) ht
      exact (memℓp_gen_iff h0).mpr
        (((Equiv.mulLeft g⁻¹).summable_iff).mpr ((lp.memℓp v).summable h0))⟩

private theorem lpTranslate_apply (g : G) (v : Seq G p) (x : G) :
    lpTranslate g v x = v (g⁻¹*x) := rfl

private def lpIso (g : G) : Seq G p ≃ₗᵢ[ℝ] Seq G p where
  toFun := lpTranslate g
  invFun := lpTranslate g⁻¹
  left_inv v := by
    apply lp.ext
    funext x
    simp [lpTranslate_apply]
  right_inv v := by
    apply lp.ext
    funext x
    simp [lpTranslate_apply]
  map_add' v w := by apply lp.ext; rfl
  map_smul' t v := by apply lp.ext; rfl
  norm_map' v := by
    by_cases ht : p = ∞
    · subst p
      rw [lp.norm_eq_ciSup,lp.norm_eq_ciSup v]
      exact (Equiv.mulLeft g⁻¹).iSup_comp (g:=fun x => ‖v x‖)
    have h0 := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le
      (show 1 ≤ p from Fact.out))) ht
    rw [lp.norm_eq_tsum_rpow h0,lp.norm_eq_tsum_rpow h0 v]
    congr 1
    exact (Equiv.mulLeft g⁻¹).tsum_eq (fun x => ‖v x‖ ^ p.toReal)

/-- Translation on real ℓᵖ. -/
def lpRegular (G : Type*) [Group G] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    G →* (Seq G p ≃ₗᵢ[ℝ] Seq G p) where
  toFun := lpIso
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro v
    apply lp.ext
    funext x
    change lpTranslate (1:G) v x = _
    simp [lpTranslate_apply]
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    intro v
    apply lp.ext
    funext x
    change lpTranslate (g*h) v x = lpTranslate g (lpTranslate h v) x
    simp [lpTranslate_apply,mul_assoc]

@[simp] theorem lpRegular_apply (g : G) (v : Seq G p) (x : G) :
    lpRegular G p g v x = v (g⁻¹*x) := rfl

/-- Crossed homomorphisms into the regular representation. -/
def lpCocycles (G : Type*) [Group G] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℝ (G → Seq G p) where
  carrier := {b | ∀ g h : G, b (g*h) = b g + lpRegular G p g (b h)}
  zero_mem' := by intro g h; simp
  add_mem' := by
    intro b c hb hc g h
    simp only [Pi.add_apply, hb g h, hc g h, map_add]
    abel
  smul_mem' := by
    intro r b hb g h
    simp only [Pi.smul_apply,hb g h,smul_add,map_smul]

/-- Every coboundary is a cocycle, with the fixed-point sign convention. -/
def lpCoboundary (G : Type*) [Group G] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Seq G p →ₗ[ℝ] lpCocycles G p where
  toFun v := ⟨fun g => v - lpRegular G p g v, by
    intro g h
    dsimp only
    rw [map_mul,map_sub]
    change v - lpRegular G p g (lpRegular G p h v) = _
    abel⟩
  map_add' v w := by
    apply Subtype.ext
    funext g
    change v + w - lpRegular G p g (v + w) =
      v - lpRegular G p g v + (w - lpRegular G p g w)
    rw [map_add]
    abel
  map_smul' r v := by
    apply Subtype.ext
    funext g
    change r • v - lpRegular G p g (r • v) = r • (v - lpRegular G p g v)
    rw [map_smul,smul_sub]

/-- The quotient of cocycles by the closure of coboundaries. -/
abbrev ReducedLp (G : Type*) [Group G] (p : ℝ≥0∞) [Fact (1 ≤ p)] :=
  lpCocycles G p ⧸ (LinearMap.range (lpCoboundary G p)).topologicalClosure

theorem mem_lpCocycles (b : G → Seq G p) :
    b ∈ lpCocycles G p ↔ Cocycle (fun g x => b g x) := by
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

end MW
