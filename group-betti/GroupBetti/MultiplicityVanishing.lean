-- group-betti/GroupBetti/MultiplicityVanishing.lean
import GroupBetti.Global
import GroupBetti.LpLocal
import GroupBetti.Statement

/-! # Arbitrary Hilbert multiplicity and single-row tests under group laws

Scalar pairing reduces `S`-harmonic `ℓ²(H, E)`-cocycles on finitely generated
subgroups to scalar `ℓ²(H, ℝ)`-cocycles, while orbit restriction upgrades
finitely generated subgroups to arbitrary groups without coset choices or
countability hypotheses. Combined with scalar vanishing at `p = 2`, every group
satisfying a nontrivial ordinary law has vanishing reduced first cohomology in
`ℓ²(G, E)` for every complete real inner product space `E` (including `ℂ`),
closedness under nonamenability, a fixed-point-or-Følner dichotomy, and
annihilation of harmonic cocycles in arbitrary orthogonal representations along
any single square-summable matrix-coefficient row. -/

noncomputable section

namespace GroupBetti.Hilbert
open Filter Finset
open scoped ENNReal lp RealInnerProductSpace Topology Pointwise

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {π : Rep G E} {b : G → E} {S : Finset G}

/-- If every `S`-harmonic cocycle vanishes, then every cocycle is almost inner. -/
theorem almostInner_of_harmonic [CompleteSpace E] (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hvan : ∀ c : G → E, Cocycle π c → ∑ s ∈ S, c s = 0 → ∀ g, c g = 0)
    (hb : Cocycle π b) : AlmostInner π b := by
  obtain ⟨c, hc, hsum, ha⟩ := exists_harmonic S hsym hgen hb
  have he : c = 0 := funext (hvan c hc hsum)
  rwa [he, sub_zero] at ha

private theorem inner_of_gap [CompleteSpace E]
    (hgap : ∃ κ : ℝ, 0 < κ ∧ ∀ f : E, κ * ‖f‖ ≤ ∑ s ∈ S, ‖f - π s f‖)
    (ha : AlmostInner π b) : IsInner π b := by
  classical
  obtain ⟨κ, hκ, hgap⟩ := hgap
  let δ := fun n : ℕ ↦ 1 / ((n : ℝ) + 1)
  have hd : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose v hv using fun i : Finset G × ℕ ↦ ha i.1 (δ i.2) (by dsimp [δ]; positivity)
  have hvC : CauchySeq v := by
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    have ht : Tendsto (fun n ↦ (S.card : ℝ) * (δ n + δ n)) atTop (𝓝 0) := by
      simpa using (hd.add hd).const_mul (S.card : ℝ)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (mul_pos hκ hε)))
    refine ⟨(S, N), fun i hi j hj ↦ ?_⟩
    rw [dist_eq_norm]
    apply lt_of_mul_lt_mul_left _ hκ.le
    refine (hgap _).trans_lt ?_
    have hstep (s : G) (hs : s ∈ S) :
        ‖(v i - v j) - π s (v i - v j)‖ ≤ δ i.2 + δ j.2 := by
      have h := norm_sub_le (b s - (v i - π s (v i))) (b s - (v j - π s (v j)))
      rw [← norm_neg, map_sub, show -(v i - v j - (π s (v i) - π s (v j))) =
        (b s - (v i - π s (v i))) - (b s - (v j - π s (v j))) by abel]
      exact h.trans (add_le_add (hv i s (hi.1 hs)).le (hv j s (hj.1 hs)).le)
    refine (Finset.sum_le_sum hstep).trans_lt ?_
    rw [sum_const, nsmul_eq_mul]
    linarith [hN i.2 hi.2, hN j.2 hj.2]
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hvC
  refine ⟨p, fun g ↦ ?_⟩
  have hbg : Tendsto (fun i ↦ v i - π g (v i)) atTop (𝓝 (b g)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hd.eventually (gt_mem_nhds hε))
    refine eventually_atTop.2 ⟨({g}, N), fun i hi ↦ ?_⟩
    rw [dist_comm, dist_eq_norm]
    exact (hv i g (hi.1 (Finset.mem_singleton_self g))).trans (hN i.2 hi.2)
  exact tendsto_nhds_unique hbg (hp.sub (((π g).continuous.tendsto p).comp hp))

/-- Vertex expansion upgrades almost inner `ℓ²(G, E)`-cocycles to inner ones. -/
theorem expanding_inner [DecidableEq G] [CompleteSpace E] (he : Expands S)
    {c : G → ℓ²(G, E)} (ha : AlmostInner (leftRegular G E) c) :
    IsInner (leftRegular G E) c := by
  have hs : S.Nonempty := by
    by_contra hn
    obtain ⟨ε, _, h⟩ := he
    have hz := h {1}
    simp [Finset.not_nonempty_iff_eq_empty.mp hn] at hz
    linarith
  exact inner_of_gap (regular_gap hs he) ha

private def orbitMap (H : Subgroup G) (t : G) : ℓ²(G, E) →ₗ[ℝ] ℓ²(H, E) where
  toFun x := ⟨fun i ↦ x (i.val * t), by
    have hpos : 0 < (2 : ℝ≥0∞).toReal := by rw [ENNReal.toReal_ofNat]; positivity
    refine (memℓp_gen_iff hpos).mpr ?_
    have hi : Function.Injective (fun i : H ↦ i.val * t) :=
      fun _ _ he ↦ Subtype.ext (mul_right_cancel he)
    exact ((lp.memℓp x).summable hpos).comp_injective hi⟩
  map_add' _ _ := by apply lp.ext; rfl
  map_smul' _ _ := by apply lp.ext; rfl

private theorem almostInner_restrict [CompleteSpace E] (H : Subgroup G) [Group.FG H]
    (hH : ∀ c : H → ℓ²(H, E), Cocycle (leftRegular H E) c → AlmostInner (leftRegular H E) c)
    {c : H → ℓ²(G, E)} (hc : Cocycle ((leftRegular G E).comp H.subtype) c) :
    AlmostInner ((leftRegular G E).comp H.subtype) c := by
  obtain ⟨T, _, hsym, hgen⟩ := exists_symmetric_generators H
  refine almostInner_of_harmonic T hsym hgen ?_ hc
  intro d hd hsum g
  apply lp.ext
  funext t
  let L : ℓ²(G, E) →ₗ[ℝ] ℓ²(H, E) := orbitMap H t
  have hd' : Cocycle (leftRegular H E) (fun x ↦ L (d x)) := by
    intro x y
    dsimp only
    rw [hd, map_add]
    congr 1
    apply lp.ext
    funext j
    change d y ((x : G)⁻¹ * ((j : G) * t)) = d y (((x : G)⁻¹ * (j : G)) * t)
    rw [mul_assoc]
  have hs : ∑ x ∈ T, L (d x) = 0 := by rw [← map_sum, hsum, map_zero]
  have hz := harmonic_almostInner_zero T hsym hgen hd' hs (hH _ hd') g
  have ht := congrArg (fun z : ℓ²(H, E) ↦ z 1) hz
  change d g (1 * t) = 0 at ht
  rwa [one_mul] at ht

/-- Local-to-global principle for reduced regular cohomology with arbitrary
Hilbert multiplicity. -/
theorem almostInner_of_fg_subgroups [CompleteSpace E]
    (hloc : ∀ H : Subgroup G, Group.FG H → ∀ c : H → ℓ²(H, E),
      Cocycle (leftRegular H E) c → AlmostInner (leftRegular H E) c)
    {c : G → ℓ²(G, E)} (hc : Cocycle (leftRegular G E) c) :
    AlmostInner (leftRegular G E) c := by
  classical
  intro T ε hε
  let H := Subgroup.closure (↑T : Set G)
  have hfg : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr
    ((Subgroup.fg_iff H).mpr ⟨↑T, rfl, T.finite_toSet⟩)
  let d : H → ℓ²(G, E) := fun x ↦ c x.val
  have hd : Cocycle ((leftRegular G E).comp H.subtype) d := fun x y ↦ hc x.val y.val
  let liftT : T → H := fun x ↦ ⟨x.val, Subgroup.subset_closure x.property⟩
  obtain ⟨v, hv⟩ := almostInner_restrict H (hloc H hfg) hd (T.attach.image liftT) ε hε
  exact ⟨v, fun g hg ↦ hv (liftT ⟨g, hg⟩) (Finset.mem_image_of_mem _ (T.mem_attach _))⟩

private theorem move_coeff (π : Rep G E) (x g : G) (ξ v : E) :
    ⟪π x ξ, π g v⟫ = ⟪π (g⁻¹ * x) ξ, v⟫ := by
  rw [← (π g⁻¹).inner_map_map (π x ξ) (π g v), map_mul, map_inv]
  change ⟪(π g).symm (π x ξ), (π g).symm (π g v)⟫ = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  rfl

private theorem coeff_shift (g : G) {ξ v : E}
    (h : Memℓp (fun x ↦ ⟪π x ξ, v⟫) 2) :
    Memℓp (fun x ↦ ⟪π x ξ, π g v⟫) 2 := by
  simp_rw [move_coeff]
  have hp : 0 < (2 : ℝ≥0∞).toReal := by rw [ENNReal.toReal_ofNat]; positivity
  exact (memℓp_gen_iff hp).mpr ((Equiv.mulLeft g⁻¹).summable_iff.mpr (h.summable hp))

private theorem coeff_propagate (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hb : Cocycle π b) {ξ : E}
    (hξ : ∀ s ∈ S, Memℓp (fun x ↦ ⟪π x ξ, b s⟫) 2)
    (g : G) : Memℓp (fun x ↦ ⟪π x ξ, b g⟫) 2 := by
  have h1 := hb 1 1
  simp at h1
  have hg : g ∈ Subgroup.closure (S : Set G) := by rw [hgen]; exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem g hs => exact hξ g hs
  | one =>
    simp_rw [h1, inner_zero_right]
    exact zero_mem_ℓp'
  | mul g h _ _ hg hh =>
    simp_rw [hb g h, inner_add_right]
    exact hg.add (coeff_shift g hh)
  | inv g _ hg =>
    have hi : b g⁻¹ = -(π g⁻¹ (b g)) :=
      eq_neg_of_add_eq_zero_left (by rw [← hb, inv_mul_cancel, h1])
    simp_rw [hi, inner_neg_right]
    exact (coeff_shift g⁻¹ hg).neg

/-- A single square-summable matrix-coefficient row against generator increments
annihilates any `S`-harmonic cocycle whenever scalar regular `S`-harmonic cocycles vanish. -/
theorem harmonic_coeff_zero (S : Finset G) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hreg : ∀ c : G → ℓ²(G, ℝ), Cocycle (regular G) c → ∑ s ∈ S, c s = 0 → ∀ g, c g = 0)
    (hb : Cocycle π b) (hs : ∑ s ∈ S, b s = 0) {ξ : E}
    (hξ : ∀ s ∈ S, Memℓp (fun x ↦ ⟪π x ξ, b s⟫) 2) :
    ∀ g x : G, ⟪π x ξ, b g⟫ = 0 := by
  let c : G → ℓ²(G, ℝ) := fun g ↦ ⟨fun x ↦ ⟪π x ξ, b g⟫, coeff_propagate hgen hb hξ g⟩
  have hc : Cocycle (regular G) c := by
    intro g h
    apply lp.ext
    funext x
    change ⟪π x ξ, b (g * h)⟫ = ⟪π x ξ, b g⟫ + ⟪π (g⁻¹ * x) ξ, b h⟫
    rw [hb, inner_add_right, move_coeff]
  have hm : ∑ s ∈ S, c s = 0 := by
    apply lp.ext
    funext x
    rw [lp.coeFn_sum, Finset.sum_apply]
    change ∑ s ∈ S, ⟪π x ξ, b s⟫ = (0 : ℝ)
    rw [← inner_sum, hs, inner_zero_right]
  exact fun g x ↦ congrArg (fun z : ℓ²(G, ℝ) ↦ z x) (hreg c hc hm g)

end GroupBetti.Hilbert

namespace GroupBetti.MW
open Hilbert Finset
open scoped ENNReal lp RealInnerProductSpace Pointwise

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def pairMap (v : E) : ℓ²(G, E) →ₗ[ℝ] ℓ²(G, ℝ) where
  toFun u := ⟨fun x ↦ ⟪u x, v⟫, by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by rw [ENNReal.toReal_ofNat]; positivity
    refine (memℓp_gen_iff hp).mpr ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (fun x ↦ ?_) (((lp.memℓp u).summable hp).mul_right (‖v‖ ^ (2 : ℝ≥0∞).toReal))
    rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (norm_inner_le_norm _ _) hp.le⟩
  map_add' a b := by apply lp.ext; funext x; exact inner_add_left (a x) (b x) v
  map_smul' r a := by apply lp.ext; funext x; exact real_inner_smul_left (a x) v r

private theorem leftRegular_almostInner_of_fg_scalar [CompleteSpace E]
    (hloc : ∀ H : Subgroup G, Group.FG H → Subsingleton (ReducedH1 (regular H)))
    {c : G → ℓ²(G, E)} (hc : Cocycle (leftRegular G E) c) :
    AlmostInner (leftRegular G E) c := by
  refine almostInner_of_fg_subgroups (fun H hfg d hd ↦ ?_) hc
  obtain ⟨S, _, hsym, hgen⟩ := exists_symmetric_generators H
  refine almostInner_of_harmonic S hsym hgen (fun f hf hsum g ↦ ?_) hd
  apply lp.ext
  funext x
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  let L := pairMap (G := H) (f g x)
  let fv : H → ℓ²(H, ℝ) := fun h ↦ L (f h)
  have hfv : Cocycle (regular H) fv := by
    intro a b
    dsimp only [fv]
    rw [hf, map_add]
    rfl
  have hsv : ∑ s ∈ S, fv s = 0 := by
    change ∑ s ∈ S, L (f s) = 0
    rw [← map_sum, hsum, map_zero]
  have ha : AlmostInner (regular H) fv :=
    almostInner_of_class_zero hfv ((hloc H hfg).elim _ 0)
  have hz := harmonic_almostInner_zero S hsym hgen hfv hsv ha g
  exact congrArg (fun u : ℓ²(H, ℝ) ↦ u x) hz

private theorem law_almostInner_leftRegular [CompleteSpace E] {I : Type*} [Fintype I]
    {w : FreeGroup I} (hlaw : OrdinaryLaw G w)
    {c : G → ℓ²(G, E)} (hc : Cocycle (leftRegular G E) c) :
    AlmostInner (leftRegular G E) c := by
  obtain ⟨hw, hl⟩ := hlaw
  refine leftRegular_almostInner_of_fg_scalar (fun H _ ↦ ?_) hc
  have hlawH : ∀ X : I → H, FreeGroup.lift X w = 1 := by
    intro X
    apply H.subtype_injective
    have hh := FreeGroup.lift_unique (f := H.subtype ∘ X)
      (H.subtype.comp (FreeGroup.lift X)) (fun i ↦ by simp) (x := w)
    exact hh.trans ((hl (H.subtype ∘ X)).trans (map_one H.subtype).symm)
  exact reducedLp_vanishing_global (G := H) (p := 2) (by norm_num) hw hlawH

/-- Any nontrivial ordinary law kills reduced first cohomology of the left regular
representation with arbitrary complete real Hilbert multiplicity `E`. -/
theorem law_hilbert_regular_zero (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {I : Type*} [Fintype I] {w : FreeGroup I} (hlaw : OrdinaryLaw G w) :
    Subsingleton (ReducedH1 (leftRegular G E)) :=
  reducedH1_zero fun _ hc ↦ law_almostInner_leftRegular hlaw hc

/-- Complex-valued regular reduced first cohomology vanishes under any nontrivial
ordinary law. -/
theorem law_complex_regular_zero {I : Type*} [Fintype I] {w : FreeGroup I}
    (hlaw : OrdinaryLaw G w) :
    Subsingleton (ReducedH1 (leftRegular G ℂ)) :=
  law_hilbert_regular_zero ℂ hlaw

/-- Under nonamenability and a nontrivial ordinary law, every `ℓ²(G, E)`-cocycle
is an actual coboundary. -/
theorem law_hilbert_regular_inner [DecidableEq G] [CompleteSpace E] {I : Type*} [Fintype I]
    {w : FreeGroup I} (hna : Nonamenable G) (hlaw : OrdinaryLaw G w)
    {c : G → ℓ²(G, E)} (hc : Cocycle (leftRegular G E) c) :
    IsInner (leftRegular G E) c := by
  obtain ⟨S, hS⟩ := hna
  exact expanding_inner hS (law_almostInner_leftRegular hlaw hc)

/-- Fixed-point-or-Følner dichotomy for `ℓ²(G, E)`-cocycles under a nontrivial
ordinary law: either the cocycle is inner or every finite test set admits nonempty
finite Følner witnesses of arbitrarily small relative boundary. -/
theorem law_hilbert_fixed_or_folner [DecidableEq G] [CompleteSpace E] {I : Type*} [Fintype I]
    {w : FreeGroup I} (hlaw : OrdinaryLaw G w)
    {c : G → ℓ²(G, E)} (hc : Cocycle (leftRegular G E) c) :
    IsInner (leftRegular G E) c ∨
      ∀ S : Finset G, ∀ ε : ℝ, 0 < ε → ∃ A : Finset G, A.Nonempty ∧
        ((S * A).card : ℝ) < (1 + ε) * (A.card : ℝ) := by
  by_cases hi : IsInner (leftRegular G E) c
  · exact .inl hi
  refine .inr fun S ε hε ↦ ?_
  have hn : ¬Expands S := fun he ↦ hi (law_hilbert_regular_inner ⟨S, he⟩ hlaw hc)
  unfold Expands at hn
  push Not at hn
  obtain ⟨A, hA⟩ := hn ε hε
  refine ⟨A, ?_, hA⟩
  by_contra ha
  rw [Finset.not_nonempty_iff_eq_empty.mp ha, Finset.card_empty, Nat.cast_zero, mul_zero] at hA
  exact (Nat.cast_nonneg _).not_gt hA

/-- Whenever scalar reduced regular `ℓ²`-cohomology vanishes, a single
square-summable matrix-coefficient row on a symmetric generating set `S`
annihilates any `S`-harmonic cocycle in any orthogonal representation. -/
theorem square_row_zero_of_reduced_two {π : Rep G E} {b : G → E} {S : Finset G}
    (hvan : Subsingleton (ReducedLp G 2))
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hb : Cocycle π b) (hh : ∑ s ∈ S, b s = 0) {ξ : E}
    (hξ : ∀ s ∈ S, Memℓp (fun x ↦ ⟪π x ξ, b s⟫) 2) :
    ∀ g x : G, ⟪π x ξ, b g⟫ = 0 :=
  harmonic_coeff_zero S hgen
    (fun _ hc hsc ↦ harmonic_almostInner_zero S hsym hgen hc hsc
      (almostInner_of_class_zero hc (hvan.elim _ 0)))
    hb hh hξ

/-- Under any nontrivial ordinary law, a single square-summable matrix-coefficient
row on a symmetric generating set annihilates any harmonic cocycle. -/
theorem law_square_row_zero {I : Type*} [Fintype I] {w : FreeGroup I}
    {π : Rep G E} {b : G → E} {S : Finset G} (hlaw : OrdinaryLaw G w)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hb : Cocycle π b) (hh : ∑ s ∈ S, b s = 0) {ξ : E}
    (hξ : ∀ s ∈ S, Memℓp (fun x ↦ ⟪π x ξ, b s⟫) 2) :
    ∀ g x : G, ⟪π x ξ, b g⟫ = 0 :=
  square_row_zero_of_reduced_two
    (reducedLp_vanishing_global (G := G) (p := 2) (by norm_num) hlaw.1 hlaw.2)
    hsym hgen hb hh hξ

end GroupBetti.MW
