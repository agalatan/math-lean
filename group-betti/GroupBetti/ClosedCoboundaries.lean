-- group-betti/GroupBetti/ClosedCoboundaries.lean
import GroupBetti.Statement
import GroupBetti.LpIncrease
import GroupBetti.Persistence

/-! # Closed regular coboundaries and sharpness at exponent one

Nonamenability closes the regular `ℓᵖ`-coboundary range for every finite `p ≥ 1`
and excludes virtually cyclic groups, so ordinary and probabilistic laws kill
ordinary regular `H¹(G, λₚ)` across the entire range `1 ≤ p < ∞` with no
exception at `p = 1`. Conversely, every virtually cyclic group satisfies a
nontrivial two-variable law, and every infinite virtually cyclic group carries a
nontrivial reduced regular `ℓ¹`-class via a coset-ray cut. -/

noncomputable section
namespace GroupBetti.MW
open Filter Finset Overlap
open scoped ENNReal Pointwise Classical Topology

variable {G : Type*} [Group G]

private theorem coset_zpow_decomp (H : Subgroup G) {z : H}
    (hz : ∀ y : H, y ∈ Subgroup.zpowers z) (g : G) :
    ∃ m : ℤ, g = (g : G ⧸ H).out * z.val ^ m := by
  let q : G ⧸ H := g
  have hq : q.out⁻¹ * g ∈ H := QuotientGroup.eq.mp (Quotient.out_eq q)
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hz ⟨q.out⁻¹ * g, hq⟩)
  have he : z.val ^ m = q.out⁻¹ * g := congrArg Subtype.val hm
  exact ⟨m, by rw [he, mul_inv_cancel_left]⟩

private theorem fg_of_virtuallyCyclic [Group.IsVirtuallyCyclic G] : Group.FG G := by
  obtain ⟨H, _, _⟩ := Group.IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex G
  obtain ⟨z, hz⟩ := IsCyclic.exists_generator (α := H)
  have : Finite (G ⧸ H) := H.finite_quotient_of_finiteIndex
  let S : Set G := insert z.val (Set.range (Quotient.out : G ⧸ H → G))
  refine Group.fg_iff.mpr ⟨S, ?_, (Set.finite_range _).insert z.val⟩
  apply top_unique
  intro g _
  obtain ⟨m, hm⟩ := coset_zpow_decomp H hz g
  rw [hm]
  exact mul_mem (Subgroup.subset_closure (k := S) (Set.mem_insert_of_mem _ ⟨(g : G ⧸ H), rfl⟩))
    (zpow_mem (Subgroup.subset_closure (k := S) (Set.mem_insert _ _)) m)

/-- Vertex expansion rules out virtually cyclic groups. -/
theorem nonamenable_not_virtuallyCyclic [DecidableEq G] (hna : Nonamenable G) :
    ¬Group.IsVirtuallyCyclic G := by
  intro hv
  obtain ⟨T, ε, hε, hexp⟩ := hna
  obtain ⟨H, _, _, _⟩ := Group.IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex_and_normal G
  obtain ⟨z, hz⟩ := IsCyclic.exists_generator (α := H)
  have : Finite (G ⧸ H) := H.finite_quotient_of_finiteIndex
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let R : Finset G := (univ : Finset (G ⧸ H)).image Quotient.out
  choose kFun hkFun using fun g : G ↦ coset_zpow_decomp H hz g
  let K : ℕ := (T ×ˢ R).sup fun p ↦ (kFun (p.1 * p.2)).natAbs
  let A (M : ℕ) : Finset G :=
    (R ×ˢ Finset.Icc (-(M : ℤ)) M).image fun p ↦ p.1 * z.val ^ p.2
  have hA0 : (1 : ℝ) ≤ (A 0).card := by
    have hm : (1 : G ⧸ H).out * z.val ^ (0 : ℤ) ∈ A 0 :=
      mem_image.mpr ⟨⟨(1 : G ⧸ H).out, 0⟩,
        mem_product.mpr ⟨mem_image_of_mem _ (mem_univ _), by simp⟩, rfl⟩
    exact_mod_cast Finset.card_pos.mpr ⟨_, hm⟩
  have hcard (M : ℕ) : ((A M).card : ℝ) ≤ (R.card : ℝ) * (2 * (M : ℝ) + 1) := by
    have hc : (A M).card ≤ R.card * (2 * M + 1) := by
      refine card_image_le.trans ?_
      rw [card_product, Int.card_Icc]
      exact Nat.mul_le_mul_left _ (by omega)
    exact_mod_cast hc
  have hstep (M : ℕ) : T * A M ⊆ A (M + K) := by
    intro x hx
    obtain ⟨t, ht, y, hy, rfl⟩ := mem_mul.mp hx
    obtain ⟨⟨r, j⟩, hrj, rfl⟩ := mem_image.mp hy
    obtain ⟨hr, hj⟩ := mem_product.mp hrj
    rw [mem_Icc] at hj
    have hk : (kFun (t * r)).natAbs ≤ K :=
      Finset.le_sup (s := T ×ˢ R) (b := (t, r))
        (f := fun p : G × G ↦ (kFun (p.1 * p.2)).natAbs) (mem_product.mpr ⟨ht, hr⟩)
    have htr : t * (r * z.val ^ j) =
        ((t * r : G) : G ⧸ H).out * z.val ^ (kFun (t * r) + j) := by
      conv_lhs => rw [← mul_assoc, hkFun (t * r)]
      rw [mul_assoc, ← zpow_add]
    rw [htr]
    refine mem_image.mpr ⟨⟨((t * r : G) : G ⧸ H).out, kFun (t * r) + j⟩,
      mem_product.mpr ⟨mem_image_of_mem _ (mem_univ _), mem_Icc.mpr ?_⟩, rfl⟩
    omega
  have hpow (n : ℕ) : (1 + ε) ^ n * ((A 0).card : ℝ) ≤ (A (n * K)).card := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : (1 + ε) * ((1 + ε) ^ n * ((A 0).card : ℝ)) ≤
          (1 + ε) * (A (n * K)).card :=
        mul_le_mul_of_nonneg_left ih (by linarith)
      have h2 := (hexp (A (n * K))).trans (Nat.cast_le.mpr (card_le_card (hstep (n * K))))
      rw [Nat.succ_mul, pow_succ', mul_assoc]
      exact h1.trans h2
  let C : ℝ := (R.card : ℝ) * (4 * (K : ℝ) + 1)
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) K])
  let m : ℕ := ⌈(C + 1) / ε ^ 2⌉₊ + 1
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hmC : C + 1 ≤ (m : ℝ) * ε ^ 2 := by
    have hle : (C + 1) / ε ^ 2 ≤ m :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    exact (div_le_iff₀ (sq_pos_of_pos hε)).mp hle
  have hlow : (m : ℝ) ^ 2 * ε ^ 2 ≤ (1 + ε) ^ (m * 2) := by
    have hb : 1 + (m : ℝ) * ε ≤ (1 + ε) ^ m :=
      one_add_mul_le_pow (by linarith) m
    have h0 : 0 ≤ (m : ℝ) * ε := mul_nonneg (by linarith) hε.le
    rw [pow_mul]
    nlinarith
  have hup : (1 + ε) ^ (m * 2) ≤ (m : ℝ) * C := by
    have hp1 : (1 + ε) ^ (m * 2) ≤ (1 + ε) ^ (m * 2) * ((A 0).card : ℝ) :=
      le_mul_of_one_le_right (pow_nonneg (by linarith) _) hA0
    have hp2 := (hp1.trans (hpow (m * 2))).trans (hcard (m * 2 * K))
    refine hp2.trans ?_
    unfold C
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) R.card, Nat.cast_nonneg (α := ℝ) K]
  nlinarith

section ClosedRange
variable [DecidableEq G] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Under nonamenability, the regular `ℓᵖ`-coboundary range is closed for every
finite `p ≥ 1`, including `p = 1`. -/
theorem lpCoboundary_closed (hna : Nonamenable G) (hp : 1 ≤ p.toReal) :
    IsClosed (LinearMap.range (lpCoboundary G p) : Set (lpCocycles G p)) ∧
      (LinearMap.range (lpCoboundary G p)).topologicalClosure =
        LinearMap.range (lpCoboundary G p) := by
  obtain ⟨S, hS⟩ := hna
  have hp0 : 0 < p.toReal := zero_lt_one.trans_le hp
  have hsub : closure (LinearMap.range (lpCoboundary G p) : Set (lpCocycles G p)) ⊆
      (LinearMap.range (lpCoboundary G p) : Set (lpCocycles G p)) := by
    intro c hc
    have hz : (Submodule.Quotient.mk c : ReducedLp G p) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hc
    have ha := (lp_class_zero_iff hp0 c).mp hz
    obtain ⟨v, hv, hB⟩ := lp_inner_of_almostInner hp0 hS (fun g ↦ (c.val g).property) ha
    refine ⟨⟨v, hv⟩, ?_⟩
    apply Subtype.ext
    funext g
    apply lp.ext
    funext x
    exact (hB g x).symm
  have hcl : IsClosed (LinearMap.range (lpCoboundary G p) : Set (lpCocycles G p)) :=
    closure_subset_iff_isClosed.mp hsub
  refine ⟨hcl, SetLike.ext' hcl.closure_eq⟩

omit [DecidableEq G] in
private theorem law_subsingleton {I : Type*} [Fintype I] {w : FreeGroup I}
    (hp : 1 ≤ p.toReal) (hn : 1 < p.toReal ∨ ¬(Infinite G ∧ Group.IsVirtuallyCyclic G))
    (hlaw : OrdinaryLaw G w) : Subsingleton (ReducedLp G p) := by
  obtain ⟨hw, hl⟩ := hlaw
  by_contra h
  have hc := not_subsingleton_iff_nontrivial.mp h
  obtain ⟨_, _, hq1, hq⟩ := above_one hp hc (law_range hp hc hn)
  obtain ⟨X, hX⟩ := ((hasLpClass_iff hq1.le).mpr hq).lawless_global hq1 I w hw
  exact hX (hl X)

/-- Under nonamenability and any nontrivial ordinary law, every regular `ℓᵖ`-cocycle
is an actual `ℓᵖ`-coboundary for all `1 ≤ p < ∞`, with no exception at `p = 1`. -/
theorem ordinary_lp_vanishing_of_law {I : Type*} [Fintype I] {w : FreeGroup I}
    (hna : Nonamenable G) (hp : 1 ≤ p.toReal) (hlaw : OrdinaryLaw G w) :
    LinearMap.range (lpCoboundary G p) = ⊤ := by
  have hsub : Subsingleton (ReducedLp G p) :=
    law_subsingleton hp (.inr fun ⟨_, hv⟩ ↦ nonamenable_not_virtuallyCyclic hna hv) hlaw
  rw [eq_top_iff]
  intro c _
  rw [← (lpCoboundary_closed hna hp).2]
  exact (Submodule.Quotient.mk_eq_zero _).mp (hsub.elim _ 0)

/-- Under nonamenability and a positive-limsup probabilistic law on a finitely
supported generating walk, ordinary regular `H¹(G, λₚ)` vanishes for all `1 ≤ p < ∞`. -/
theorem ordinary_lp_vanishing_of_probabilistic_law {Ω : Type*} [Fintype Ω]
    {μ : Law Ω} {step : Ω → G} {k : ℕ} {u : FreeGroup (Fin k)}
    (hna : Nonamenable G) (hp : 1 ≤ p.toReal) (hg : Generates μ step)
    (hw : ∀ i, 0 < μ.w i) (hu : u ≠ 1)
    (hl : 0 < limsup (lawProbability μ step u) atTop) :
    LinearMap.range (lpCoboundary G p) = ⊤ := by
  have hsub : Subsingleton (ReducedLp G p) :=
    vanishing_of_probabilistic_law hp hg hw
      (.inr fun ⟨_, hv⟩ ↦ nonamenable_not_virtuallyCyclic hna hv) hu hl
  rw [eq_top_iff]
  intro c _
  rw [← (lpCoboundary_closed hna hp).2]
  exact (Submodule.Quotient.mk_eq_zero _).mp (hsub.elim _ 0)

end ClosedRange

/-- Every virtually cyclic group satisfies a nontrivial two-variable ordinary law. -/
theorem virtuallyCyclic_ordinaryLaw [Group.IsVirtuallyCyclic G] :
    ∃ w : FreeGroup (Fin 2), OrdinaryLaw G w := by
  obtain ⟨H, _, _, _⟩ := Group.IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex_and_normal G
  obtain ⟨z, hz⟩ := IsCyclic.exists_generator (α := H)
  have : Finite (G ⧸ H) := H.finite_quotient_of_finiteIndex
  let d : ℕ := Nat.card (G ⧸ H)
  have hd : 0 < d := Nat.card_pos
  let u : FreeGroup (Fin 2) := (FreeGroup.of 0) ^ d
  let v : FreeGroup (Fin 2) := (FreeGroup.of 1) ^ d
  refine ⟨u * v * u⁻¹ * v⁻¹, ?_, ?_⟩
  · intro heq
    let E₁ : Equiv.Perm (ℤ × ℤ) :=
      { toFun := fun p ↦ (p.1 + p.2, p.2)
        invFun := fun p ↦ (p.1 - p.2, p.2)
        left_inv := fun ⟨x, y⟩ ↦ by simp
        right_inv := fun ⟨x, y⟩ ↦ by simp }
    let E₂ : Equiv.Perm (ℤ × ℤ) :=
      { toFun := fun p ↦ (p.1, p.2 + p.1)
        invFun := fun p ↦ (p.1, p.2 - p.1)
        left_inv := fun ⟨x, y⟩ ↦ by simp
        right_inv := fun ⟨x, y⟩ ↦ by simp }
    have hE₁ (n : ℕ) (x y : ℤ) : (E₁ ^ n) (x, y) = (x + (n : ℤ) * y, y) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        dsimp [E₁]
        ring_nf
    have hE₂ (n : ℕ) (x y : ℤ) : (E₂ ^ n) (x, y) = (x, y + (n : ℤ) * x) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        dsimp [E₂]
        ring_nf
    have hl := congrArg (FreeGroup.lift ![E₁, E₂]) heq
    simp only [u, v, map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_one] at hl
    have hc : E₁ ^ d * E₂ ^ d = E₂ ^ d * E₁ ^ d := by
      calc E₁ ^ d * E₂ ^ d
          = (E₁ ^ d * E₂ ^ d * (E₁ ^ d)⁻¹ * (E₂ ^ d)⁻¹) * (E₂ ^ d * E₁ ^ d) := by group
        _ = 1 * (E₂ ^ d * E₁ ^ d) := by rw [hl]
        _ = E₂ ^ d * E₁ ^ d := one_mul _
    have hp := congrArg (fun σ : Equiv.Perm (ℤ × ℤ) ↦ (σ (1, 0)).1) hc
    simp only [Equiv.Perm.mul_apply, hE₁, hE₂] at hp
    have hd0 : (0 : ℤ) < d := Nat.cast_pos.mpr hd
    nlinarith
  · intro X
    have hmem (g : G) : g ^ d ∈ H := by
      apply (QuotientGroup.eq_one_iff (g ^ d)).mp
      change ((g : G ⧸ H) ^ d) = 1
      exact pow_card_eq_one'
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hz ⟨X 0 ^ d, hmem (X 0)⟩)
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hz ⟨X 1 ^ d, hmem (X 1)⟩)
    have hm' : z.val ^ m = X 0 ^ d := congrArg Subtype.val hm
    have hn' : z.val ^ n = X 1 ^ d := congrArg Subtype.val hn
    have hcomm : X 0 ^ d * X 1 ^ d = X 1 ^ d * X 0 ^ d := by
      rw [← hm', ← hn', ← zpow_add, add_comm, zpow_add]
    simp only [u, v, map_mul, map_inv, map_pow, FreeGroup.lift_apply_of]
    rw [hcomm]
    group

/-- Every infinite virtually cyclic group has nontrivial reduced regular `ℓ¹`-cohomology. -/
theorem virtuallyCyclic_reduced_one_nontrivial [Infinite G] [Group.IsVirtuallyCyclic G] :
    Nontrivial (ReducedLp G 1) := by
  have : Group.FG G := fg_of_virtuallyCyclic
  obtain ⟨H, _, _, _⟩ := Group.IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex_and_normal G
  obtain ⟨z, hz⟩ := IsCyclic.exists_generator (α := H)
  have : Finite (G ⧸ H) := H.finite_quotient_of_finiteIndex
  have hz_inj : Function.Injective (fun j : ℤ ↦ z.val ^ j) := by
    intro i j hij
    dsimp only at hij
    by_contra hne
    let m : ℕ := (i - j).natAbs
    have hm : 0 < m := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
    have hdiff : z.val ^ (i - j) = 1 := by rw [zpow_sub, hij, mul_inv_cancel]
    have hzm : z.val ^ (m : ℤ) = 1 := by
      rcases Int.natAbs_eq (i - j) with h | h
      · rwa [← h]
      · have hneg : (m : ℤ) = -(i - j) := by omega
        rw [hneg, zpow_neg, hdiff, inv_one]
    have hsurj : Function.Surjective
        (fun p : (G ⧸ H) × Fin m ↦ p.1.out * z.val ^ (p.2.val : ℤ)) := by
      intro g
      obtain ⟨n, hn⟩ := coset_zpow_decomp H hz g
      have hpos : (0 : ℤ) < m := Nat.cast_pos.mpr hm
      let r : ℕ := (n % (m : ℤ)).toNat
      have hr0 : 0 ≤ n % (m : ℤ) := Int.emod_nonneg n hpos.ne'
      have hlt : r < m := by
        have h1 := Int.emod_lt_of_pos n hpos
        omega
      refine ⟨((g : G ⧸ H), ⟨r, hlt⟩), ?_⟩
      dsimp only
      have hr_eq : (r : ℤ) = n % (m : ℤ) := Int.toNat_of_nonneg hr0
      rw [hr_eq]
      have hpow : z.val ^ n = z.val ^ (n % (m : ℤ)) := by
        conv_lhs => rw [← Int.emod_add_mul_ediv n m]
        rw [zpow_add, zpow_mul, hzm, one_zpow, mul_one]
      rw [← hpow, ← hn]
    have : Finite G := Finite.of_surjective _ hsurj
    exact not_finite G
  have huniq {q₁ q₂ : G ⧸ H} {i j : ℤ}
      (he : q₁.out * z.val ^ i = q₂.out * z.val ^ j) : q₁ = q₂ ∧ i = j := by
    have hq : q₁ = q₂ := by
      have hp := congrArg (QuotientGroup.mk : G → G ⧸ H) he
      have hz0 (k : ℤ) : ((z.val ^ k : G) : G ⧸ H) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (zpow_mem z.property k)
      change (q₁.out : G ⧸ H) * ((z.val ^ i : G) : G ⧸ H) =
        (q₂.out : G ⧸ H) * ((z.val ^ j : G) : G ⧸ H) at hp
      rw [hz0 i, hz0 j, mul_one, mul_one] at hp
      exact (Quotient.out_eq q₁).symm.trans (hp.trans (Quotient.out_eq q₂))
    subst hq
    exact ⟨rfl, hz_inj (mul_left_cancel he)⟩
  let A : Set G := {x | ∃ (q : G ⧸ H) (j : ℤ), 0 ≤ j ∧ x = q.out * z.val ^ j}
  have hmemA (q : G ⧸ H) (j : ℤ) : q.out * z.val ^ j ∈ A ↔ 0 ≤ j := by
    constructor
    · rintro ⟨q', j', hj', he⟩
      exact (huniq he).2 ▸ hj'
    · exact fun hj ↦ ⟨q, j, hj, rfl⟩
  have ha : A.Infinite := by
    refine (Set.infinite_range_of_injective (f := fun n : ℕ ↦ (1 : G ⧸ H).out * z.val ^ (n : ℤ))
      fun a b hab ↦ ?_).mono ?_
    · exact Int.ofNat.inj (hz_inj (mul_left_cancel hab))
    · rintro _ ⟨n, rfl⟩
      exact (hmemA _ _).mpr (Nat.cast_nonneg n)
  have hb : Aᶜ.Infinite := by
    refine (Set.infinite_range_of_injective
      (f := fun n : ℕ ↦ (1 : G ⧸ H).out * z.val ^ (-(n : ℤ) - 1)) fun a b hab ↦ ?_).mono ?_
    · have := hz_inj (mul_left_cancel hab)
      omega
    · rintro _ ⟨n, rfl⟩
      change ¬((1 : G ⧸ H).out * z.val ^ (-(n : ℤ) - 1) ∈ A)
      rw [hmemA]
      omega
  have hc (g : G) : {x | ¬(g * x ∈ A ↔ x ∈ A)}.Finite := by
    let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
    choose kFun hkFun using fun y : G ↦ coset_zpow_decomp H hz y
    let K : ℕ := univ.sup fun q : G ⧸ H ↦ (kFun (g * q.out)).natAbs
    let B : Finset G :=
      (univ ×ˢ Finset.Icc (-(K : ℤ)) K).image fun p : (G ⧸ H) × ℤ ↦ p.1.out * z.val ^ p.2
    refine B.finite_toSet.subset ?_
    intro x hx
    let q : G ⧸ H := x
    let j : ℤ := kFun x
    have hxj : x = q.out * z.val ^ j := hkFun x
    have hgx : g * x = ((g * q.out : G) : G ⧸ H).out * z.val ^ (kFun (g * q.out) + j) := by
      conv_lhs => rw [hxj, ← mul_assoc, hkFun (g * q.out)]
      rw [mul_assoc, ← zpow_add]
    change ¬(g * x ∈ A ↔ x ∈ A) at hx
    rw [hgx, hmemA, hxj, hmemA] at hx
    have hk : (kFun (g * q.out)).natAbs ≤ K :=
      le_sup (f := fun r : G ⧸ H ↦ (kFun (g * r.out)).natAbs) (mem_univ q)
    rw [hxj]
    exact Finset.mem_coe.mpr (mem_image.mpr
      ⟨(q, j), mem_product.mpr ⟨mem_univ q, mem_Icc.mpr (by omega)⟩, rfl⟩)
  exact (hasLpClass_iff (by norm_num)).mp (hasLpClass_of_cut ha hb hc)

/-- Under any nontrivial ordinary law on a finite alphabet, reduced regular `ℓ¹`-cohomology
is nontrivial if and only if the group is infinite and virtually cyclic. -/
theorem law_reduced_one_nontrivial_iff {I : Type*} [Fintype I]
    {w : FreeGroup I} (hlaw : OrdinaryLaw G w) :
    Nontrivial (ReducedLp G 1) ↔ Infinite G ∧ Group.IsVirtuallyCyclic G := by
  constructor
  · intro hne
    by_contra h
    exact not_subsingleton_iff_nontrivial.mpr hne (law_subsingleton (by norm_num) (.inr h) hlaw)
  · rintro ⟨_, _⟩
    exact virtuallyCyclic_reduced_one_nontrivial

end GroupBetti.MW
