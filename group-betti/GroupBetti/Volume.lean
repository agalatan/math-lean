-- group-betti/GroupBetti/Volume.lean
import GroupBetti.General
import GroupBetti.GrowthBridge
import GroupBetti.GrowthBridgeFolner

/-! # The lazy symmetric ball and the positive step alphabet -/
namespace GroupBetti.MW
open Finset HeatTransfer
open scoped ENNReal Pointwise Classical
variable {G Ω : Type*} [Group G] [Fintype Ω] [DecidableEq G]
    {μ : Overlap.Law Ω} {step : Ω → G} {p : ℝ≥0∞}

theorem lazy_bound (U : Finset G) (hu : U.Nonempty) (n : ℕ) :
    ((insert 1 U)^n).card ≤ (n+1) * (U^n).card := by
  have hsub (m : ℕ) : (insert 1 U)^m ⊆ (Finset.range (m+1)).biUnion (fun j => U^j) := by
    induction m with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      intro x hx
      obtain ⟨y,hy,z,hz,rfl⟩ := mem_mul.mp hx
      obtain ⟨j,hj,h⟩ := mem_biUnion.mp (ih hy)
      rw [mem_range] at hj
      rcases mem_insert.mp hz with rfl | hz
      · rw [mul_one]
        exact mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),h⟩
      · exact mem_biUnion.mpr ⟨j+1,mem_range.mpr (by omega),
          by rw [pow_succ]; exact mem_mul.mpr ⟨y,h,z,hz,rfl⟩⟩
  have hcard (j : ℕ) (hj : j ∈ Finset.range (n+1)) : (U^j).card ≤ (U^n).card := by
    obtain ⟨u,hu⟩ := hu
    have hh : j+(n-j) = n := by have := mem_range.mp hj; omega
    refine card_le_card_of_injOn (fun x => x * u^(n-j)) ?_ (fun _ _ _ _ he => mul_right_cancel he)
    intro x hx
    have hm : x*u^(n-j) ∈ U^j*U^(n-j) := mem_mul.mpr ⟨x,hx,_,pow_mem_pow hu,rfl⟩
    rwa [← pow_add,hh] at hm
  have final := card_biUnion_le_card_mul (Finset.range (n+1)) (fun j => U^j) (U^n).card hcard
  rw [card_range] at final
  exact (card_le_card (hsub n)).trans final


theorem fast_of_symmetric (ν : HeatTransfer.StepMeasure G) (hg : FastGrowth (symmetric ν)) :
    FastGrowth ν.S := by
  let U := ν.S ∪ ν.S⁻¹
  have hn : ν.S.Nonempty := by
    by_contra! h
    have := ν.mass
    simp [h] at this
  have hu : U.Nonempty := hn.mono subset_union_left
  have hh : symmetric ν ∪ (symmetric ν)⁻¹ = insert 1 U := by
    ext x
    simp only [symmetric,U,mem_insert,mem_union,mem_inv']
    simp [or_comm,or_assoc]
  intro b hb
  obtain ⟨c,hc,h⟩ := hg (b+1) (by linarith)
  refine ⟨c/2, by positivity,fun n => ?_⟩
  have hv := h n
  rw [hh] at hv
  have hw : c * (n:ℝ)^(b+1) ≤ ((n:ℝ)+1) * (U^n).card :=
    hv.trans (by exact_mod_cast lazy_bound U hu n)
  by_cases hn : n = 0
  · simp [hn,Real.zero_rpow hb.ne']
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hp : (0:ℝ) < n := by linarith
  rw [Real.rpow_add hp, Real.rpow_one] at hw
  apply le_of_mul_le_mul_left _ hp
  change _ ≤ (n:ℝ) * (U^n).card
  nlinarith [mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg (α := ℝ) (U^n).card)]

theorem HasLpClass.exponential (h : HasLpClass G p) (hp : 1 ≤ p.toReal)
    (hg : Generates μ step) (hv : FastGrowth (HeatTransfer.push μ step).S) :
    ExpGrowth (HeatTransfer.push μ step).S := by
  obtain ⟨b,hb,hm,hn⟩ := h
  exact expGrowth_of_reduced _ (push_pos μ step) hv hg hp hb hm hn


/-- For p>1 the existence of the reduced class itself forces fast growth.
This avoids any structural theorem on groups of polynomial growth. -/
theorem HasLpClass.fast (h : HasLpClass G p) (hp : 1 < p.toReal)
    (hg : Generates μ step) : FastGrowth (HeatTransfer.push μ step).S := by
  apply fast_of_symmetric
  by_contra hv
  obtain ⟨h1,hs,hgen⟩ := hg.hull
  obtain ⟨b,hb,hm,hn⟩ := h
  have hn' : p ≠ ⊤ := by rintro rfl; norm_num at hp
  have : Fact (1 ≤ p) := ⟨(ENNReal.toReal_le_toReal (by simp) hn').mp (by simpa using hp.le)⟩
  exact hn (controlled_folner h1 hs hgen hv hp hb hm)

/-- In particular, subexponential growth precludes such a class. -/
theorem HasLpClass.exp_volume (h : HasLpClass G p) (hp : 1 < p.toReal)
    (hg : Generates μ step) : ExpGrowth (HeatTransfer.push μ step).S :=
  h.exponential hp.le hg (h.fast hp hg)

theorem risk_of_growth (h : HasLpClass G p) (hp : 1 ≤ p.toReal)
    (hg : Generates μ step) (hw : ∀ a, 0 < μ.w a)
    (hv : FastGrowth (HeatTransfer.push μ step).S) :
    LpConclusion μ step (1/3) :=
  h.transfer hp hg hw hv (by norm_num) (by norm_num)
    (OrdinaryDecay.of_growth (h.exponential hp hg hv))

theorem risk_of_expansion (h : HasLpClass G p) (hp : 1 ≤ p.toReal)
    (hg : Generates μ step) (hw : ∀ a, 0 < μ.w a)
    (he : Burnside.Expands (symmetric (HeatTransfer.push μ step))) :
    LpConclusion μ step 1 :=
  h.transfer hp hg hw (fast_of_symmetric _ (expGrowth_of_expands he).fast)
    zero_lt_one le_rfl (OrdinaryDecay.of_expansion he)

theorem risk_of_lp_class (h : HasLpClass G p) (hp : 1 < p.toReal)
    (hg : Generates μ step) (hw : ∀ a, 0 < μ.w a) : LpConclusion μ step (1/3) :=
  risk_of_growth h hp.le hg hw (h.fast hp hg)


theorem HasLpClass.mixed [Group.FG G] (h : HasLpClass G p) (hp : 1 < p.toReal) :
    (FC.centre G : Set G).Finite ∧ Mixed.MIF (FC.Q G) ∧
    ∀ (I : Type*) [Fintype I] (w : FreeGroup I), w ≠ 1 → ∃ X : I → G, FreeGroup.lift X w ≠ 1 := by
  obtain ⟨S,h1,_,hg⟩ := Burnside.exists_symmetric_generators G
  let μ := Overlap.uniform S ⟨1,h1⟩
  have hw (a : S) : 0 < μ.w a := inv_pos.mpr (Nat.cast_pos.mpr (card_pos.mpr ⟨1,h1⟩))
  have hgen : Generates μ (fun s : S => s.val) := by
    apply top_unique
    rw [← hg]
    apply Subgroup.closure_mono
    intro x hx
    exact mem_image.mpr ⟨⟨x,hx⟩,mem_filter.mpr ⟨mem_univ _,hw _⟩,rfl⟩
  have H := risk_of_lp_class h hp hgen hw
  exact ⟨H.1,Mixed.mif_of_avoid (fun A _ N => H.finite_avoid (by norm_num) Unit A N),
    fun I _ w hw => H.lawless (by norm_num) I w hw⟩

omit [DecidableEq G] in
theorem law_vanishing [Group.FG G] (hp : 1 < p.toReal) {I : Type*} [Fintype I]
    {w : FreeGroup I} (hne : w ≠ 1) (hlaw : ∀ X : I → G, FreeGroup.lift X w = 1)
    {b : G → G → ℝ} (hb : RegularCocycle b) (hm : ∀ g, Memℓp (b g) p) : AlmostInner p b := by
  classical
  by_contra hn
  have h : HasLpClass G p := ⟨b,hb,hm,hn⟩
  obtain ⟨X,hX⟩ := (h.mixed hp).2.2 I w hne
  exact hX (hlaw X)
end GroupBetti.MW
