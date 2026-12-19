-- group-betti/GroupBetti/LpLocal.lean
import GroupBetti.ReducedLp
import GroupBetti.Volume

/-! # Local detection in arbitrary groups and laws

A finite set of group elements and a finite set of coordinates detect
nonzero classes. Enlarge the subgroup to contain both, and then one
coordinate coset suffices. Zero extension of the implementing vector
introduces only the small tails of the original cocycle.
-/
namespace GroupBetti.MW
open HeatTransfer Filter Finset
open scoped ENNReal Topology Classical
variable {G : Type*} [Group G] {p : ℝ≥0∞} {b : G → G → ℝ}

def restrictLp (H : Subgroup G) (b : G → G → ℝ) (s x : H) := b s x

theorem restrictLp_cocycle (H : Subgroup G) (hb : RegularCocycle b) :
    RegularCocycle (restrictLp H b) := fun s t x => hb s t x

theorem restrictLp_mem (H : Subgroup G) (hp : 0 < p.toReal)
    (hm : ∀ s, Memℓp (b s) p) (s : H) : Memℓp (restrictLp H b s) p :=
  (memℓp_gen_iff hp).mpr (((hm s).summable hp).comp_injective H.subtype_injective)

private noncomputable def extendLp (H : Subgroup G) (v : H → ℝ) (x : G) : ℝ :=
  if hx : x ∈ H then v ⟨x,hx⟩ else 0

private theorem extendLp_mem (H : Subgroup G) (hp : 0 < p.toReal)
    {v : H → ℝ} (hv : Memℓp v p) : Memℓp (extendLp H v) p := by
  apply (memℓp_gen_iff hp).mpr
  apply (summable_subtype_and_compl (s:=(H : Set G))).mp
  constructor
  · exact (hv.summable hp).congr (fun x => by simp [extendLp,x.property])
  · apply (summable_zero (β:=((H : Set G)ᶜ : Set G)) (α:=ℝ)).congr
    intro x
    have hx : (x:G) ∉ H := x.property
    simp [extendLp,hx,Real.zero_rpow hp.ne']

private theorem tail_mono (H : Subgroup G) {T : Finset G} (hT : ∀ x ∈ T, x ∈ H)
    {f : G → ℝ} (hf : Summable f) (hn : ∀ x, 0 ≤ f x) :
    ∑' x : ((H:Set G)ᶜ : Set G), f (x:G) ≤ ∑' x : {x // x ∉ T}, f (x:G) := by
  let i : ((H:Set G)ᶜ : Set G) → {x // x ∉ T} :=
    fun x => ⟨x.val,fun hx => x.property (hT _ hx)⟩
  have hi : Function.Injective i :=
    fun _ _ he => Subtype.ext (congrArg (fun z : {x // x ∉ T} => z.val) he)
  exact Summable.tsum_le_tsum_of_inj i hi (fun x _ => hn x) (fun _ => le_rfl)
    (hf.subtype _) (hf.subtype _)

private theorem local_error (H : Subgroup G) (hp : 0 < p.toReal)
    (hm : ∀ g, Memℓp (b g) p) (s : H) {v : H → ℝ} (hv : Memℓp v p) :
    (∑' x, ‖b s x - (extendLp H v x - extendLp H v ((s:G)⁻¹*x))‖ ^ p.toReal) =
    (∑' x : H, ‖restrictLp H b s x - (v x - v (s⁻¹*x))‖ ^ p.toReal) +
    ∑' x : ((H : Set G)ᶜ : Set G), ‖b s (x:G)‖ ^ p.toReal := by
  let u := extendLp H v
  have hm' := extendLp_mem H hp hv
  have ht : Memℓp (fun x => u ((s:G)⁻¹*x)) p :=
    (memℓp_gen_iff hp).mpr (((Equiv.mulLeft (s:G)⁻¹).summable_iff).mpr (hm'.summable hp))
  have hs := ((hm s).sub (hm'.sub ht)).summable hp
  refine (hs.tsum_subtype_add_tsum_subtype_compl (H:Set G)).symm.trans ?_
  congr 1
  · apply tsum_congr
    intro x
    have ht : (s:G)⁻¹ * (x:G) ∈ H := H.mul_mem (H.inv_mem s.property) x.property
    simp [restrictLp,u,extendLp,ht]
    rfl
  · apply tsum_congr
    intro x
    have hx : (x:G) ∉ H := x.property
    have ht : (s:G)⁻¹ * (x:G) ∉ H := by
      intro h
      exact hx (by simpa using H.mul_mem s.property h)
    simp [extendLp,u,hx,ht]

/-- The nonzero class survives simultaneous restriction of arguments
and coordinates to every subgroup containing a single finite set. -/
theorem local_detection (hp : 0 < p.toReal) (hm : ∀ s, Memℓp (b s) p)
    (hn : ¬ AlmostInner p b) :
    ∃ T : Finset G, ∀ H : Subgroup G, (∀ t ∈ T, t ∈ H) →
      ¬ AlmostInner p (restrictLp H b) := by
  by_contra! h
  apply hn
  intro K ε hε
  let c := ε^p.toReal / 2
  have hc : 0 < c := by unfold c; positivity
  let δ := c^p.toReal⁻¹
  have hd : 0 < δ := by unfold δ; positivity
  have he : δ^p.toReal = c := Real.rpow_inv_rpow hc.le hp.ne'
  have ht : ∀ᶠ T : Finset G in atTop, ∀ s ∈ K,
      (∑' x : {x // x ∉ T}, ‖b s (x:G)‖ ^ p.toReal) < c := by
    refine (Finset.eventually_all K).mpr ?_
    intro s _
    exact (tendsto_tsum_compl_atTop_zero (fun x => ‖b s x‖ ^ p.toReal)).eventually_lt_const hc
  obtain ⟨T,hT⟩ := ht.exists
  obtain ⟨H,hH,ha⟩ := h (K ∪ T)
  have hk (s) (hs : s ∈ K) : s ∈ H := hH _ (mem_union_left _ hs)
  have hu (x) (hx : x ∈ T) : x ∈ H := hH _ (mem_union_right _ hx)
  obtain ⟨v,hv,he'⟩ := ha (K.subtype (· ∈ H)) δ hd
  refine ⟨extendLp H v,extendLp_mem H hp hv,fun s hs => ?_⟩
  let t : H := ⟨s,hk s hs⟩
  have hi := he' t (mem_subtype.mpr hs)
  rw [he] at hi
  have ho := (tail_mono H hu ((hm s).summable hp)
    (fun _ => Real.rpow_nonneg (norm_nonneg _) _)).trans_lt (hT s hs)
  refine (local_error H hp hm t hv).trans_lt ((add_lt_add hi ho).trans_eq ?_)
  exact add_halves _

theorem HasLpClass.local_detection (h : HasLpClass G p) (hp : 0 < p.toReal) :
    ∃ T : Finset G, ∀ H : Subgroup G, (∀ t ∈ T, t ∈ H) → HasLpClass H p := by
  obtain ⟨b,hb,hm,hn⟩ := h
  obtain ⟨T,hT⟩ := MW.local_detection hp hm hn
  exact ⟨T,fun H hs => ⟨_,restrictLp_cocycle H hb,restrictLp_mem H hp hm,hT H hs⟩⟩

/-- The finite-generation hypothesis can be dropped from the vanishing
theorem for ordinary laws. -/
theorem HasLpClass.lawless_global (h : HasLpClass G p) (hp : 1 < p.toReal)
    (I : Type*) [Fintype I] (w : FreeGroup I) (hw : w ≠ 1) :
    ∃ X : I → G, FreeGroup.lift X w ≠ 1 := by
  obtain ⟨T,hT⟩ := h.local_detection (by linarith)
  let H := Subgroup.closure (T : Set G)
  have hfg : Group.FG H :=
    (Group.fg_iff_subgroup_fg _).mpr ((Subgroup.fg_iff _).mpr ⟨_,rfl,finite_toSet T⟩)
  have hs : HasLpClass H p := hT H (fun x hx => Subgroup.subset_closure hx)
  obtain ⟨X,hX⟩ := (hs.mixed hp).2.2 I w hw
  refine ⟨H.subtype ∘ X,fun he => hX (H.subtype_injective ?_)⟩
  have hh := FreeGroup.lift_unique (f:=H.subtype ∘ X) (H.subtype.comp (FreeGroup.lift X))
    (fun x => by simp) (x:=w)
  exact hh.trans (he.trans (map_one _).symm)

theorem law_vanishing_global (hp : 1 < p.toReal) {I : Type*} [Fintype I]
    {w : FreeGroup I} (hne : w ≠ 1) (hlaw : ∀ X : I → G, FreeGroup.lift X w = 1)
    (hb : RegularCocycle b) (hm : ∀ g, Memℓp (b g) p) : AlmostInner p b := by
  by_contra hn
  have h : HasLpClass G p := ⟨b,hb,hm,hn⟩
  obtain ⟨X,hX⟩ := h.lawless_global hp I w hne
  exact hX (hlaw X)

/-- The genuine topological quotient, for groups of any cardinality. -/
theorem reducedLp_vanishing_global [Fact (1 ≤ p)] (hp : 1 < p.toReal)
    {I : Type*} [Fintype I] {w : FreeGroup I} (hne : w ≠ 1)
    (hlaw : ∀ X : I → G, FreeGroup.lift X w = 1) :
    Subsingleton (ReducedLp G p) := by
  rw [reducedLp_subsingleton_iff hp.le]
  rintro ⟨b,hb,hm,hn⟩
  exact hn (law_vanishing_global hp hne hlaw hb hm)

end GroupBetti.MW
