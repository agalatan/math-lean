-- group-betti/GroupBetti/LocalGapBase.lean
import GroupBetti.ConjGap

/-! # Localizing the harmonic conjugation argument

The finite witness only needs to see a nonzero increment. It does not
have to generate the ambient group.
-/

namespace GroupBetti.Burnside
open Filter Finset
open scoped RealInnerProductSpace lp Topology

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset G} {π : Rep G E} {b : G → E}

/-- A positive pointwise lower bound off a finite set. -/
theorem local_pairing_positive (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hm : Mixing π) (hb : Cocycle π b)
    (hh : ∑ s ∈ S, b s = 0) (hne : ∃ g ∈ S, b g ≠ 0) :
    ∃ K : Finset G, ∃ e : ℝ, 0 < e ∧
      ∀ x ∉ K, e ≤ ∑ s ∈ S, ⟪b (s*x*s⁻¹), b s⟫ := by
  let e := (∑ s ∈ S, ‖b s‖^2)/2
  obtain ⟨s,hs,hn⟩ := hne
  have he : 0 < e := half_pos (sum_pos' (fun _ _ => sq_nonneg _)
    ⟨s,hs,pow_pos (norm_pos_iff.mpr hn) _⟩)
  have ht : Tendsto (fun x : G => ∑ s ∈ S, ⟪π (s*x*s⁻¹) (b s), b s⟫)
      cofinite (𝓝 0) := by
    have h (s : G) : Function.Injective (fun x : G => s*x*s⁻¹) :=
      fun _ _ he => mul_left_cancel (mul_right_cancel he)
    simpa only [sum_const_zero] using
      (tendsto_finsetSum (f := fun s x => ⟪π (s*x*s⁻¹) (b s), b s⟫)
        (a := fun _ => (0:ℝ)) S (fun s _ =>
        (hm (b s) (b s)).comp (h s).tendsto_cofinite))
  have hf := eventually_cofinite.mp (ht.eventually_le_const he)
  refine ⟨hf.toFinset,e,he,fun x hx => ?_⟩
  rw [conj_pairing_identity hsym hb hh]
  have hx' := not_not.mp (mt hf.mem_toFinset.mpr hx)
  change (∑ s ∈ S, ⟪π (s*x*s⁻¹) (b s), b s⟫) ≤ e at hx'
  unfold e at *
  linarith

variable [DecidableEq G]

theorem local_conj_off (h1 : 1 ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (he : Expands S)
    {c : G → ℓ²(G,E)} (hc : Cocycle (leftRegular G E) c)
    (hh : ∑ s ∈ S, c s = 0) (hne : ∃ g ∈ S, c g ≠ 0) :
    ∃ K : Finset G, ConjExpands S (fun x => x ∉ K) := by
  obtain ⟨D,hD,hf⟩ := conj_norm_control h1 hc
  obtain ⟨K,e,hp,hk⟩ := local_pairing_positive hsym (leftRegular_mixing G E) hc hh hne
  obtain ⟨C,_,hC⟩ := cocycle_conj_off h1 he hc
  refine ⟨K, conj_tail_expands (f:=fun x => ‖c x‖) h1 hD hf ⟨C,hC⟩
    (sum_nonneg fun s (_ : s ∈ S) => norm_nonneg (c s)) hp ?_⟩
  exact fun R _ B => conj_pairing_bound hf hh hk R B

abbrev generated (S : Finset G) := Subgroup.closure (S : Set G)

noncomputable def inside (S : Finset G) : Finset (generated S) := by
  classical
  exact S.subtype (· ∈ generated S)

omit [DecidableEq G] in
@[simp] theorem mem_inside {x : generated S} : x ∈ inside S ↔ (x:G) ∈ S :=
  by classical exact Finset.mem_subtype

omit [DecidableEq G] in
theorem inside_gen (S : Finset G) : Subgroup.closure (inside S : Set (generated S)) = ⊤ := by
  have he : (inside S : Set (generated S)) = (generated S).subtype ⁻¹' (S : Set G) := by
    ext x
    exact mem_inside
  rw [he]
  exact Subgroup.closure_preimage_eq_top _

omit [DecidableEq G] in
theorem inside_sym (hsym : ∀ s ∈ S, s⁻¹ ∈ S) : ∀ t ∈ inside S, t⁻¹ ∈ inside S :=
  fun _ ht => mem_inside.mpr (hsym _ (mem_inside.mp ht))

theorem inside_image (S : Finset G) : (inside S).image (generated S).subtype = S := by
  ext s
  constructor
  · intro hs
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    exact mem_inside.mp ht
  · intro hs
    exact mem_image.mpr ⟨⟨s,Subgroup.subset_closure hs⟩,mem_inside.mpr hs,rfl⟩

omit [DecidableEq G] in
theorem inside_sum {F : Type*} [AddCommMonoid F] (S : Finset G) (f : G → F) :
    ∑ t ∈ inside S, f (t:G) = ∑ s ∈ S, f s := by
  classical
  exact sum_subtype_of_mem (p:=(· ∈ generated S)) f (fun _ hs => Subgroup.subset_closure hs)

/-- A finite quantitative witness to failure of almost innerness. -/
def Test (S : Finset G) (π : Rep G E) (b : G → E) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ v, ∃ s ∈ S, ε ≤ ‖b s - (v - π s v)‖

omit [DecidableEq G] in
theorem Test.mono {T : Finset G} (h : Test S π b) (hst : S ⊆ T) : Test T π b := by
  obtain ⟨ε,hε,h⟩ := h
  refine ⟨ε,hε,fun v => ?_⟩
  obtain ⟨s,hs,hv⟩ := h v
  exact ⟨s,hst hs,hv⟩

omit [DecidableEq G] in
theorem Test.local_ne (h : Test S π b) :
    ¬ AlmostInner (π.comp (generated S).subtype) (b ∘ (generated S).subtype) := by
  intro hi
  obtain ⟨ε,hε,h⟩ := h
  obtain ⟨v,hv⟩ := hi (inside S) ε hε
  obtain ⟨s,hs,he⟩ := h v
  exact he.not_gt (hv ⟨s,Subgroup.subset_closure hs⟩ (mem_inside.mpr hs))

omit [DecidableEq G] in
theorem restrict_cocycle (S : Finset G) (hb : Cocycle π b) :
    Cocycle (π.comp (generated S).subtype) (b ∘ (generated S).subtype) :=
  fun x y => hb x y


/-- Regular expansion on the finite test set upgrades the restricted
harmonic representative to a correction by a single ambient vector. -/
theorem Test.harmonic [CompleteSpace E] {b : G → ℓ²(G,E)} (h1 : 1 ∈ S)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (he : Expands S)
    (hb : Cocycle (leftRegular G E) b) (h : Test S (leftRegular G E) b) :
    ∃ c : G → ℓ²(G,E), Cocycle (leftRegular G E) c ∧
      ∑ s ∈ S, c s = 0 ∧ ∃ s ∈ S, c s ≠ 0 := by
  let π := (leftRegular G E).comp (generated S).subtype
  obtain ⟨c,hc,hh,ha⟩ := exists_harmonic (inside S) (inside_sym hsym) (inside_gen S)
    (restrict_cocycle S hb)
  have hg : ∃ κ : ℝ, 0 < κ ∧ ∀ v, κ * ‖v‖ ≤ ∑ t ∈ inside S, ‖v - π t v‖ := by
    obtain ⟨κ,hκ,hg⟩ := regular_gap (E:=E) ⟨1,h1⟩ he
    refine ⟨κ,hκ,fun v => ?_⟩
    exact (hg v).trans_eq (inside_sum S (fun s => ‖v - leftRegular G E s v‖)).symm
  obtain ⟨v,hv⟩ := inner_of_gap hg ha
  let d := fun s => b s - (v - leftRegular G E s v)
  have hd (t : generated S) : d t = c t := by
    have hh := hv t
    change b t - c t = v - leftRegular G E t v at hh
    unfold d; rw [← hh]; abel
  refine ⟨d, ?_, ?_, ?_⟩
  · intro x y
    simp only [d,hb x y,map_mul,map_sub]
    change b x + leftRegular G E x (b y) - (v - leftRegular G E x (leftRegular G E y v)) = _
    abel
  · rw [← inside_sum S d]
    simp_rw [hd]
    exact hh
  · obtain ⟨ε,hε,h⟩ := h
    obtain ⟨s,hs,hv⟩ := h v
    exact ⟨s,hs,norm_pos_iff.mp (hε.trans_le hv)⟩

end GroupBetti.Burnside
