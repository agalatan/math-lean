-- group-betti/GroupBetti/LpGlobal.lean
import GroupBetti.LpOrbit

/-! # Mixed-identity freeness in arbitrary cardinality

The finite-class and subgroup-restriction arguments combine with the
finitely generated quantitative theorem. All real exponents 1 < p < ∞
are allowed. Countability is only needed to obtain a single discriminating
sequence from the finite-family conclusions.
-/

namespace GroupBetti.MW
open HeatTransfer Filter Finset FC
open scoped ENNReal Classical
variable {G : Type*} [Group G] {p : ℝ≥0∞}

/-- One fixed finite set controls both the nonzero class and all finite
conjugacy classes in every overgroup. -/
theorem HasLpClass.stabilization (h : HasLpClass G p) (hp : 1 < p.toReal) :
    (centre G : Set G).Finite ∧ ∃ S : Finset G, (∀ x ∈ centre G, x ∈ S) ∧
      ∀ H : Subgroup G, (∀ s ∈ S, s ∈ H) →
        HasLpClass H p ∧ (∀ x : H, x ∈ centre H ↔ (x:G) ∈ centre G) := by
  obtain ⟨A,hA⟩ := h.local_detection (by linarith)
  obtain ⟨hf,B,hB⟩ := h.fc_stable hp
  refine ⟨hf,A ∪ B ∪ hf.toFinset,fun x hx => mem_union_right _ (hf.mem_toFinset.mpr hx),
    fun H hH => ⟨hA H ?_,hB H ?_⟩⟩
  · exact fun x hx => hH x (mem_union_left _ (mem_union_left _ hx))
  · exact fun x hx => hH x (mem_union_left _ (mem_union_right _ hx))

/-- Uniform avoidance for any dictionary in the FC quotient, without
assuming finite generation of the original group. -/
theorem HasLpClass.finite_avoid_global (h : HasLpClass G p) (hp : 1 < p.toReal)
    (I : Type*) [Fintype I] (A : Finset (Q G)) (M : ℕ) :
    ∃ X : I → Q G, Avoid X A M := by
  obtain ⟨_,S,_,hall⟩ := h.stabilization hp
  let T := S ∪ A.image (rep G)
  let H := Subgroup.closure (T : Set G)
  obtain ⟨hc,hfc⟩ := hall H
    (fun s hs => Subgroup.subset_closure (show s ∈ T from mem_union_left _ hs))
  obtain ⟨φ,hi,he⟩ := fc_embedding H hfc
  have ha (x) (hx : x ∈ A) : x ∈ Set.range φ := by
    have hg : rep G x ∈ T := mem_union_right _ (mem_image_of_mem _ hx)
    refine ⟨proj H ⟨rep G x, Subgroup.subset_closure hg⟩,?_⟩
    rw [he]
    exact proj_rep _
  have hfg : Group.FG H :=
    (Group.fg_iff_subgroup_fg _).mpr ((Subgroup.fg_iff _).mpr ⟨_,rfl,finite_toSet T⟩)
  obtain ⟨U,h1,_,hg⟩ := Burnside.exists_symmetric_generators H
  let μ := Overlap.uniform U ⟨1,h1⟩
  have hw (a : U) : 0 < μ.w a := inv_pos.mpr (Nat.cast_pos.mpr (card_pos.mpr ⟨1,h1⟩))
  have hgen : Generates μ (fun s : U => s.val) := by
    apply top_unique
    rw [← hg]
    apply Subgroup.closure_mono
    intro x hx
    exact mem_image.mpr ⟨⟨x,hx⟩,mem_filter.mpr ⟨mem_univ _,hw _⟩,rfl⟩
  have hl := risk_of_lp_class hc hp hgen hw
  exact avoid_of_embedding φ hi A ha (fun B => hl.finite_avoid (by norm_num) I B M)

theorem HasLpClass.discriminate_global (h : HasLpClass G p) (hp : 1 < p.toReal)
    (I : Type*) [Fintype I] (F : Finset (Mixed.FP (Q G) I)) :
    ∃ X : I → Q G, ∀ u ∈ F, u ≠ 1 → Mixed.subst X u ≠ 1 :=
  Mixed.discriminate (fun A _ M => h.finite_avoid_global hp I A M) F

theorem HasLpClass.separates_global [Countable G] (h : HasLpClass G p)
    (hp : 1 < p.toReal) (I : Type*) [Fintype I] :
    ∃ X : ℕ → I → Q G, Mixed.Separates X :=
  Mixed.sequence_of_avoid (fun A _ M => h.finite_avoid_global hp I A M)

/-- Strengthening of Theorem 13 to all finite real exponents above one
and arbitrary groups. -/
theorem finite_dictionary_discrimination [Fact (1 ≤ p)] (hp : 1 < p.toReal)
    (hne : Nontrivial (ReducedLp G p)) :
    (centre G : Set G).Finite ∧ Mixed.MIF (Q G) ∧
      (∀ (I : Type*) [Fintype I] (A : Finset (Q G)) (M : ℕ),
        ∃ X : I → Q G, Avoid X A M) ∧
      (∀ (I : Type*) [Fintype I] (w : FreeGroup I), w ≠ 1 →
        ∃ X : I → G, FreeGroup.lift X w ≠ 1) := by
  have h := (hasLpClass_iff hp.le).mpr hne
  exact ⟨(h.fc_stable hp).1,
    Mixed.mif_of_avoid (fun A _ M => h.finite_avoid_global hp Unit A M),
    h.finite_avoid_global hp,h.lawless_global hp⟩

end GroupBetti.MW
