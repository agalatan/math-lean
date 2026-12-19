-- group-betti/GroupBetti/OneCut.lean
import GroupBetti.OneTails
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # A two-sided infinite cut from a summable gradient

For each translation the intervals of thresholds crossed at all vertices
have summable lengths. Borel–Cantelli gives finite boundary almost surely,
simultaneously for all translations because the group is countable.
-/
namespace GroupBetti.MW
open MeasureTheory
open scoped ENNReal
variable {G : Type*} [Group G]

theorem fg_countable (G : Type*) [Group G] [Group.FG G] : Countable G := by
  obtain ⟨S,_,_,hs⟩ := Burnside.exists_symmetric_generators G
  let φ := FreeGroup.lift (fun x : S => x.val)
  have he : Function.Surjective φ := by
    apply MonoidHom.range_eq_top.mp
    apply top_unique
    rw [← hs]
    apply (Subgroup.closure_le _).mpr
    intro x hx
    exact ⟨FreeGroup.of ⟨x,hx⟩,FreeGroup.lift_apply_of⟩
  have hm : Function.Surjective (FreeGroup.mk (α:=S)) := by
    intro u
    induction u using Quot.inductionOn with
    | _ v => exact ⟨v,rfl⟩
  exact (he.comp hm).countable

theorem finite_boundary_ae [Countable G] {f : G → ℝ}
    (hs : ∀ g : G, Summable (fun x => ‖f (g*x)-f x‖)) :
    ∀ᵐ t : ℝ ∂volume, ∀ g : G, {x | ¬ (f (g*x) ≤ t ↔ f x ≤ t)}.Finite := by
  apply ae_all_iff.mpr
  intro g
  let I (x : G) := Set.uIcc (f x) (f (g*x))
  have hi (x : G) : volume (I x) = ENNReal.ofReal ‖f (g*x)-f x‖ := by
    change volume (Set.Icc (min _ _) (max _ _)) = _
    rw [Real.volume_Icc,max_sub_min_eq_abs, Real.norm_eq_abs]
  have hsum : (∑' x, volume (I x)) ≠ ⊤ := by
    simp only [hi,← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) (hs g)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_finite_setOfPred_mem hsum] with t ht
  apply ht.subset
  intro x hx
  apply Set.mem_uIcc.mpr
  by_cases h : f x ≤ t
  · have hh : ¬ f (g*x) ≤ t := fun h' => hx (iff_of_true h' h)
    exact Or.inl ⟨h,le_of_not_ge hh⟩
  · have hh : f (g*x) ≤ t := by
      by_contra hn
      exact hx (iff_of_false hn h)
    exact Or.inr ⟨hh,le_of_not_ge h⟩


theorem cut_of_summable [Countable G] {f : G → ℝ}
    (hs : ∀ g : G, Summable (fun x => ‖f (g*x)-f x‖))
    {a b : ℝ} (hab : a < b) (ha : {x | f x ≤ a}.Infinite)
    (hb : {x | b ≤ f x}.Infinite) :
    ∃ A : Set G, A.Infinite ∧ Aᶜ.Infinite ∧
      ∀ g : G, {x | ¬ (g*x ∈ A ↔ x ∈ A)}.Finite := by
  let D (t : ℝ) := ∀ g : G, {x | ¬ (f (g*x) ≤ t ↔ f x ≤ t)}.Finite
  have he : ∃ t ∈ Set.Ioo a b, D t := by
    by_contra hn
    have hsub : Set.Ioo a b ⊆ {t | ¬D t} := fun t ht h => hn ⟨t,ht,h⟩
    have hz := measure_mono_null hsub (ae_iff.mp (finite_boundary_ae hs))
    rw [Real.volume_Ioo] at hz
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hz
  obtain ⟨t,ht,hd⟩ := he
  refine ⟨{x | f x ≤ t},ha.mono ?_,hb.mono ?_,hd⟩
  · intro x hx
    exact le_trans hx ht.1.le
  · intro x hx
    exact not_le.mpr (lt_of_lt_of_le ht.2 hx)


theorem HasLpClass.one_cut_countable [Countable G] (h : HasLpClass G 1) :
    ∃ A : Set G, A.Infinite ∧ Aᶜ.Infinite ∧
      ∀ g : G, {x | ¬ (g*x ∈ A ↔ x ∈ A)}.Finite := by
  obtain ⟨_,hs,_,_,hab,ha,hb⟩ := h.one_tails
  exact cut_of_summable hs hab ha hb

theorem HasLpClass.one_cut [Group.FG G] (h : HasLpClass G 1) :
    ∃ A : Set G, A.Infinite ∧ Aᶜ.Infinite ∧
      ∀ g : G, {x | ¬ (g*x ∈ A ↔ x ∈ A)}.Finite := by
  let : Countable G := fg_countable G
  exact h.one_cut_countable

end GroupBetti.MW
