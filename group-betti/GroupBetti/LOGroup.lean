-- group-betti/GroupBetti/LOGroup.lean
import GroupBetti.LOBase

/-! # The diagonal image of a sequence of marked finite groups -/
namespace GroupBetti.MW.LO
open Filter
open scoped Classical

private theorem generated {G : Type} [Group G] {q : F →* G} (h : Function.Surjective q) :
    Subgroup.closure ({q a,q b} : Set G) = ⊤ := by
  apply top_unique
  intro g hg
  clear hg
  obtain ⟨w,rfl⟩ := h g
  induction w using FreeGroup.induction_on with
  | one => rw [map_one]; exact Subgroup.one_mem _
  | of i =>
    apply Subgroup.subset_closure
    cases i <;> simp [a,b]
  | inv_of i ih => rw [map_inv]; exact Subgroup.inv_mem _ ih
  | mul u v hu hv => rw [map_mul]; exact Subgroup.mul_mem _ hu hv

theorem build_group {l : ℕ} (M : ℕ → Model l)
    (hb : ∀ w : F, ∃ k : ℕ, ∀ n, (M n).φ w ^ (l^k) = 1)
    (he : ∀ w : F, (∃ n, (M n).φ w ≠ 1) → ∀ᶠ n in atTop, (M n).φ w ≠ 1) :
    ∃ (G : Type) (_ : Group G) (q : F →* G), Function.Surjective q ∧
      (∀ w, q w = 1 ↔ ∀ n, (M n).φ w = 1) ∧
      (∀ w, ∀ᶠ n in atTop, ((M n).φ w = 1 ↔ q w = 1)) ∧
      Group.ResiduallyFinite G ∧ IsPGroup l G ∧ Group.FG G ∧
      Subgroup.closure ({q a,q b} : Set G) = ⊤ := by
  let f : F →* ((n : ℕ) → (M n).Q) := {
    toFun := fun w n => (M n).φ w
    map_one' := funext fun n => map_one (M n).φ
    map_mul' := fun u v => funext fun n => map_mul (M n).φ u v }
  let q := f.rangeRestrict
  have hq : Function.Surjective q := f.rangeRestrict_surjective
  have hker (w : F) : q w = 1 ↔ ∀ n, (M n).φ w = 1 :=
    ⟨fun h n => congrFun (congrArg Subtype.val h) n,fun h => Subtype.ext (funext h)⟩
  have hg := generated hq
  refine ⟨f.range,inferInstance,q,hq,hker,?_,?_,?_,Group.fg_iff.mpr ⟨_,hg,by simp⟩,hg⟩
  · intro w
    by_cases hw : q w = 1
    · exact Eventually.of_forall fun n => iff_of_true ((hker w).mp hw n) hw
    · have hnot := mt (hker w).mpr hw
      filter_upwards [he w (not_forall.mp hnot)] with n hn
      exact iff_of_false hn hw
  · apply Group.residuallyFinite_of_forall_exists_finite_monoidHom.{0}
    intro g hg
    obtain ⟨w,rfl⟩ := hq g
    obtain ⟨n,hn⟩ := not_forall.mp (mt (hker w).mpr hg)
    let e : f.range →* (M n).Q := {
      toFun := fun g => g.val n
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
    exact ⟨(M n).Q,(M n).grp,(M n).fin,e,hn⟩
  · intro g
    obtain ⟨w,rfl⟩ := hq g
    obtain ⟨k,hk⟩ := hb w
    refine ⟨k,?_⟩
    rw [← map_pow,hker]
    exact fun n => (map_pow (M n).φ w _).trans (hk n)

end GroupBetti.MW.LO
