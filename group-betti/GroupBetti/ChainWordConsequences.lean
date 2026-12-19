-- group-betti/GroupBetti/ChainWordConsequences.lean
import GroupBetti.ChainWord
import Mathlib.GroupTheory.FreeGroup.Reduce

/-! # Ordinary girth and laws from simultaneous avoidance -/
namespace GroupBetti.MW
variable {G H I : Type*} [Group G] [Group H]

theorem Avoid.mono {X : I → G} {A B : Set G} {d N : ℕ} (h : Avoid X A N)
    (hs : B ⊆ A) (hle : d ≤ N) : Avoid X B d := by
  intro w z hw hl hr ha hz
  exact h w z hw (hl.trans hle) hr (fun x hx => hs (ha x hx)) (hs hz)

private theorem pure_read (X : I → G) (w : List (I × Bool)) :
    read X 1 (w.map fun t => ((1 : G),t)) = Girth.eval X w := by
  induction w with
  | nil => simp [read, Girth.eval]
  | cons t w ih =>
    obtain ⟨i,b⟩ := t
    cases b <;> simp only [Girth.eval, ← ih] <;> simp [read, part, signed]

theorem Avoid.ordinary {X : I → G} {A : Set G} {N : ℕ} (h : Avoid X A N)
    (h1 : 1 ∈ A) : Girth.GirthGT X N := by
  intro w hw hr hl he
  rw [← pure_read] at he
  refine h _ _ (by simpa) (by simpa) ?_ ?_ h1 he
  · rw [List.isChain_map]
    exact hr.imp fun _ _ hxy => Or.inr hxy
  · intro l hl
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hl
    exact h1

theorem Avoid.upstairs {π : G →* H} {X : I → G} {A : Set H} {N : ℕ}
    (h : Avoid (π ∘ X) A N) (h1 : 1 ∈ A) : Girth.GirthGT X N :=
  Girth.lift_girth π (h.ordinary h1)

theorem eval_eq_lift (X : I → G) (w : List (I × Bool)) :
    Girth.eval X w = FreeGroup.lift X (FreeGroup.mk w) := by
  rw [FreeGroup.lift_mk]
  induction w with
  | nil => simp [Girth.eval]
  | cons t w ih =>
    obtain ⟨i,b⟩ := t
    cases b <;> simp only [Girth.eval, ih, List.map_cons, List.prod_cons] <;> rfl

theorem Girth.GirthGT.free [DecidableEq I] {X : I → G} {N : ℕ}
    (h : Girth.GirthGT X N) {w : FreeGroup I} (hne : w ≠ 1)
    (hl : w.toWord.length ≤ N) : FreeGroup.lift X w ≠ 1 := by
  have hr : w.toWord.IsChain Girth.Adj := by
    have H := FreeGroup.isReduced_toWord (x := w)
    exact List.IsChain.imp (fun a b hab => by
      by_cases he : a.1 = b.1
      · exact Or.inr (hab he)
      · exact Or.inl he) H
  have H := h _ (mt FreeGroup.toWord_eq_nil_iff.mp hne) hr hl
  rwa [eval_eq_lift, FreeGroup.mk_toWord] at H

theorem Girth.GirthGT.pow_ne {X : I → G} {N : ℕ}
    (h : Girth.GirthGT X N) (i : I) {m : ℕ} (hp : 0 < m) (hm : m ≤ N) :
    X i ^ m ≠ 1 := by
  have he (j : ℕ) : Girth.eval X (List.replicate j (i,true)) = X i ^ j := by
    induction j with
    | zero => simp [Girth.eval]
    | succ j ih =>
      rw [List.replicate_succ, Girth.eval, ih, pow_succ']
  rw [← he]
  exact h _ (List.length_pos_iff.mp (by simpa))
    (List.isChain_replicate_of_rel _ (Or.inr rfl)) (by simpa)

theorem Girth.GirthGT.order_gt {X : I → G} {N : ℕ}
    (h : Girth.GirthGT X N) (i : I) (hfin : IsOfFinOrder (X i)) :
    N < orderOf (X i) :=
  lt_of_not_ge fun hm => h.pow_ne i hfin.orderOf_pos hm (pow_orderOf_eq_one _)

/-- Positive-length mixed avoidance at all finite cutoffs excludes every
nontrivial group law on the given alphabet, including laws upstairs. -/
theorem lawless_of_avoidance (π : G →* H) {A : Set H} (h1 : 1 ∈ A)
    (h : ∀ N : ℕ, ∃ X : I → G, Avoid (π ∘ X) A N)
    {w : FreeGroup I} (hne : w ≠ 1) :
    ∃ X : I → G, FreeGroup.lift X w ≠ 1 := by
  classical
  obtain ⟨X,hX⟩ := h w.toWord.length
  exact ⟨X, (hX.upstairs h1).free hne le_rfl⟩

end GroupBetti.MW
