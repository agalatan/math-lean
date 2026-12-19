-- group-betti/GroupBetti/OrderPositive.lean
import GroupBetti.OrderWalk

/-! # Positive words and returns -/
namespace GroupBetti.MW.Order
open Finset Overlap
open scoped Classical
noncomputable section

variable {G Ω : Type*} [Group G] [Fintype Ω] {μ : Law Ω} {X : Ω → G}

/-- A word in positive-mass letters supplies a positive endpoint atom. -/
theorem word_atom (μ : Law Ω) (X : Ω → G) (l : List Ω)
    (hl : ∀ i ∈ l, 0 < μ.w i) :
    0 < (μ.iid (Fin l.length)).pr (fun ω => endpt X l.length ω = (l.map X).prod) := by
  induction l with
  | nil => simp [endpt,walk,Law.pr,Law.iid]
  | cons i l ih =>
    rw [List.length_cons,List.map_cons,List.prod_cons]
    unfold endpt
    rw [endpoint_rec μ X l.length (fun z => z = X i * (l.map X).prod)]
    apply lt_of_lt_of_le _ (single_le_sum (a:=i)
      (fun a _ => mul_nonneg (μ.pos a) ((μ.iid _).nonneg _)) (mem_univ i))
    apply mul_pos (hl i (by simp))
    simp only [mul_right_inj]
    exact ih (fun a ha => hl a (by simp [ha]))

/-- The non-return case of the order theorem. Repeating the word produces
a return at a positive time if the original product has finite order. -/
theorem positive_infinite
    (hn : ∀ d : ℕ, 0 < d → (μ.iid (Fin d)).pr (fun ω => endpt X d ω = 1) = 0)
    (l : List Ω) (hl : l ≠ []) (hs : ∀ i ∈ l, 0 < μ.w i) :
    ¬ IsOfFinOrder (l.map X).prod := by
  intro hf
  let L : ℕ → List Ω := fun n => (List.replicate n l).flatten
  have hw (n : ℕ) : ((L n).map X).prod = (l.map X).prod ^ n := by
    induction n with
    | zero => simp [L]
    | succ n ih =>
      unfold L at *
      rw [List.replicate_succ,List.flatten_cons,List.map_append,List.prod_append,ih,pow_succ']
  have hp (n : ℕ) : 0 < n → 0 < (L n).length := by
    cases n with
    | zero => omega
    | succ n =>
      intro _
      simp only [L,List.replicate_succ,List.flatten_cons,List.length_append]
      have h := List.length_pos_iff.mpr hl
      omega
  have hh (n : ℕ) : ∀ a ∈ L n, 0 < μ.w a := by
    intro a ha
    obtain ⟨l',hl',ha'⟩ := List.mem_flatten.mp ha
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hl'
    exact hs _ ha'
  let n := orderOf (l.map X).prod
  have h := word_atom μ X (L n) (hh n)
  rw [hw n,pow_orderOf_eq_one,hn _ (hp n hf.orderOf_pos)] at h
  exact lt_irrefl _ h

end
end GroupBetti.MW.Order
