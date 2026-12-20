-- codex-2f29
import Frontier
namespace Frontier
open Burnside5.Burnside Filter

/-- At stage n, there is a word of length n not identified with a shorter one. -/
def Fresh (n : ℕ) : Prop :=
  ∃ w : W, len w = n ∧ ∀ v, len v < n → ¬forced n w v

/-- In the finite case, one finite cutoff suffices simultaneously for
all equalities in the whole growing ball, including its boundary. -/
theorem uniform (fin : Finite Free.B) :
    ∀ᶠ n in atTop, ∀ u v, len u ≤ n → len v ≤ n → ev u = ev v → forced n u v := by
  choose r hr using full
  have base : ∀ᶠ n in atTop, forced n 1 (r (ev 1)) := complete (hr _).symm
  have trans : ∀ᶠ n in atTop, ∀ (i : Bool) (b : Free.B),
      forced n (letter i * r b) (r (ev (letter i) * b)) := by
    refine eventually_all.mpr (fun i => eventually_all.mpr (fun b => complete ?_))
    rw [map_mul,hr,hr]
  have bounded : ∀ᶠ n in atTop, ∀ b, len (r b) < n :=
    eventually_all.mpr (fun b => eventually_gt_atTop _)
  filter_upwards [base, trans, bounded] with n b t small
  have reduce (u : W) (hu : len u ≤ n) : forced n u (r (ev u)) := by
    obtain ⟨l⟩ := u
    induction l with
    | nil => exact b
    | cons i l ih =>
      let w := FreeMonoid.ofList l
      change len (letter i * w) ≤ n at hu
      rw [len_mul, len_letter] at hu
      change forced n (letter i * w) (r (ev (letter i * w)))
      rw [map_mul]
      intro S
      have aux : len w < n := by omega
      exact S.equiv.trans ((S.left _ w _ aux (small _)).mpr (ih aux.le S)) (t i (ev w) S)
  intro u v hu hv e S
  have h := reduce u hu S
  rw [e] at h
  exact S.equiv.trans h (S.equiv.symm (reduce v hv S))

theorem small (n : ℕ) : Set.Finite {u : W | len u < n} := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (((Set.finite_singleton (1 : W)).union (ih.image (letter false * ·))).union
        (ih.image (letter true * ·))).subset ?_
    rintro ⟨_ | ⟨i,l⟩⟩ h
    · exact Or.inl (Or.inl rfl)
    change l.length + 1 < n + 1 at h
    cases i
    · exact Or.inl (Or.inr ⟨FreeMonoid.ofList l, Nat.lt_of_succ_lt_succ h, rfl⟩)
    · exact Or.inr ⟨FreeMonoid.ofList l, Nat.lt_of_succ_lt_succ h, rfl⟩

/-- A single empty layer is enough to prove finiteness. -/
theorem finite_of_empty (n : ℕ) (h : ¬ Fresh n) : Finite Free.B := by
  unfold Fresh at h
  push Not at h
  have shorten (w : W) : ∃ v, len v < n ∧ ev w = ev v := by
    induction w using WellFounded.induction (measure len).wf with
    | h w ih =>
      by_cases hw : len w < n
      · exact ⟨w, hw, rfl⟩
      let p := FreeMonoid.ofList (w.toList.take n)
      let s := FreeMonoid.ofList (w.toList.drop n)
      have hp : len p = n := by
        change (w.toList.take n).length = n
        exact (List.length_take.trans (min_eq_left (Nat.le_of_not_gt hw)))
      have e : w = p*s := by
        unfold p s
        rw [← FreeMonoid.ofList_append, List.take_append_drop, FreeMonoid.ofList_toList]
      obtain ⟨v,hv,he⟩ := h p hp
      have lt : len (v*s) < len w := by
        have L := congrArg len e
        rw [len_mul,hp] at L
        rw [len_mul,L]
        omega
      obtain ⟨z,hz,hz'⟩ := ih (v*s) lt
      exact ⟨z,hz,by rw [e,map_mul,sound he,← map_mul,hz']⟩
  apply Set.finite_univ_iff.mp
  apply ((small n).image ev).subset
  intro b _
  obtain ⟨w,rfl⟩ := full b
  obtain ⟨v,hv,e⟩ := shorten w
  exact ⟨v,hv,e.symm⟩

theorem frontier_iff : Infinite Free.B ↔ ∀ n, Fresh n := by
  constructor
  · intro h n
    exact by_contra (fun bad => by have : Finite Free.B := finite_of_empty n bad; exact h.false)
  intro h
  constructor
  intro fin
  choose r hr using full
  obtain ⟨n,h1,h2⟩ := ((uniform fin).and
    (show ∀ᶠ n in atTop, ∀ b, len (r b) < n from
      eventually_all.mpr (fun b => eventually_gt_atTop _))).exists
  obtain ⟨w,hw,hn⟩ := h n
  exact hn _ (h2 (ev w)) (h1 _ _ hw.le (h2 _).le (hr _).symm)

#print axioms uniform
#print axioms finite_of_empty
#print axioms frontier_iff
end Frontier
