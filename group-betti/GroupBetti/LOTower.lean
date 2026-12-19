-- group-betti/GroupBetti/LOTower.lean
import GroupBetti.LOTowerStep

/-! # A tower of finite models deciding the free words

The remaining budget at stage n is 1/(2^(n+1) l). Relation sets increase
and kernels decrease. Every identity in the diagonal product is eventually
forced in all finite p-models of the stage rules.
-/
namespace GroupBetti.MW.LO
open Filter Finset
open scoped Classical
variable {l : ℕ}

private theorem budget (hp : l.Prime) (X : ℕ → Stage l)
    (h0 : (X 0).D = ∅)
    (h : ∀ n : ℕ, cost (X (n+1)).D ≤ cost (X n).D + 1/((2^(n+2)*l:ℕ):ℝ)) :
    ∀ n : ℕ, cost (X n).D ≤ 1 / (2*(l:ℝ)) := by
  have hl : 0 < (l:ℝ) := Nat.cast_pos.mpr hp.pos
  have hb (n : ℕ) : cost (X n).D + 1/(2^(n+1)*(l:ℝ)) ≤ 1 / (2*(l:ℝ)) := by
    induction n with
    | zero => simp [h0,cost]
    | succ n ih =>
      have he : 1/(2^(n+1)*(l:ℝ)) = 2 * (1/(2^(n+2)*(l:ℝ))) := by
        rw [show n+2 = (n+1)+1 by rfl, pow_succ (2:ℝ) (n+1)]
        field_simp
      have hh := h n
      push_cast at hh
      change cost (X (n+1)).D + 1/(2^(n+2)*(l:ℝ)) ≤ _
      linarith only [he,hh,ih]
  exact fun n => (le_add_of_nonneg_right (by positivity)).trans (hb n)

theorem tower (hp : l.Prime) :
    ∃ (M : ℕ → Model l) (D : ℕ → Rules), (∀ n, Exact (D n) (M n)) ∧
      (∀ n, cost (D n) ≤ 1 / (2*(l:ℝ))) ∧
      (∀ w : F, ∃ k : ℕ, ∀ n, (M n).φ w ^ (l^k) = 1) ∧
      (∀ w : F, (∀ n, (M n).φ w = 1) → ∀ᶠ n in atTop, Forced l (D n) w) ∧
      (∀ w : F, (∃ n, (M n).φ w ≠ 1) → ∀ᶠ n in atTop, (M n).φ w ≠ 1) := by
  have hmk : Function.Surjective (@FreeGroup.mk Bool) := by
    rintro ⟨L⟩
    exact ⟨L,rfl⟩
  let : Countable F := hmk.countable
  obtain ⟨words,hw⟩ := exists_surjective_nat F
  have hl := hp.pos
  choose next hnext using fun (n : ℕ) (X : Stage l) =>
    step hp X (words n) (2^(n+2)*l) (by positivity)
  let X : ℕ → Stage l := Nat.rec (initial l) next
  have h (n : ℕ) : Progress (X n) (X (n+1)) (words n) (2^(n+2)*l) := hnext n (X n)
  have hr {i j : ℕ} (hij : i ≤ j) : (X i).D ⊆ (X j).D := by
    induction hij with
    | refl => exact subset_rfl
    | step hle ih => exact Subset.trans ih (h _).rules
  have hm {i j : ℕ} (hij : i ≤ j) (w : F) : (X j).M.φ w = 1 → (X i).M.φ w = 1 := by
    induction hij with
    | refl => exact id
    | step hle ih => exact fun hh => ih ((h _).maps w hh)
  refine ⟨fun n => (X n).M, fun n => (X n).D, fun n => (X n).exactOrder,
    budget hp X rfl (fun n => (h n).small),?_,?_,?_⟩
  · intro w
    obtain ⟨i,rfl⟩ := hw w
    obtain ⟨k,hk⟩ := (h i).bound
    refine ⟨k,fun n => ?_⟩
    rcases le_total n (i+1) with hn|hn
    · rw [← map_pow]
      apply hm hn
      rw [map_pow]
      exact hk _ (sat_exact (X (i+1)).exactOrder)
    · exact hk _ fun r hr' => sat_exact (X n).exactOrder _ (hr hn hr')
  · intro w hall
    obtain ⟨i,rfl⟩ := hw w
    filter_upwards [eventually_ge_atTop i] with n hn
    intro N hN
    exact (h i).decide (hall (i+1)) N (fun r hr' => hN _ (hr hn hr'))
  · rintro w ⟨i,hi⟩
    filter_upwards [eventually_ge_atTop i] with n hn
    exact fun h => hi (hm hn w h)

end GroupBetti.MW.LO
