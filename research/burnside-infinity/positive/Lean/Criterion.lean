-- codex-2f29
import Tail
import Discount
namespace Frontier
open Burnside5.Burnside Finset

/-- Bounded spellings as a finite set. -/
noncomputable def ball (n : ℕ) := (small (n+1)).toFinset
theorem mem_ball {w : W} {n : ℕ} : w ∈ ball n ↔ len w ≤ n := by
  rw [ball,Set.Finite.mem_toFinset,Set.mem_ofPred,Nat.lt_succ_iff]

/-- The two automaton hypotheses are Weight and Potential. Tail is the
unresolved growth hypothesis. No HWW data enter this implication. -/
theorem infinite_of_tail (v : Weight) (p : Potential v) (tail : Tail v) :
    Infinite Free.B := by
  classical
  apply infinite_of_budgets
  intro n
  let S := (ball n).filter Geo
  let D := (ball n).filter (Visible v)
  have gs (w : W) : w ∈ S ↔ len w ≤ n ∧ Geo w := by simp only [S,mem_filter,mem_ball]
  have gd (w : W) : w ∈ D ↔ len w ≤ n ∧ Visible v w := by simp only [D,mem_filter,mem_ball]
  have pre (w : W) (i : Bool) (h : w * letter i ∈ S) : w ∈ S := by
    obtain ⟨le,k⟩ := (gs _).mp h
    rw [len_mul,len_letter] at le
    exact (gs _).mpr ⟨by omega,(factors k).1⟩
  have avg := average S (score v) (mass v) p.z pre p.root p.nonneg (fun w _ => p.step w)
  refine ⟨⟨S,D,score v,fun d => (100/87)*(25/46)^len d,
    (gs 1).mpr ⟨by simp,geo_one⟩,?_,?_,?_,fun w _ _ => score_grow v w,?_,?_,
    toll tail n D (fun d hd => ((gd d).mp hd).symm)⟩⟩
  · simpa [score] using v.root
  · intro w
    apply mul_nonneg (pow_nonneg (by norm_num) _)
    rcases v.lo w with h|h <;> linarith
  · intro w hw
    obtain ⟨le,h⟩ := (gs w).mp hw
    exact ⟨le,fun z hz e => h z hz (sound e)⟩
  · intro w hw hw' i h
    have le : len (w*letter i) ≤ n := by rw [len_mul,len_letter]; omega
    by_cases g : Geo (w*letter i)
    · exact Or.inl ((gs _).mpr ⟨le,g⟩)
    obtain ⟨u,d,gu,cd,e⟩ := split_bad w i ((gs w).mp hw).2 g
    rw [← e,len_mul] at le
    refine Or.inr ⟨u,(gs u).mpr ⟨by omega,gu⟩,d,(gd d).mpr
      ⟨by omega,cd,u,gu,?_⟩,e⟩
    intro hz
    rw [← e,score,hz,mul_zero] at h
    exact h rfl
  · intro d _
    apply le_trans (sum_le_sum (s := S) (fun u _ => score_upper v u d))
    rw [← sum_mul]
    have aux := mul_le_mul_of_nonneg_right avg
      (show (0:ℚ) ≤ (25/46)^len d from pow_nonneg (by norm_num) _)
    linarith

/-- Finite B forces a large layer, already among the visible minimal obstructions. -/
theorem spike (v : Weight) (p : Potential v) (fin : Finite Free.B) :
    ∃ k : ℕ, 27 ≤ k ∧ ∃ T : Finset W, (∀ d ∈ T, Visible v d ∧ len d = k) ∧
        (38/25:ℚ)^k < T.card := by
  by_contra! h
  exact (infinite_of_tail v p h).false

#print axioms split_bad
#print axioms toll
#print axioms infinite_of_tail
#print axioms spike
end Frontier
