-- group-betti/GroupBetti/LOCompact.lean
import GroupBetti.LOBase

/-! # Diagonal compactness for cocycles with bounded generator energy -/
noncomputable section
namespace GroupBetti.MW.LO
open BP Filter
open scoped Classical Topology RealInnerProductSpace lp
variable {l : ℕ}

theorem countF : Countable F := by
  have hm : Function.Surjective (FreeGroup.mk (α:=Bool)) := by
    intro u
    induction u using Quot.inductionOn with
    | _ v => exact ⟨v,rfl⟩
  exact hm.countable

theorem col_bound (M : ℕ → Model l) (c : ∀ n, F → H (M n).Q)
    (hc : ∀ n, Coc (M n).φ (c n))
    (h1 : ∀ n, ‖c n a‖^2 + ‖c n b‖^2 ≤ 1) (w : F) :
    ∃ B : ℝ, ∀ n x, ‖c n w x‖ ≤ B := by
  have h0 (n) (x : (M n).Q) : c n 1 x = 0 := by
    simpa using hc n 1 1 x
  induction w using FreeGroup.induction_on with
  | one => exact ⟨0,fun n x => by simp [h0]⟩
  | of i =>
    refine ⟨1,fun n x => (lp.norm_apply_le_norm (by norm_num) _ _).trans ?_⟩
    cases i
    · change ‖c n a‖ ≤ 1
      nlinarith [h1 n,sq_nonneg ‖c n b‖]
    · change ‖c n b‖ ≤ 1
      nlinarith [h1 n,sq_nonneg ‖c n a‖]

  | inv_of i ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨B,fun n x => ?_⟩
    have hh := hc n (FreeGroup.of i)⁻¹ (FreeGroup.of i) x
    rw [inv_mul_cancel,h0] at hh
    rw [eq_neg_of_add_eq_zero_left hh.symm,norm_neg]
    exact hB _ _
  | mul u v hu hv =>
    obtain ⟨A,hA⟩ := hu
    obtain ⟨B,hB⟩ := hv
    refine ⟨A+B,fun n x => ?_⟩
    rw [hc n]
    exact (norm_add_le _ _).trans (add_le_add (hA _ _) (hB _ _))

theorem diagonalize (M : ℕ → Model l) (c : ∀ n, F → H (M n).Q)
    (hc : ∀ n, Coc (M n).φ (c n))
    (h1 : ∀ n, ‖c n a‖^2 + ‖c n b‖^2 ≤ 1) :
    ∃ (j : ℕ → ℕ) (f : F → F → ℝ), StrictMono j ∧
      ∀ w u, Tendsto (fun n => c (j n) w ((M (j n)).φ u)) atTop (𝓝 (f w u)) := by
  have : Countable F := countF
  choose B hB using col_bound M c hc h1
  let v (n : ℕ) (p : F × F) := c n p.1 ((M n).φ p.2)
  let K (p : F × F) := Set.Icc (-(B p.1)) (B p.1)
  have hk : ∀ p, IsCompact (K p) := fun _ => isCompact_Icc
  have hv (n : ℕ) (p : F × F) : v n p ∈ K p :=
    abs_le.mp (by simpa only [Real.norm_eq_abs] using hB p.1 n ((M n).φ p.2))
  obtain ⟨f,_,j,hj,hf⟩ := (isCompact_pi_infinite hk).tendsto_subseq (x:=v) hv
  exact ⟨j,fun w u => f (w,u),hj,fun w u => tendsto_pi_nhds.mp hf (w,u)⟩

end GroupBetti.MW.LO
