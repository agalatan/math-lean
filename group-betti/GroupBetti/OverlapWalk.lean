-- group-betti/GroupBetti/OverlapWalk.lean
import GroupBetti.OverlapIID

/-! # The law of an interior product of independent increments
A consecutive block of k increments in an n-step path has exactly the same
law as a k-step walk. The hypothesis on length is only needed for bounds on
the nonidentity elements transported by the conjugation action. -/
namespace GroupBetti.MW.Overlap
open Finset
open scoped Classical
noncomputable section

variable {G Ω ι : Type*} [Group G] [Fintype Ω] [Fintype ι] [DecidableEq ι]

theorem Law.split (μ : Law Ω) (i : ι) (A : (ι → Ω) → Prop) :
    (μ.iid ι).pr A =
      ∑ a, (μ.iid ι).pr (fun ω => A ω ∧ ω i = a) := by
  unfold Law.pr
  rw [sum_comm]
  apply sum_congr rfl
  intro ω _
  by_cases h : A ω <;> simp [h]

theorem Law.atom (μ : Law Ω) (a : Ω) : μ.pr (fun x => x = a) = μ.w a := by
  simp [Law.pr]

theorem block_rec (μ : Law Ω) (step : Ω → G) {u m n : ℕ} (hm : u ≤ m)
    (hn : m < n) (C : G → Prop) :
    (μ.iid (Fin n)).pr (fun ω => C (seg (walk step ω) u (m+1))) =
      ∑ a, μ.w a * (μ.iid (Fin n)).pr (fun ω => C (seg (walk step ω) u m * step a)) := by
  let i : Fin n := ⟨m,hn⟩
  rw [μ.split i]
  apply sum_congr rfl
  intro a _
  let D := fun j : Fin n => j = i
  let A (ω : Fin n → Ω) := C (seg (walk step ω) u m * step a)
  let F (ω : Fin n → Ω) := ω i = a
  have he : (fun ω : Fin n → Ω => C (seg (walk step ω) u (m+1)) ∧ ω i = a)
      = fun ω => A ω ∧ F ω := by
    funext ω
    have e : walk step ω (m+1) = walk step ω m * step (ω i) := by
      simp only [walk,dite_eq_left hn,i]
    by_cases h : ω i = a <;> simp [A,F,h,seg,e,mul_assoc]
  rw [he, μ.independent D A F]
  · unfold F
    rw [μ.marginal i (fun x => x = a), μ.atom]
  · intro ω η
    have hs : seg (walk step (splice D ω η)) u m = seg (walk step ω) u m := by
      apply seg_agree step hm
      intro j _ hj
      have h : ¬ D j := by
        intro hji
        change j = i at hji
        rw [hji] at hj
        exact lt_irrefl _ hj
      simp [splice,h]
    unfold A
    rw [hs]
  · intro ω η
    simp [F,splice,D]

theorem block_eq (μ : Law Ω) (step : Ω → G) (u k v n m : ℕ) (hn : u+k ≤ n)
    (hm : v+k ≤ m) (C : G → Prop) :
    (μ.iid (Fin n)).pr (fun ω => C (seg (walk step ω) u (u+k))) =
    (μ.iid (Fin m)).pr (fun ω => C (seg (walk step ω) v (v+k))) := by
  induction k generalizing C with
  | zero =>
    simp only [Nat.add_zero, seg,inv_mul_cancel]
    by_cases h : C 1 <;> simp [h, Law.pr,Law.total]
  | succ k ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc v k,
      block_rec μ step (show u ≤ u+k by omega) (by omega),
      block_rec μ step (show v ≤ v+k by omega) (by omega)]
    apply sum_congr rfl
    intro a _
    rw [ih (by omega) (by omega) (fun z => C (z * step a))]

theorem block_law (μ : Law Ω) (step : Ω → G) {u v n : ℕ} (hu : u ≤ v)
    (hv : v ≤ n) (C : G → Prop) :
    (μ.iid (Fin n)).pr (fun ω => C (seg (walk step ω) u v)) =
    (μ.iid (Fin (v-u))).pr (fun ω => C (walk step ω (v-u))) := by
  simpa only [Nat.zero_add,Nat.add_sub_of_le hu,seg,walk,inv_one,one_mul] using
    block_eq μ step u (v-u) 0 n (v-u) (by omega) (by omega) C

/-- Uniform probability masses of endpoints of ordinary and conjugation walks
of lengths t through n give all block bounds, including the conditional ones. -/
theorem atoms_of_endpoints (μ : Law Ω) (step : Ω → G) (len : G → ℕ)
    (n t B : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (hstart : len 1 = 0) (hmul : ∀ a b, len (a * b) ≤ len a + len b)
    (hinv : ∀ a, len a⁻¹ = len a) (hstep : ∀ x, len (step x) ≤ 1)
    (hreg : ∀ k, t ≤ k → k ≤ n → ∀ z,
      (μ.iid (Fin k)).pr (fun ω => walk step ω k = z) ≤ r)
    (hconj : ∀ k, t ≤ k → k ≤ n → ∀ a b, a ≠ 1 → len a ≤ B + 2*n →
      (μ.iid (Fin k)).pr (fun ω => walk step ω k * a * (walk step ω k)⁻¹ = b)
      ≤ r) :
    AtomBounds (μ.iid (Fin n)) (walk step) len n t B r := by
  refine iid_atoms μ step len n t B hr hstart hmul hinv hstep ?_ ?_
  · intro u v huv hv z
    rw [block_law μ step (show u ≤ v by omega) hv (fun x => x = z)]
    exact hreg _ (by omega) (by omega) z
  · intro u v huv hv a b ha hl
    rw [block_law μ step (show u ≤ v by omega) hv (fun x => x * a * x⁻¹ = b)]
    exact hconj _ (by omega) (by omega) a b ha hl

end
end GroupBetti.MW.Overlap
