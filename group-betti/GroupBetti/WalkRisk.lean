-- group-betti/GroupBetti/WalkRisk.lean
import GroupBetti.RandomAvoidance
import GroupBetti.VisibleIID
import GroupBetti.OverlapWalk

/-! # Independent right products and uniform avoidance -/
noncomputable section
namespace GroupBetti.MW
open Finset Overlap Real
open scoped Classical
variable {G Ω : Type*} [Group G] [Fintype Ω] {μ : Law Ω}
    {step : Ω → G} {A S : Finset G} {n M T t q k : ℕ} {len : G → ℕ}
    {f : G → ℝ} {y : G} {δ L r a C H p s : ℝ} {b e d : ℕ → ℝ}

def walkRisk (μ : Law Ω) (step : Ω → G) (n : ℕ)
    (I : Type*) [Fintype I] [DecidableEq I] (A : Finset G) (M : ℕ) :=
  risk (μ.iid (Fin n)) (fun ω => walk step ω n) I A M

structure WalkInput (μ : Law Ω) (step : Ω → G) (f : G → ℝ) (y : G)
    (a C : ℝ) (b : ℕ → ℝ) : Prop where
  mean : ∀ z, Visible.expect μ (fun x => signal f (step x) z) = 0
  first : a ≤ Visible.expect μ (fun x => |signal f (step x) y|)
  energy : ∀ x (A : Finset G), ∑ z ∈ A, (signal f (step x) z)^2 ≤ C
  pos : ∀ i, 0 ≤ b i
  atom : ∀ i z, (μ.iid (Fin i)).pr (fun ω => walk step ω i = z) ≤ b i

theorem WalkInput.visible (w : WalkInput μ step f y a C b)
    (hp : Visible.Parameters n k a (fun i => C * b i) δ H p s e d)
    (hc : ((2 * (2 * (4 * t + 1)) : ℕ) : ℝ) < p * (n/(2*k) : ℕ) / 8) :
    (μ.iid (Fin n)).pr (fun ω => ¬ 2 * (2 * (4 * t + 1)) <
        (level f (walk step) y n δ ω).card) ≤
      2 * exp (-(s * p * (n/(2*k) : ℕ) / 16)) := by
  refine le_trans ?_ (Visible.visibility μ step f y (fun _ => 0)
    w.mean w.first w.energy w.pos ?_ hp)
  · apply Law.mono
    intro ω hw
    simp only [sub_zero]
    exact lt_of_le_of_lt (Nat.cast_le.mpr (le_of_not_gt hw)) hc
  · intro j i hi z
    rw [block_law μ step (show j ≤ j+i by omega) hi.le (fun x => x = z),
      Nat.add_sub_cancel_left]
    exact w.atom i z

def tolerance (n M : ℕ) (δ : ℝ) := δ / (((M:ℝ)+2)*(2*n+2))
theorem threshold_tol (n M : ℕ) (δ : ℝ) :
    threshold n M (tolerance n M δ) = δ := by
  unfold threshold tolerance
  rw [mul_div_cancel₀ _ (by positivity)]


theorem walkRisk_bound (w : WalkInput μ step f y a C b)
    (h : Control f len q L) (hl : Length len) (ha : ∀ a ∈ A, len a ≤ T)
    (hs : ∀ a ∈ S, len a ≤ 1) (hs' : ∀ x, step x ∈ S)
    (ht : 1 ≤ t) (htn : t ≤ n) (hd : 0 < δ)
    (hh : AtomBounds (μ.iid (Fin n)) (walk step) len n t (radius n M T) r)
    (hp : Visible.Parameters n k a (fun i => C * b i) δ H p s e d)
    (hc : ((2 * (2 * (4 * t + 1)) : ℕ) : ℝ) < p * (n/(2*k) : ℕ) / 8)
    (I : Type*) [Fintype I] [DecidableEq I] :
    walkRisk μ step n I A M ≤
      cost (Fintype.card I) n A.card (labelBudget S.card A.card
        (cap L (tolerance n M δ) (1+T+radius n M T) q)) * r +
      Fintype.card I * (2 * exp (-(s * p * (n/(2*k) : ℕ) / 16))) := by
  refine risk_bound (y := y) h (by unfold tolerance; positivity) hl ha hs ht htn
    (fun ω => rfl) ?_ hh ?_ I
  · intro ω j hj
    simpa [walk,hj] using hs' (ω ⟨j,hj⟩)
  · rw [threshold_tol]
    exact w.visible hp hc

end GroupBetti.MW
