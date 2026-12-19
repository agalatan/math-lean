-- BurnsideCocycles/Kernel.lean
import BurnsideCocycles.Base

noncomputable section
namespace Burnside
open scoped Pointwise
variable {G : Type*} [Group G] [DecidableEq G]

def walk (S : Finset G) (f : G → ℝ) (y : G) : ℝ :=
  (∑ s ∈ S, f (s⁻¹ * y)) / S.card

def deltaOne (y : G) : ℝ := if y = 1 then 1 else 0

def Expands (S : Finset G) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ A : Finset G, (1+ε) * (A.card : ℝ) ≤ ((S * A).card : ℝ)

theorem walk_support (S : Finset G) (n : ℕ) :
    Function.support ((walk S)^[n] (deltaOne (G := G))) ⊆ ↑(S ^ n) := by
  induction n with
  | zero =>
    simp [Function.support, deltaOne]
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    intro y hy
    by_contra hn
    have hz (s : G) (hs : s ∈ S) : ((walk S)^[n] deltaOne) (s⁻¹ * y) = 0 := by
      by_contra h
      have hh := Finset.mul_mem_mul hs (Finset.mem_coe.mp (ih h))
      exact hn (Finset.mem_coe.mpr (by simpa only [mul_inv_cancel_left] using hh))
    exact hy (by rw [walk, Finset.sum_eq_zero hz, zero_div])

end Burnside
