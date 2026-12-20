-- codex-2f29. A single right coset comparison under either doubling twist.
import TwistTest
import Burnside5.Core.Single

namespace Burnside5.Burnside.TwistCase
open Subgroup TwistRow InfinitePermAndTwistRow

variable {G : Type*} [Group G] {a u : G} {k : ℕ}

def same (H : Subgroup G) (x y : G) : Prop := x * y⁻¹ ∈ H

theorem central {v : G} (ht : Twist a u k) (hv : v ∈ twistSub a u k) :
    Commute a v := by
  induction hv using Subgroup.closure_induction with
  | mem z hz =>
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact Commute.refl _
    · rw [Set.mem_singleton_iff.mp hz]
      exact marked ht
  | one => exact Commute.one_right _
  | mul _ _ _ _ hx hy => exact hx.mul_right hy
  | inv _ _ hx => exact hx.inv_right

/-- Hb a = Hb for b = a^u. -/
theorem sixth (h : Five G) (ht : Twist a u k) :
    Finite (closure ({a,u} : Set G)) ↔
      same (twistSub a u k) (cj a u * a) (cj a u) := by
  let b := cj a u
  constructor
  · intro f
    have e : Commute a b := (TwistRow.finite_pair_iff h a u k ht).mp f
    change b * a * b⁻¹ ∈ twistSub a u k
    rw [← e.eq,mul_assoc,mul_inv_cancel,mul_one]
    exact subset_closure (by simp)
  · intro he
    have e : Commute a (b * a * b⁻¹) := central ht he
    have s := Triangle.cj_comm e b
    rw [show cj (b * a * b⁻¹) b = a by unfold cj; group] at s
    exact (Single.adjacent h a u).mp (Fibonacci.finite_pair h s.symm)

end Burnside5.Burnside.TwistCase
