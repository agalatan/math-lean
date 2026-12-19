-- codex-2f29. Reduce arbitrary triples to the two matches with a fixed spacing.
import Collisions
import Weights
import Mathlib.Algebra.Group.Fin.Basic
open scoped Fin.NatCast

namespace ThreeShifts
variable {G : Type*} [Group G]

def value (v Y a t : G) (i : Fin 5) := diff v (R Y a t i.val)

private theorem reduce (five : ∀ x : G, x^5 = 1) (v Y a t : G) (i : ℕ) :
    value v Y a t (i : Fin 5) = diff v (R Y a t i) := by
  have hp : a^(i%5) = a^i := by
    calc
      _ = a^(i%5) * (a^5)^(i/5) := by rw [five,one_pow,mul_one]
      _ = _ := by rw [← pow_mul, ← pow_add,Nat.mod_add_div]
  unfold value R
  change diff v (Y⁻¹ * (a^(i%5)*t)^2) = _
  rw [hp]

/-- Group-theoretic inputs for the cyclic tests. In the application, the joint
centralizer is taken in ⟨a,t⟩ in the FC quotient and the row estimates
are obtained by projection to the class-six quotient. -/
def Inputs (v Y a t : G) : Prop :=
  ∀ (j k h : Fin 5), k ≠ 0 → h ≠ 0 →
    let w := cj v Y⁻¹
    let x := a^k.val
    let p := cj (a^h.val * cj (a^h.val) t⁻¹) (a^j.val)⁻¹
    (∀ u, Commute u x → Commute u p → u = 1) ∧
    (Commute w p → Commute w (cj p x⁻¹) →
     Commute w (cj w x) ∧ Commute (diff (diff w x) x) x)

theorem cyclic (five : ∀ x : G, x^5 = 1) (v Y a t : G) (hyp : Inputs v Y a t)
    (j k h : Fin 5) (hk : k ≠ 0) (hh : h ≠ 0)
    (h1 : value v Y a t j = value v Y a t (j+h))
    (h2 : value v Y a t (j+k) = value v Y a t (j+k+h)) : v = 1 := by
  obtain ⟨rigid,row⟩ := hyp j k h hk hh
  have e1 : ((j.val + h.val : ℕ) : Fin 5) = j+h := by simp
  have e2 : ((j.val + k.val : ℕ) : Fin 5) = j+k := by simp
  have e3 : ((j.val + k.val + h.val : ℕ) : Fin 5) = j+k+h := by simp
  rw [← e1,reduce five] at h1
  rw [← e3,← e2,reduce five,reduce five] at h2
  exact two_matches five v Y a t j.val k.val h.val h1 h2 rigid row

private theorem centered (five : ∀ x : G, x^5 = 1) (v Y a t : G) (hyp : Inputs v Y a t)
    {i j k : Fin 5} (hij : i ≠ j) (mid : i+k = j+j)
    (h1 : value v Y a t i = value v Y a t j)
    (h2 : value v Y a t j = value v Y a t k) : v = 1 := by
  have h : j-i ≠ 0 := sub_ne_zero.mpr hij.symm
  have e : j + (j-i) = k := by
    rw [← add_sub_assoc, ← mid, add_comm, add_sub_cancel_right]
  apply cyclic five v Y a t hyp i (j-i) (j-i) h h
  · rwa [add_sub_cancel]
  · rwa [add_sub_cancel, e]

/-- The three values need only coincide. Their indices are arbitrary. -/
theorem any_three (five : ∀ x : G, x^5 = 1) (v Y a t : G) (hyp : Inputs v Y a t)
    (i j k : Fin 5) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (h1 : value v Y a t i = value v Y a t j)
    (h2 : value v Y a t j = value v Y a t k) : v = 1 := by
  rcases progression i j k hij hjk hik with e | e | e
  · exact centered five v Y a t hyp hik e (h1.trans h2) h2.symm
  · exact centered five v Y a t hyp hij e h1 h2
  · exact centered five v Y a t hyp hij.symm e h1.symm (h1.trans h2)

#print axioms cyclic
#print axioms any_three
end ThreeShifts
