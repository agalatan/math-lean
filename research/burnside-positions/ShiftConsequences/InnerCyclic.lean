-- codex-2f29. Cyclic and unordered versions of the ordinary theorem.
import InnerMatches

namespace Burnside5.Burnside.InnerMatches
open Subgroup
open scoped Fin.NatCast
variable {G : Type*} [Group G]

def value (m n : G) (i : Fin 5) := inner m n i.val

private theorem reduce (five : Five G) (m n : G) (i : ℕ) :
    value m n (i : Fin 5) = inner m n i := by
  have hp : m^(i%5) = m^i := by
    calc
      _ = m^(i%5) * (m^5)^(i/5) := by rw [five,one_pow,mul_one]
      _ = _ := by rw [← pow_mul, ← pow_add,Nat.mod_add_div]
  unfold value inner q
  rw [show (i : Fin 5).val = i%5 from rfl, hp]

theorem cyclic (five : Five G) (m n : G) (j k h : Fin 5) (hk : k ≠ 0) (hh : h ≠ 0)
    (h1 : value m n j = value m n (j+h))
    (h2 : value m n (j+k) = value m n (j+k+h)) :
    Finite (closure ({m,n} : Set G)) := by
  have e1 : ((j.val + h.val : ℕ) : Fin 5) = j+h := by simp
  have e2 : ((j.val + k.val : ℕ) : Fin 5) = j+k := by simp
  have e3 : ((j.val + k.val + h.val : ℕ) : Fin 5) = j+k+h := by simp
  rw [← e1,reduce five] at h1
  rw [← e3,← e2,reduce five,reduce five] at h2
  exact finite_of_matches five m n j.val k.val h.val (by omega) (by omega) h1 h2

private theorem progression (i j k : Fin 5) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    i + j = k + k ∨ i + k = j + j ∨ j + k = i + i := by
  revert i j k
  decide +kernel

private theorem centered (five : Five G) (m n : G)
    {i j k : Fin 5} (hij : i ≠ j) (mid : i+k = j+j)
    (h1 : value m n i = value m n j)
    (h2 : value m n j = value m n k) : Finite (closure ({m,n} : Set G)) := by
  have h : j-i ≠ 0 := sub_ne_zero.mpr hij.symm
  have e : j + (j-i) = k := by
    rw [← add_sub_assoc, ← mid, add_comm, add_sub_cancel_right]
  apply cyclic five m n i (j-i) (j-i) h h
  · rwa [add_sub_cancel]
  · rwa [add_sub_cancel, e]

/-- The three values need only coincide. Their indices are arbitrary. -/
theorem any_three (five : Five G) (m n : G)
    (i j k : Fin 5) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (h1 : value m n i = value m n j)
    (h2 : value m n j = value m n k) : Finite (closure ({m,n} : Set G)) := by
  rcases progression i j k hij hjk hik with e | e | e
  · exact centered five m n hik e (h1.trans h2) h2.symm
  · exact centered five m n hij e h1 h2
  · exact centered five m n hij.symm e h1.symm (h1.trans h2)

#print axioms cyclic
#print axioms any_three
end Burnside5.Burnside.InnerMatches
