-- burnside-5/Burnside5/Core/Selector.lean
import Burnside5.Core.Base
import Mathlib.Data.Fintype.Basic

/-! Six uses of a word suffice to distinguish two possible behaviors
on a cyclic subgroup of order five. -/
namespace Burnside5.Burnside.Selector

/-- The nonzero entries of a zero-preserving function on the five residues. -/
def value (a b c d : Fin 4) : ℕ → ℕ
  | 0 => 0
  | 1 => a.val+1
  | 2 => b.val+1
  | 3 => c.val+1
  | _ => d.val+1

def coefficients : List ℕ := [1,1,2,1,4,3]

def run (f : ℕ → ℕ) (u : ℕ) : List ℕ → ℕ
  | [] => u
  | r :: rs => run f ((f u + r*u)%5) rs

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
theorem zero : ∀ a b c d : Fin 4, run (value a b c d) 1 coefficients = 0 := by
  decide +kernel

variable {G : Type*} [Group G]

def walk (F : G → G) (v : G) : List ℕ → G
  | [] => v
  | r :: rs => walk F (F v * v^r) rs

def select (H : G → G → G) (x y : G) := y * walk (H x) y coefficients

private theorem powers (y : G) (h : y^5 = 1) (k : ℕ) : y^k = y^(k%5) := by
  calc
    _ = y^(k%5 + 5*(k/5)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add,pow_mul,h,one_pow,mul_one]

theorem evaluate (F : G → G) (y : G) (h : y^5 = 1) (f : ℕ → ℕ)
    (e : ∀ t < 5, F (y^t) = y^(f t)) (rs : List ℕ) (t : ℕ) (ht : t < 5) :
    walk F (y^t) rs = y^(run f t rs) := by
  induction rs generalizing t with
  | nil => rfl
  | cons r rs ih =>
    rw [walk,run,e _ ht,← pow_mul,Nat.mul_comm t r,← pow_add,powers y h (f t + r*t)]
    exact ih _ (Nat.mod_lt _ (by decide))

/-- The hypotheses describe the restriction of H to each of the four
nonidentity powers of y. They do not presume a particular resulting exponent. -/
theorem selector (H : G → G → G) (x y : G) (h : y^5 = 1)
    (one : H x 1 = 1)
    (yes : Commute x y → ∀ t < 5, H x (y^t) = 1)
    (no : ¬Commute x y → ∀ t : ℕ, 0 < t → t < 5 → ∃ j : Fin 4, H x (y^t) = y^(j.val+1)) :
    (Commute x y → select H x y = 1) ∧ (¬Commute x y → select H x y = y) := by
  constructor
  · intro p
    have a := evaluate (H x) y h (fun _ => 0) (by simpa using yes p)
      coefficients 1 (by decide)
    rw [pow_one] at a
    change walk (H x) y coefficients = y^4 at a
    rw [select,a,← pow_succ',h]
  · intro p
    obtain ⟨a,ha⟩ := no p 1 (by decide) (by decide)
    obtain ⟨b,hb⟩ := no p 2 (by decide) (by decide)
    obtain ⟨c,hc⟩ := no p 3 (by decide) (by decide)
    obtain ⟨d,hd⟩ := no p 4 (by decide) (by decide)
    have e (t : ℕ) (ht : t < 5) : H x (y^t) = y^(value a b c d t) := by
      have hh : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
      rcases hh with rfl|rfl|rfl|rfl|rfl
      · simp [value,one]
      · exact ha
      · exact hb
      · exact hc
      · exact hd
    have eq := evaluate (H x) y h _ e coefficients 1 (by decide)
    rw [pow_one,zero,pow_zero] at eq
    rw [select,eq,mul_one]

end Burnside5.Burnside.Selector
