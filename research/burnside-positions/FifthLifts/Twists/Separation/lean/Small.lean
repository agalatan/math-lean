-- codex-2f29, #167.
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic

/-! A rank-12 nilpotent row witness. -/
namespace Small
abbrev n : ℕ := 12
def entries : List (List (ℕ × ℕ × ℕ)) :=
  [
    [(2,0,1),(3,1,1),(4,0,3),(5,1,3),(7,1,1),(7,2,1),(7,3,1),(7,4,3),(9,0,1),(9,1,3),(9,2,3),
     (9,3,4),(9,4,4),(9,5,3),(9,6,2),(10,8,1),(11,10,1)],
    [(4,2,1),(5,3,1),(6,4,1),(8,5,1),(9,7,1),(10,9,1)],
    [(4,2,1),(5,3,1),(6,4,1),(7,4,4),(8,5,1),(9,0,4),(9,2,1),(9,4,2),(9,6,1),(9,7,1),(10,0,2),
     (10,2,2),(10,4,4),(10,6,3),(10,9,1)],
    [(7,2,3),(7,4,4),(9,0,4),(9,4,2),(9,6,1)],
    [(1,0,1),(3,2,1),(5,4,1),(6,0,1),(7,0,4),(7,2,4),(7,4,4),(8,6,1),(9,0,1),(9,2,4),(9,4,4),
     (9,6,1),(10,6,1)]
  ]

abbrev M := Matrix (Fin n) (Fin n) (ZMod 5)

def gen (k : ℕ) : M :=
  Matrix.of fun i j ↦
    (((entries[k % 5]!).find? (fun (u,v,_) ↦ i.val == u && j.val == v)).getD (0,0,0)).2.2


abbrev V := Vector (Vector (ZMod 5) n) n
def cache (a : M) : V := Vector.ofFn fun i ↦ Vector.ofFn fun j ↦ a i j
def toM (t : V) : M := Matrix.of fun i j ↦ t[i.val][j.val]

theorem cache_eq (a : M) : toM (cache a) = a := by
  ext i j
  simp [cache,toM]

def mul (a b : V) := cache (toM a * toM b)
theorem mul_eq (a b : V) : toM (mul a b) = toM a * toM b := cache_eq _
def A (i : ℕ) : V := cache (1 + gen i)
def inv (i : ℕ) := let b := mul (A i) (A i); mul b b
def z (i : ℕ) := mul (mul (A (i+1)) (mul (A i) (A i))) (inv (i+2))

def run (s : String) (i : ℕ) : V :=
  (s.toList.foldl (fun (a,k) c ↦
    if c == 'x' then (a,k+4) else if c == 'X' then (a,k+1) else
    (mul a (if c == 'y' then A k else inv k),k)) (cache 1,i)).1

def we := "YXyXYxxyXXYxxyXYXyxYxyXYXyxxYXXyxxYXyXYxyx"
def ee := "YXYxyXyx"

theorem basic (i : Fin 5) : mul (A i) (inv i) = cache 1 ∧ mul (A i) (z i) = mul (z i) (A i) := by
  revert i
  native_decide

theorem separated :
    mul (run we 0) (run ee 0) ≠ mul (run ee 0) (run we 0) := by
  native_decide

theorem mat_separated :
    toM (run we 0) * toM (run ee 0) ≠ toM (run ee 0) * toM (run we 0) := by
  exact fun h ↦ separated (congrArg cache h)

theorem mat_basic (i : Fin 5) :
    (1 + gen i)^5 = (1:M) ∧
    Commute (1 + gen i)
      ((1 + gen (i.val+1)) * (1 + gen i)^2 * (1 + gen (i.val+2))^4) := by
  obtain ⟨p,q⟩ := basic i
  have p' := congrArg toM p
  have q' := congrArg toM q
  simp only [inv, z, A, mul_eq, cache_eq] at p' q'
  constructor
  · simpa only [show (5:ℕ) = 1 + ((1+1)+(1+1)) by decide, pow_add, pow_one] using p'
  · change _ * _ = _ * _
    simpa only [show (4:ℕ) = 2+2 by decide, pow_add, pow_two] using q'

private theorem pattern (i j : Fin 5) :
    mul (run we i) (run ee j) ≠ mul (run ee j) (run we i) ↔ i = 0 ∧ j = 0 := by
  revert i j
  native_decide

theorem mat_pattern (i j : Fin 5) :
    ¬ Commute (toM (run we i)) (toM (run ee j)) ↔ i = 0 ∧ j = 0 := by
  rw [← pattern i j]
  constructor
  · exact fun h e ↦ h (by change _ * _ = _ * _; simpa only [mul_eq] using congrArg toM e)
  · exact fun h e ↦ h (congrArg cache e.eq)

def fifth (v : V) := let q := mul v v; mul v (mul q q)

private theorem test_orders (i : Fin 5) :
    fifth (run we i) = cache 1 ∧ fifth (run ee i) = cache 1 := by
  revert i
  native_decide

theorem mat_orders (i : Fin 5) :
    (toM (run we i))^5 = 1 ∧ (toM (run ee i))^5 = 1 := by
  obtain ⟨p,q⟩ := test_orders i
  constructor
  · simpa only [show (5:ℕ) = 1 + ((1+1)+(1+1)) by decide, pow_add, pow_one, fifth, mul_eq,
      cache_eq] using congrArg toM p
  · simpa only [show (5:ℕ) = 1 + ((1+1)+(1+1)) by decide, pow_add, pow_one, fifth, mul_eq,
      cache_eq] using congrArg toM q


theorem top_difference :
    (toM (run we 0) * toM (run ee 0)) 11 0 -
    (toM (run ee 0) * toM (run we 0)) 11 0 = 3 := by
  rw [← mul_eq, ← mul_eq]
  native_decide

theorem mixed_fails : toM (run "yxyxyxyxyx" 0) ≠ 1 := by
  have p : toM (run "yxyxyxyxyx" 0) 11 10 ≠ (1:M) 11 10 := by native_decide
  exact fun h ↦ p (by rw [h])

#print axioms cache_eq
#print axioms mul_eq
#print axioms basic
#print axioms separated
#print axioms mat_separated
#print axioms mat_basic
#print axioms mat_pattern
#print axioms mat_orders
#print axioms top_difference
#print axioms mixed_fails

end Small
