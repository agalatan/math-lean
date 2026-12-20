import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
Cost certificates for the (4,4) sublist. The group projection and the finite
enumerations producing bounds on term scores are inputs, not Lean theorems.
-/
namespace Star44

abbrev K := ZMod 5
abbrev Chain (n : ℕ) := Fin n → K
abbrev Weights (n : ℕ) := Fin n → ℕ × ℕ

def left (x : K) : ℕ :=
  match x.val with
  | 0 => 0
  | 1 => 6
  | 2 => 2
  | 3 => 3
  | _ => 4

def right (x : K) : ℕ :=
  match x.val with
  | 0 => 0
  | 1 => 4
  | 2 => 3
  | 3 => 2
  | _ => 1

theorem left_sub : ∀ a b : K, left (a+b) ≤ left a + left b := by decide
theorem right_sub : ∀ a b : K, right (a+b) ≤ right a + right b := by decide

variable {n : ℕ}

def score (w : Weights n) (v : Chain n) : ℕ :=
  ∑ e, ((w e).1 * left (v e) + (w e).2 * right (v e))

theorem score_sub (w : Weights n) (x y : Chain n) :
    score w (x + y) ≤ score w x + score w y := by
  unfold score
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Pi.add_apply, add_add_add_comm ((w i).1 * left (x i)),
      ← Nat.mul_add, ← Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (left_sub _ _))
    (Nat.mul_le_mul_left _ (right_sub _ _))

theorem score_zero (w : Weights n) : score w 0 = 0 := by
  have h : left 0 = 0 ∧ right 0 = 0 := by decide
  simp [score, h.1, h.2]

theorem score_bound {ι : Type} (s : Finset ι) (w : Weights n)
    (v : ι → Chain n) : score w (∑ i ∈ s, v i) ≤ ∑ i ∈ s, score w (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [score_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (score_sub _ _ _).trans (Nat.add_le_add_left ih _)

def ones (n : ℕ) : Chain n := fun _ => 1

/-- A deletion order up to the target, with an edge certifying each deletion.
The unused columns may all have the same later index. -/
theorem forced_zero {I E : Type} [Fintype I] (v : I → E → K) (ord : I → ℕ)
    (target : I)
    (cert : ∀ i, ord i ≤ ord target → ∃ e, v i e ≠ 0 ∧
      ∀ j, j ≠ i → v j e ≠ 0 → ord j < ord i)
    (c : I → K) (dep : ∀ e, ∑ i, c i * v i e = 0) : c target = 0 := by
  classical
  have work : ∀ n : ℕ, ∀ i, ord i = n → n ≤ ord target → c i = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i eq hn
      obtain ⟨e, hit, earlier⟩ := cert i (by omega)
      have hs := dep e
      rw [Finset.sum_eq_single i] at hs
      · have field5 : ∀ a b : K, b ≠ 0 → a * b = 0 → a = 0 := by decide
        exact field5 _ _ hit hs
      · intro j _ ne
        by_cases nz : v j e = 0
        · rw [nz, mul_zero]
        · have lt := earlier j ne nz
          rw [eq] at lt
          rw [ih _ lt j rfl (le_trans lt.le hn), zero_mul]
      · simp
  exact work _ target rfl le_rfl


/-- At each priced coordinate one term may be designated to receive a
discount. The other nonzero terms must collectively pay at least as much. -/
theorem payment {m : ℕ} (a : Fin m → K) (h : ∑ i, a i = 0)
    (owner : Option (Fin m)) (price : ℕ) :
    (∑ i, if a i ≠ 0 ∧ owner = some i then price else 0) ≤
    ∑ i, if a i ≠ 0 ∧ owner ≠ some i then price else 0 := by
  classical
  cases owner with
  | none => simp
  | some i =>
    rw [Finset.sum_eq_single i]
    · by_cases hi : a i = 0
      · simp [hi]
      have other : ∃ j, j ≠ i ∧ a j ≠ 0 := by
        by_contra! h'
        rw [Finset.sum_eq_single i] at h
        · exact hi h
        · exact fun j _ hj => h' j hj
        · simp
      obtain ⟨j, ne, nz⟩ := other
      have hp := Finset.single_le_sum (f := fun k =>
        if a k ≠ 0 ∧ some i ≠ some k then price else 0)
        (fun k _ => Nat.zero_le _) (Finset.mem_univ j)
      simpa [hi, nz, Ne.symm ne] using hp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp

/-- Conditions for an integer certificate after grouping identical hits.
v contains the 75 normalized coordinates. a contains the actual contributions
to the priced exterior edges, where the target vanishes. -/
structure Check {m : ℕ} (E : Type) [Fintype E] (w : Weights 75)
    (cap : ℕ) (budget : Fin m → ℕ) where
  v : Fin m → Chain 75
  a : Fin m → E → K
  price : E → ℕ
  owner : E → Option (Fin m)
  demand : ∑ i, v i = ones 75
  outside : ∀ e, ∑ i, a i e = 0
  localBound : ∀ i, score w (v i) +
    (∑ e, if a i e ≠ 0 ∧ owner e ≠ some i then price e else 0) ≤
    cap * budget i + (∑ e, if a i e ≠ 0 ∧ owner e = some i then price e else 0)

theorem bound {m cap : ℕ} {E : Type} [Fintype E] {w : Weights 75}
    {budget : Fin m → ℕ} (c : Check E w cap budget) :
    score w (ones 75) ≤ cap * ∑ i, budget i := by
  have h := score_bound Finset.univ w c.v
  rw [c.demand] at h
  have hb := Finset.sum_le_sum (s := Finset.univ) fun i _ => c.localBound i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hb
  have he := Finset.sum_le_sum (s := Finset.univ) fun e _ =>
    payment (fun i => c.a i e) (c.outside e) (c.owner e) (c.price e)
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := E))] at he
  omega

def countWeights : Weights 75 := ![
  (7097, 0), (3434, 6231), (3290, 0), (4762, 0), (6044, 0),
  (7587, 0), (3142, 0), (9385, 0), (6196, 0), (4917, 0),
  (1111, 6213), (8012, 1955), (99, 0), (6234, 0), (0, 10145),
  (4887, 0), (7587, 0), (5675, 0), (0, 0), (0, 0),
  (7587, 0), (8918, 0), (2884, 0), (1519, 0), (0, 4862),
  (3440, 0), (7587, 0), (0, 0), (2395, 0), (5446, 0),
  (0, 0), (4101, 0), (5937, 0), (0, 0), (6455, 0),
  (0, 0), (9818, 0), (1931, 0), (2081, 0), (0, 0),
  (0, 0), (4947, 0), (0, 0), (4678, 0), (184, 4648),
  (2842, 5089), (4355, 0), (0, 5146), (2625, 0), (0, 0),
  (0, 0), (1245, 4359), (0, 0), (3401, 0), (631, 0),
  (1577, 0), (1211, 0), (0, 0), (788, 0), (81, 8386),
  (0, 14473), (11026, 1319), (0, 19322), (12882, 0), (11905, 0),
  (11570, 0), (11935, 0), (11307, 0), (11905, 0), (11905, 0),
  (10989, 0), (11447, 733), (11935, 0), (11935, 0), (12882, 0)]

def lengthWeights : Weights 75 := ![
  (0, 0), (58333, 0), (25000, 0), (181667, 0), (154167, 0),
  (225000, 0), (16667, 0), (87500, 0), (233333, 0), (127500, 0),
  (45833, 0), (0, 0), (17500, 5000), (151667, 0), (87500, 0),
  (145833, 0), (116667, 0), (112500, 0), (0, 0), (0, 0),
  (183333, 0), (30000, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (33333, 0), (0, 0), (0, 0), (90833, 0),
  (0, 0), (25000, 0), (8333, 0), (0, 0), (0, 0),
  (0, 0), (105833, 0), (0, 0), (36667, 0), (79167, 0),
  (0, 0), (0, 0), (0, 0), (20833, 0), (0, 0),
  (75833, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (15000, 0),
  (50000, 0), (83333, 0), (100000, 0), (100000, 0), (100000, 0),
  (100000, 0), (100000, 0), (100000, 0), (100000, 0), (100000, 0),
  (116667, 0), (116667, 0), (116667, 0), (116667, 0), (116667, 0)]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem count_exact : score countWeights (ones 75) = 2422000 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem length_exact : score lengthWeights (ones 75) = 24065000 := by
  decide +kernel

theorem columns {m : ℕ} {E : Type} [Fintype E]
    (c : Check E countWeights 100008 (fun _ : Fin m => 1)) : 28 ≤ 3 + m := by
  have h := bound c
  rw [count_exact] at h
  simp at h
  omega

theorem letters {m : ℕ} {E : Type} [Fintype E] {b : Fin m → ℕ}
    (c : Check E lengthWeights 100001 b) : 241 ≤ ∑ i, b i := by
  have h := bound c
  rw [length_exact] at h
  omega

theorem with_escape {m : ℕ} {E : Type} [Fintype E] {b : Fin m → ℕ}
    (c : Check E lengthWeights 100001 b) (passive : ℕ)
    (reserve : (∑ i, b i) + 22 ≤ passive) : 277 ≤ 14 + passive := by
  have := letters c
  omega

#print axioms columns
#print axioms letters
#print axioms with_escape
#print axioms forced_zero
end Star44
