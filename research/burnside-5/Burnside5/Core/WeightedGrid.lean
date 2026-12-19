-- Burnside5/Core/WeightedGrid.lean
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Abel

namespace Burnside5

/-!
A finite-difference proof of the weighted grid test for ordered products.
No commutativity of the ambient algebra is assumed.
-/
namespace Burnside.Grid
variable {A ι : Type*} [Ring A]

structure Filtration (A : Type*) [Ring A] (n : ℕ) where
  part : ℕ → AddSubgroup A
  full : ∀ a, a ∈ part 0
  mono : ∀ {i j}, i ≤ j → part j ≤ part i
  mul : ∀ {i j a b}, a ∈ part i → b ∈ part j → a*b ∈ part (i+j)
  cutoff : ∀ {i a}, n < i → a ∈ part i → a = 0

def diff (i : ι) (f : List ι → A) (s : List ι) : A := f (i::s) - f s

def cost (w : ι → ℕ) : List ι → ℕ
  | [] => 0
  | i::s => w i + cost w s

variable {n : ℕ} (F : Filtration A n) (w : ι → ℕ)

def Deep : ℕ → ℕ → (List ι → A) → Prop
  | 0,d,f => ∀ s, f s ∈ F.part d
  | k+1,d,f => (∀ s, f s ∈ F.part d) ∧ ∀ i, Deep k (w i + d) (diff i f)

variable {F w} {f g : List ι → A} {d b k : ℕ}

theorem Deep.le (h : Deep F w k d f) (hb : b ≤ d) : Deep F w k b f := by
  induction k generalizing d b f with
  | zero => exact fun s => F.mono hb (h s)
  | succ k ih => exact ⟨fun s => F.mono hb (h.1 s),fun i => ih (h.2 i) (Nat.add_le_add_left hb _)⟩

theorem Deep.add (h : Deep F w k d f) (p : Deep F w k d g) :
    Deep F w k d (fun s => f s + g s) := by
  induction k generalizing d f g with
  | zero => exact fun s => (F.part d).add_mem (h s) (p s)
  | succ k ih =>
    refine ⟨fun s => (F.part d).add_mem (h.1 s) (p.1 s), ?_⟩
    intro i
    have e : diff i (fun s => f s + g s) = fun s => diff i f s + diff i g s := by
      funext s; unfold diff; exact add_sub_add_comm _ _ _ _
    rw [e]
    exact ih (h.2 i) (p.2 i)

theorem Deep.mul (h : Deep F w k d f) (p : Deep F w k b g) :
    Deep F w k (d+b) (fun s => f s * g s) := by
  induction k generalizing d b f g with
  | zero => exact fun s => F.mul (h s) (p s)
  | succ k ih =>
    refine ⟨fun s => F.mul (h.1 s) (p.1 s), ?_⟩
    intro i
    have e : diff i (fun s => f s * g s) =
        fun s => diff i f s * g s + f s * diff i g s + diff i f s * diff i g s := by
      funext s; unfold diff; simp only [sub_mul,mul_sub]; abel
    rw [e]
    have weaken {v : ℕ} {a : List ι → A} (u : Deep F w (k+1) v a) : Deep F w k v a := by
      clear h p ih e
      induction k generalizing v a with
      | zero => exact u.1
      | succ k ih => exact ⟨u.1,fun j => ih (u.2 j)⟩
    exact ((ih (h.2 i) (weaken p)).le (by omega)).add
      ((ih (weaken h) (p.2 i)).le (by omega)) |>.add ((ih (h.2 i) (p.2 i)).le (by omega))

theorem constant (a : A) (ha : a ∈ F.part d) : Deep F w k d (fun _ => a) := by
  induction k generalizing d a with
  | zero => exact fun _ => ha
  | succ k ih =>
    refine ⟨fun _ => ha, fun i => ?_⟩
    rw [show diff i (fun _ => a) = fun _ => 0 by funext; simp [diff]]
    exact ih 0 ((F.part _).zero_mem)

theorem interpolate (h : ∀ k, Deep F w k d f)
    (test : ∀ s, cost w s + d ≤ n → f s = 0) : ∀ s, f s = 0 := by
  intro s
  induction s generalizing d f with
  | nil =>
    by_cases e : d ≤ n
    · exact test [] (by simp [cost,e])
    · exact F.cutoff (Nat.lt_of_not_ge e) (h 0 [])
  | cons i s ih =>
    have hv : f s = 0 := ih h test
    have e : diff i f s = 0 := by
      apply ih (d := w i + d) (fun k => (h (k+1)).2 i)
      intro t ht
      rw [diff, test (i::t) (by rw [cost];omega), test t (by omega), sub_self]
    rwa [diff,hv,sub_zero] at e

variable [DecidableEq ι]

theorem atom (a : A) (i : ι) (ha : a - 1 ∈ F.part (w i))
    (v : A) (hv : v ∈ F.part d) : Deep F w k d (fun s => a ^ s.count i * v) := by
  have one {b : ℕ} {u : A} (hu : u ∈ F.part b) (s : List ι) :
      a ^ s.count i * u ∈ F.part b := by
    simpa only [zero_add] using F.mul (F.full (a ^ s.count i)) hu
  induction k generalizing d v with
  | zero => exact one hv
  | succ k ih =>
    refine ⟨one hv, fun j => ?_⟩
    by_cases h : j = i
    · subst j
      have e : diff i (fun s => a ^ s.count i * v) =
          fun s => a ^ s.count i * ((a-1) * v) := by
        funext s
        simp [diff,pow_succ,mul_sub,sub_mul,mul_assoc]
      rw [e]
      exact ih _ (F.mul ha hv)
    · have e : diff j (fun s => a ^ s.count i * v) = fun _ => 0 := by
        funext s
        simp [diff,h]
      rw [e]
      exact constant _ ((F.part _).zero_mem)

/-- The order of factors is fixed by the list of indices.
The test word supplies only the multiplicities in that product. -/
def ordered (z : ι → A) (indices : List ι) (s : List ι) :=
  (indices.map (fun i => z i ^ s.count i)).prod

theorem ordered_deep (z : ι → A) (hz : ∀ i, z i - 1 ∈ F.part (w i))
    (indices : List ι) : Deep F w k 0 (ordered z indices) := by
  induction indices with
  | nil => exact constant _ (F.full _)
  | cons i l ih =>
    have u : Deep F w k 0 (fun s => z i ^ s.count i) := by
      simpa only [mul_one] using atom (k := k) (z i) i (hz i) 1 (F.full _)
    exact u.mul ih

omit [DecidableEq ι] in
theorem power_deep (h : Deep F w k 0 f) (p : ℕ) :
    Deep F w k 0 (fun s => f s ^ p) := by
  induction p with
  | zero =>
    simp only [pow_zero]
    exact constant _ (F.full _)
  | succ p ih =>
    simp only [pow_succ]
    exact ih.mul h

/-- Finite differences prove correctness of the weighted grid check for
arbitrary filtered rings, including the truncated algebra in the external
lower bound. Repeated counts can be reduced separately when z i has finite order. -/
theorem power_grid (z : ι → A) (hz : ∀ i, z i - 1 ∈ F.part (w i))
    (indices : List ι) (p : ℕ)
    (test : ∀ s, cost w s ≤ n → ordered z indices s ^ p = 1) :
    ∀ s, ordered z indices s ^ p = 1 := by
  have zero : ∀ k, Deep F w k 0 (fun s => ordered z indices s ^ p + -1) :=
    fun k => (power_deep (ordered_deep (k := k) z hz indices) p).add (constant _ (F.full _))
  intro s
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg]
  exact interpolate zero (fun t h => by rw [test t h, add_neg_cancel]) s

omit [DecidableEq ι] in
theorem cost_filter (p : ι → Bool) (s : List ι) : cost w (s.filter p) ≤ cost w s := by
  induction s with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [List.filter_cons,cost]
    split
    · rw [cost];omega
    · omega

theorem short (z : ι → A) (hz : ∀ i, z i ^ 5 = 1) (s : List ι) :
    ∃ t : List ι, cost w t ≤ cost w s ∧ (∀ i, t.count i < 5) ∧
      ∀ i, z i ^ s.count i = z i ^ t.count i := by
  induction s with
  | nil => exact ⟨[],le_rfl,fun _ => by simp,fun _ => rfl⟩
  | cons i l ih =>
    obtain ⟨t,le,ht,eq⟩ := ih
    have cz : (t.filter (· != i)).count i = 0 := List.count_eq_zero_of_not_mem (by simp)
    by_cases h : t.count i = 4
    · refine ⟨t.filter (· != i), (cost_filter _ t).trans (by rw [cost];omega), ?_, ?_⟩
      · intro j
        by_cases e : j = i
        · subst j; rw [cz]; decide
        · simpa [e] using ht j
      · intro j
        by_cases e : j = i
        · subst j
          rw [cz,pow_zero,List.count_cons_self,pow_succ,eq i,h,← pow_succ]; exact hz i
        · simp [e,Ne.symm e,eq j]
    · refine ⟨i::t, by rw [cost,cost];omega, ?_, ?_⟩
      · intro j
        by_cases e : i = j
        · subst j
          simp only [List.count_cons_self]
          have := ht i
          omega
        · simpa [e] using ht j
      · intro j
        by_cases e : i = j
        · subst j; simp [pow_succ,eq i]
        · simpa [e] using eq j

theorem fifth_grid (z : ι → A) (hz : ∀ i, z i - 1 ∈ F.part (w i))
    (h5 : ∀ i, z i ^ 5 = 1) (indices : List ι)
    (test : ∀ s, cost w s ≤ n → (∀ i, s.count i < 5) → ordered z indices s ^ 5 = 1) :
    ∀ s, ordered z indices s ^ 5 = 1 := by
  apply power_grid z hz
  intro s hs
  obtain ⟨t,le,ht,eq⟩ := short (w := w) z h5 s
  have e : ordered z indices s = ordered z indices t := by
    unfold ordered
    rw [show (fun i => z i ^ s.count i) = (fun i => z i ^ t.count i) from funext eq]
  rw [e]
  exact test t (le.trans hs) ht

end Burnside.Grid

end Burnside5
