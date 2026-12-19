-- group-betti/GroupBetti/OverlapIID.lean
import GroupBetti.OverlapAtoms
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Independent finite samples
The exchange of a set of coordinates between two independent copies is
measure preserving. This discharges the conditioning in the overlap bound
and the use of an independent random set of labels. -/
namespace MW.Overlap
open Finset
open scoped Classical
noncomputable section

variable {G Ω ι : Type*} [Group G] [Fintype Ω] [Fintype ι] [DecidableEq ι]

def Law.iid (μ : Law Ω) (ι : Type*) [Fintype ι] [DecidableEq ι] : Law (ι → Ω) where
  w ω := ∏ i, μ.w (ω i)
  pos ω := prod_nonneg fun i _ => μ.pos _
  total := by
    rw [← Fintype.prod_sum (κ := fun _ : ι => Ω) (fun _ x => μ.w x)]
    simp [μ.total]

theorem Law.marginal (μ : Law Ω) (i : ι) (A : Ω → Prop) :
    (μ.iid ι).pr (fun ω => A (ω i)) = μ.pr A := by
  let f (j : ι) (x : Ω) := if j = i then (if A x then μ.w x else 0) else μ.w x
  have hj (j : ι) : (∑ x, f j x) = if j = i then μ.pr A else 1 := by
    by_cases h : j = i
    · simp [f,h,Law.pr]
    · simp [f,h,μ.total]
  have hw (ω : ι → Ω) : (∏ j, f j (ω j)) =
      if A (ω i) then (μ.iid ι).w ω else 0 := by
    split
    · rename_i h
      change _ = ∏ j, μ.w (ω j)
      apply prod_congr rfl
      intro j _
      by_cases hj : j = i
      · simp [f,hj,h]
      · simp [f,hj]
    · rename_i h
      exact prod_eq_zero (mem_univ i) (by simp [f,h])
  change (∑ ω : ι → Ω, if A (ω i) then (μ.iid ι).w ω else 0) = _
  simp_rw [← hw]
  rw [← Fintype.prod_sum (κ := fun _ : ι => Ω) f]
  simp_rw [hj]
  exact Fintype.prod_ite_eq' i (fun _ => μ.pr A)

def splice (D : ι → Prop) (ω η : ι → Ω) : ι → Ω := fun i => if D i then η i else ω i

def swapBlock (D : ι → Prop) (p : (ι → Ω) × (ι → Ω)) :=
  (splice D p.1 p.2, splice D p.2 p.1)

omit [Fintype ι] [DecidableEq ι] [Fintype Ω] in
theorem swapBlock_inv (D : ι → Prop) : Function.Involutive (swapBlock (Ω := Ω) D) := by
  rintro ⟨ω,η⟩
  apply Prod.ext <;> funext i <;> by_cases hi : D i <;> simp [swapBlock,splice,hi]

theorem Law.exchange (μ : Law Ω) (D : ι → Prop) (A : (ι → Ω) → Prop) :
    (μ.iid ι).pr A =
      ∑ ω, (μ.iid ι).w ω * (μ.iid ι).pr (fun η => A (splice D ω η)) := by
  let ν := μ.iid ι
  let f (p : (ι → Ω) × (ι → Ω)) := if A p.1 then ν.w p.1 * ν.w p.2 else 0
  have hsum : (∑ p, f p) = ν.pr A := by
    rw [← univ_product_univ, sum_product]
    apply sum_congr rfl
    intro ω _
    change (∑ η, if A ω then ν.w ω * ν.w η else 0) = if A ω then ν.w ω else 0
    by_cases ha : A ω
    · simp [ha, ← mul_sum, ν.total]
    · simp [ha]
  have hw (ω η : ι → Ω) : ν.w (splice D ω η) * ν.w (splice D η ω) = ν.w ω * ν.w η := by
    change (∏ i, μ.w (splice D ω η i)) * (∏ i, μ.w (splice D η ω i)) =
      (∏ i, μ.w (ω i)) * (∏ i, μ.w (η i))
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    by_cases h : D i <;> simp [splice,h,mul_comm]
  let e := (swapBlock_inv (Ω := Ω) D).toPerm _
  change ν.pr A = _
  rw [← hsum, ← Equiv.sum_comp e f, ← univ_product_univ, sum_product]
  apply sum_congr rfl
  intro ω _
  unfold Law.pr
  rw [mul_sum]
  apply sum_congr rfl
  intro η _
  change (if A (splice D ω η) then ν.w (splice D ω η) * ν.w (splice D η ω) else 0)
     = ν.w ω * (if A (splice D ω η) then ν.w η else 0)
  rw [hw, mul_ite, mul_zero]

theorem Law.condition (μ : Law Ω) (D : ι → Prop) (A : (ι → Ω) → Prop)
    (r : ℝ) (h : ∀ ω, (μ.iid ι).pr (fun η => A (splice D ω η)) ≤ r) :
    (μ.iid ι).pr A ≤ r := by
  rw [μ.exchange D A]
  calc
    _ ≤ ∑ ω, (μ.iid ι).w ω * r := sum_le_sum fun ω _ =>
      mul_le_mul_of_nonneg_left (h ω) ((μ.iid ι).pos ω)
    _ = r := by rw [← sum_mul, (μ.iid ι).total, one_mul]

theorem Law.independent (μ : Law Ω) (D : ι → Prop) (A C : (ι → Ω) → Prop)
    (hA : ∀ ω η, A (splice D ω η) ↔ A ω)
    (hC : ∀ ω η, C (splice D ω η) ↔ C η) :
    (μ.iid ι).pr (fun ω => A ω ∧ C ω) = (μ.iid ι).pr C * (μ.iid ι).pr A := by
  rw [μ.exchange D (fun ω => A ω ∧ C ω)]
  simp_rw [hA, hC]
  let ν := μ.iid ι
  change _ = ν.pr C * (∑ ω, if A ω then ν.w ω else 0)
  rw [mul_sum]
  apply sum_congr rfl
  intro ω _
  change ν.w ω * ν.pr (fun η => A ω ∧ C η) = ν.pr C * (if A ω then ν.w ω else 0)
  by_cases ha : A ω
  · simp [ha,mul_comm]
  · simp [ha,Law.pr]

/-- Independent coordinate conditioning. The control may vary with the value
of the other coordinate, with no union factor for its possible values. -/
theorem Law.pair (μ : Law Ω) {i j : ι} (hij : i ≠ j) (A : Ω → Ω → Prop) (r : ℝ)
    (h : ∀ ω, μ.pr (fun η => A η ω) ≤ r) :
    (μ.iid ι).pr (fun ω => A (ω i) (ω j)) ≤ r := by
  apply μ.condition (fun k => k = i)
  intro ω
  have he : (fun η : ι → Ω => A (splice (fun k => k = i) ω η i)
       (splice (fun k => k = i) ω η j)) = fun η => A (η i) (ω j) := by
    funext η; simp [splice, hij.symm]
  rw [he, μ.marginal i (fun x => A x (ω j))]
  exact h _

variable {n : ℕ}

def walk (step : Ω → G) (ω : Fin n → Ω) : ℕ → G
  | 0 => 1
  | j+1 => walk step ω j * (if h : j < n then step (ω ⟨j,h⟩) else 1)

def inside (n u v : ℕ) (k : Fin n) : Prop := u ≤ k.val ∧ k.val < v

omit [Fintype Ω] in
theorem seg_agree (step : Ω → G) {ω η : Fin n → Ω} {i j : ℕ}
    (hij : i ≤ j) (h : ∀ k : Fin n, i ≤ k.val → k.val < j → ω k = η k) :
    seg (walk step ω) i j = seg (walk step η) i j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    simp [seg,this]
  | succ j ih =>
    by_cases hj : i = j+1
    · simp [seg,hj]
    have hend : seg (walk step ω) i j = seg (walk step η) i j :=
      ih (by omega) fun k hi hk => h k hi (by omega)
    unfold seg at *
    have heq (ξ : Fin n → Ω) : walk step ξ (j+1) = walk step ξ j * (if hh : j < n then step (ξ ⟨j,hh⟩) else 1) := rfl
    rw [heq,heq η, ← mul_assoc, ← mul_assoc, hend]
    by_cases hjn : j < n
    · simp [hjn,h ⟨j,hjn⟩ (by simp; omega) (by simp)]
    · simp [hjn]

omit [Fintype Ω] in
theorem walk_out (step : Ω → G) (u v : ℕ) (ω η : Fin n → Ω) :
    Out u v (walk step (splice (inside n u v) ω η)) (walk step ω) := by
  intro i j h
  rcases le_total i j with hij|hji
  · apply seg_agree _ hij
    intro k hi hj
    have hnot : ¬ inside n u v k := by unfold inside; omega
    simp [splice,hnot]
  · rw [← seg_inv, ← seg_inv (walk step ω)]
    congr 1
    apply seg_agree _ hji
    intro k hi hj
    have hnot : ¬ inside n u v k := by unfold inside; omega
    simp [splice,hnot]

omit [Fintype Ω] in
theorem walk_in (step : Ω → G) {u v : ℕ} (h : u ≤ v) (ω η : Fin n → Ω) :
    seg (walk step (splice (inside n u v) ω η)) u v = seg (walk step η) u v := by
  apply seg_agree _ h
  intro k hi hj
  have hin : inside n u v k := ⟨hi,hj⟩
  simp [splice,hin]

theorem Law.conditioned_block (μ : Law Ω) (step : Ω → G) {u v : ℕ} (h : u ≤ v)
    (x : Fin n → Ω) (C : G → Prop) :
    (μ.iid (Fin n)).pr (fun ω => exterior (walk step) u v ω = exterior (walk step) u v x ∧
        C (seg (walk step ω) u v)) =
    (μ.iid (Fin n)).pr (fun η => C (seg (walk step η) u v)) *
    (μ.iid (Fin n)).pr (fun ω => exterior (walk step) u v ω = exterior (walk step) u v x) := by
  apply μ.independent (inside n u v)
  · intro ω η
    rw [show exterior (walk step) u v (splice (inside n u v) ω η) = exterior (walk step) u v ω
      from (exterior_eq _ _ _ _ _).mpr (walk_out step u v ω η)]
  · intro ω η
    rw [walk_in step h]

/-- Passing from unconditional to conditional atoms on independent increments. -/
theorem iid_atoms (μ : Law Ω) (step : Ω → G) (len : G → ℕ)
    (n t B : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (hstart : len 1 = 0) (hmul : ∀ a b, len (a * b) ≤ len a + len b)
    (hinv : ∀ a, len a⁻¹ = len a) (hstep : ∀ x, len (step x) ≤ 1)
    (hreg : ∀ u v, u+t ≤ v → v ≤ n → ∀ z,
      (μ.iid (Fin n)).pr (fun ω => seg (walk step ω) u v = z) ≤ r)
    (hconj : ∀ u v, u+t ≤ v → v ≤ n → ∀ a b, a ≠ 1 → len a ≤ B + 2*n →
      (μ.iid (Fin n)).pr (fun ω => seg (walk step ω) u v * a * (seg (walk step ω) u v)⁻¹ = b)
      ≤ r) :
    AtomBounds (μ.iid (Fin n)) (walk step) len n t B r := by
  refine ⟨hr,?_,?_,?_⟩
  · intro ω v hv x
    have hh : len (walk step ω v) ≤ v := by
      induction v with
      | zero => simp [walk,hstart]
      | succ v ih =>
        rw [walk, dite_eq_left (show v < n by omega)]
        exact (hmul _ _).trans (Nat.add_le_add (ih (by omega)) (hstep _))
    apply (hmul _ _).trans
    have hp := hmul (walk step ω v)⁻¹ x
    rw [hinv] at hp
    omega
  · intro u v huv hv x z
    rw [μ.conditioned_block step (show u ≤ v by omega) x (fun p => p = z)]
    exact mul_le_mul_of_nonneg_right (hreg u v huv hv z) (Law.nonneg _ _)
  · intro u v huv hv x a b ha hl
    rw [μ.conditioned_block step (show u ≤ v by omega) x (fun p => p * a * p⁻¹ = b)]
    exact mul_le_mul_of_nonneg_right (hconj u v huv hv a b ha hl) (Law.nonneg _ _)

end
end MW.Overlap
