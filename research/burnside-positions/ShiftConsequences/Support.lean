-- codex-2f29. Positive word lengths suffice for the fourth-power matrix check.
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Abel

/-!
Right multiplication by a word can be tested at bounded length if every product
of sufficiently many augmentation letters is zero. Taking a finite difference
raises the filtration even when the ring is noncommutative.
-/
namespace CenteredSupport

variable {ι R : Type*} [Ring R] (g : ι → R)

def word (w : List ι) := (w.map g).prod
def inc (i : ι) := g i - 1

private inductive Weight (g : ι → R) (n : ℕ) : R → Prop where
  | zero : Weight g n 0
  | mono (w : List ι) (h : n ≤ w.length) : Weight g n (word (inc g) w)
  | sub {x y : R} : Weight g n x → Weight g n y → Weight g n (x-y)

variable {g}

private theorem times {m n : ℕ} {x y : R} (h : Weight g m x) (k : Weight g n y) :
    Weight g (m+n) (x*y) := by
  induction h with
  | zero => rw [zero_mul]; exact .zero
  | sub _ _ hx hy => rw [sub_mul]; exact .sub hx hy
  | mono u hu =>
    induction k with
    | zero => rw [mul_zero]; exact .zero
    | sub _ _ hx hy => rw [mul_sub]; exact .sub hx hy
    | mono v hv =>
      rw [show word (inc g) u * word (inc g) v = word (inc g) (u ++ v) by
        simp [word, List.prod_append]]
      exact .mono _ (by rw [List.length_append]; exact Nat.add_le_add hu hv)

private theorem vanishes {n : ℕ} {x : R}
    (nil : ∀ w : List ι, w.length = n → word (inc g) w = 0)
    (h : Weight g n x) : x = 0 := by
  induction h with
  | zero => rfl
  | sub _ _ hx hy => rw [hx, hy, sub_self]
  | mono w hw =>
    have p := nil (w.take n) (by simp [List.length_take, min_eq_left hw])
    calc
      _ = word (inc g) (w.take n) * word (inc g) (w.drop n) := by
        unfold word
        rw [← List.prod_append, ← List.map_append, List.take_append_drop]
      _ = 0 := by rw [p, zero_mul]

private theorem unit_weight : Weight g 0 1 := by
  simpa [word] using (Weight.mono (g := g) (n := 0) [] (Nat.zero_le _))

private theorem letter (i : ι) : Weight g 0 (g i) := by
  have p : Weight g 0 (g i - 1) := by
    simpa [word,inc] using (Weight.mono (g := g) (n := 0) [i] (by simp))
  simpa using Weight.sub unit_weight (Weight.sub Weight.zero p)

private theorem whole (w : List ι) : Weight g 0 (word g w) := by
  induction w with
  | nil => exact unit_weight
  | cons i w ih => exact times (letter i) ih

private inductive Expr (g : ι → R) : ℕ → (R → R) → Prop where
  | const {n : ℕ} {v : R} : Weight g n v → Expr g n (fun _ ↦ v)
  | var : Expr g 0 (fun x ↦ x)
  | sub {n : ℕ} {f h} : Expr g n f → Expr g n h → Expr g n (fun x ↦ f x - h x)
  | mul {m n : ℕ} {f h} : Expr g m f → Expr g n h → Expr g (m+n) (fun x ↦ f x * h x)

private theorem eval {n : ℕ} {f} (h : Expr g n f) (w : List ι) :
    Weight g n (f (word g w)) := by
  induction h with
  | const hv => exact hv
  | var => exact whole _
  | sub _ _ hf hh => exact .sub hf hh
  | mul _ _ hf hh => exact times hf hh

private theorem shift {n : ℕ} {f} (h : Expr g n f) (i : ι) :
    Expr g n (fun x ↦ f (g i * x)) := by
  induction h with
  | const hv => exact .const hv
  | var => exact .mul (.const (letter i)) .var
  | sub _ _ hf hh => exact .sub hf hh
  | mul _ _ hf hh => exact .mul hf hh

private theorem delta {n : ℕ} {f} (h : Expr g n f) (i : ι) :
    Expr g (n+1) (fun x ↦ f (g i * x) - f x) := by
  induction h with
  | const hv =>
    simp only [sub_self]
    exact .const .zero
  | var =>
    have p : Weight g 1 (g i - 1) := by
      simpa [word,inc] using (Weight.mono (g := g) (n := 1) [i] (by simp))
    simpa only [sub_mul, one_mul] using Expr.mul (.const p) .var
  | @sub n f h _ _ hf hh =>
    convert Expr.sub hf hh using 1
    funext x
    exact sub_sub_sub_comm _ _ _ _
  | @mul m n f h a b hf hh =>
    have p := Expr.mul hf (shift b i)
    rw [Nat.add_right_comm m 1 n] at p
    have r := Expr.mul a hh
    rw [← Nat.add_assoc] at r
    convert Expr.sub p (Expr.sub (.const .zero) r) using 1
    funext x
    simp only [sub_mul, mul_sub]
    abel

private theorem short (k d : ℕ) (f : R → R) (h : Expr g d f)
    (nil : ∀ w : List ι, w.length = d+k+1 → word (inc g) w = 0)
    (check : ∀ w : List ι, w.length ≤ k → f (word g w) = 0) :
    ∀ w : List ι, f (word g w) = 0 := by
  induction k generalizing d f with
  | zero =>
    intro w
    induction w with
    | nil => exact check [] (by simp)
    | cons i w ih =>
      have p := vanishes nil (eval (delta h i) w)
      exact (sub_eq_zero.mp p).trans ih
  | succ k ih =>
    intro w
    induction w with
    | nil => exact check [] (by simp)
    | cons i w hw =>
      have v : ∀ s : List ι, s.length ≤ k → f (g i * word g s) - f (word g s) = 0 := by
        intro s hs
        exact sub_eq_zero.mpr ((check (i::s) (by simp [hs])).trans
          (check s (Nat.le_succ_of_le hs)).symm)
      rw [show d + k.succ + 1 = d + 1 + k + 1 by omega] at nil
      have p := ih _ _ (delta h i) nil v w
      exact (sub_eq_zero.mp p).trans hw

/-- Sufficient word lengths for the matrix test. The bound depends only on the
nilpotence of the products of increments, and the ring need not be commutative. -/
theorem short_words (g : ι → R) (k p : ℕ)
    (nil : ∀ w : List ι, w.length = k+1 → word (inc g) w = 0)
    (check : ∀ w : List ι, w.length ≤ k → (word g w - 1)^p = 0) :
    ∀ w : List ι, (word g w - 1)^p = 0 := by
  have e : Expr g 0 (fun x ↦ (x-1)^p) := by
    clear check
    induction p with
    | zero => simp only [pow_zero]; exact .const unit_weight
    | succ p ih =>
      simp only [pow_succ]
      exact .mul ih (.sub .var (.const unit_weight))
  exact short k 0 _ e (by simpa using nil) check

#print axioms short_words

end CenteredSupport
