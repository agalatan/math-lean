-- group-betti/GroupBetti/VisibleProcess.lean
import GroupBetti.Visible

/-! # Concentration from one-step martingale estimates
The stochastic inputs are integrated conditional moments, never conditional
independence of overlapping portions of the path. -/

noncomputable section
namespace GroupBetti.MW.Visible
open Finset Real
open scoped Classical
variable {Ω : Type*}

theorem Known.mul {P : PathMeasure Ω} {j : ℕ} {f g : Ω → ℝ} (h : Known P j f)
    (k : Known P j g) : Known P j (fun x => f x * g x) :=
  fun i hi x y hxy => congrArg₂ (· * ·) (h i hi x y hxy) (k i hi x y hxy)

theorem Known.sub {P : PathMeasure Ω} {j : ℕ} {f g : Ω → ℝ} (h : Known P j f)
    (k : Known P j g) : Known P j (fun x => f x - g x) :=
  fun i hi x y hxy => congrArg₂ (· - ·) (h i hi x y hxy) (k i hi x y hxy)

theorem Known.post {P : PathMeasure Ω} {j : ℕ} {f : Ω → ℝ} (h : Known P j f)
    (a : ℝ → ℝ) : Known P j (fun x => a (f x)) :=
  fun i hi x y hxy => congrArg a (h i hi x y hxy)

theorem avg_ext (P : PathMeasure Ω) {f g : Ω → ℝ} (h : ∀ x, f x = g x) : P.avg f = P.avg g :=
  congrArg P.avg (funext h)

theorem avg_sub (P : PathMeasure Ω) (f g : Ω → ℝ) :
    P.avg (fun x => f x - g x) = P.avg f - P.avg g := by
  simp only [PathMeasure.avg, mul_sub, sum_sub_distrib]

/-- At each test start we use a fresh scalar martingale Z, run up to time n.
Its first increment has nontrivial conditional absolute mean. The second
moments of later increments decay after conditioning on the start. -/
structure Moments (P : PathMeasure Ω) (n : ℕ) (Z : ℕ → ℕ → Ω → ℝ)
    (a : ℝ) (b : ℕ → ℝ) : Prop where
  start : ∀ j x, Z j 0 x = 0
  adapted : ∀ j i, Known P (j+i) (Z j i)
  first : ∀ j < n, ∀ f : Ω → ℝ, (∀ x, 0 ≤ f x) → Known P j f →
    a * P.avg f ≤ P.avg (fun x => f x * |Z j 1 x|)
  mart : ∀ j i, j+i < n → ∀ f : Ω → ℝ, Known P (j+i) f →
    P.avg (fun x => f x * (Z j (i+1) x - Z j i x)) = 0
  bound : ∀ j i, j+i < n → ∀ f : Ω → ℝ, (∀ x, 0 ≤ f x) → Known P j f →
    P.avg (fun x => f x * (Z j (i+1) x - Z j i x)^2) ≤ b i * P.avg f

variable {P : PathMeasure Ω} {n : ℕ} {Z : ℕ → ℕ → Ω → ℝ} {a : ℝ} {b : ℕ → ℝ}

theorem Moments.mean (M : Moments P n Z a b) {j i k : ℕ} (h : i ≤ k) (ht : j+k ≤ n)
    (f : Ω → ℝ) (hf : Known P (j+i) f) :
    P.avg (fun x => f x * Z j k x) = P.avg (fun x => f x * Z j i x) := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ k h ih =>
    have eq := M.mart j k (by omega) f (hf.later (by omega))
    simp only [mul_sub, avg_sub] at eq
    exact (sub_eq_zero.mp eq).trans (ih (by omega))

theorem Moments.centered (M : Moments P n Z a b) {j k : ℕ} (ht : j+k ≤ n)
    (f : Ω → ℝ) (hf : Known P j f) :
    P.avg (fun x => f x * Z j k x) = 0 := by
  rw [M.mean (Nat.zero_le k) ht f (by simpa)]
  simp only [M.start, mul_zero, avg_const]

theorem Moments.second (M : Moments P n Z a b) {j k : ℕ} (ht : j+k ≤ n)
    (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) (hk : Known P j f) :
    P.avg (fun x => f x * (Z j k x)^2) ≤ (∑ i ∈ range k, b i) * P.avg f := by
  induction k with
  | zero => simp [M.start, avg_const]
  | succ k ih =>
    have eq := M.mart j k (by omega) (fun x => (2 * f x) * Z j k x)
      (((hk.later (show j ≤ j+k by omega)).post (fun t => 2*t)).mul (M.adapted _ _))
    have step := M.bound j k (by omega) f hf hk
    have split : (fun x => f x * (Z j (k+1) x)^2) =
        fun x => f x * (Z j k x)^2 + f x * (Z j (k+1) x - Z j k x)^2 +
          ((2 * f x) * Z j k x) * (Z j (k+1) x - Z j k x) := by funext x; ring
    rw [split, avg_add, eq, add_zero, avg_add, sum_range_succ, add_mul]
    exact add_le_add (ih (by omega)) step

def signTest (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1

theorem sign_le (t z : ℝ) : signTest t * z ≤ |z| := by
  unfold signTest
  split
  · simpa using le_abs_self z
  · simpa using neg_le_abs z

theorem sign_mul (z : ℝ) : signTest z * z = |z| := by
  unfold signTest
  split
  · next h => simp [abs_of_nonneg h]
  · next h => simp [abs_of_neg (lt_of_not_ge h)]

theorem Moments.abs_lower (M : Moments P n Z a b) {j k : ℕ} (ht : j+k ≤ n)
    (hk : 0 < k) (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) (hp : Known P j f) :
    a * P.avg f ≤ P.avg (fun x => f x * |Z j k x|) := by
  let g := fun x => f x * signTest (Z j 1 x)
  have hg : Known P (j+1) g := (hp.later (by omega)).mul ((M.adapted j 1).post signTest)
  refine (M.first j (by omega) f hf hp).trans ?_
  have eq : P.avg (fun x => f x * |Z j 1 x|) = P.avg (fun x => g x * Z j 1 x) := by
    apply avg_ext
    intro x; simp only [g, mul_assoc, sign_mul]
  rw [eq, ← M.mean hk ht g hg]
  apply avg_mono
  intro x; dsimp only [g]; rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (sign_le _ _) (hf x)

theorem anti_point {δ L : ℝ} (hδ : 0 ≤ δ) (hL : 0 < L)
    (z t : ℝ) : L * |z| ≤ L * (signTest t * z) + (4 * δ * L) +
      z^2 + L^2 * ind (2*δ < |z-t|) := by
  by_cases h : 2*δ < |z-t|
  · rw [show ind (2*δ < |z-t|) = 1 by simp [ind, h], mul_one]
    have hn := sign_le t (-z)
    rw [abs_neg, mul_neg] at hn
    have hh := mul_le_mul_of_nonneg_left hn hL.le
    have d := mul_nonneg hδ hL.le
    nlinarith [sq_nonneg (L - |z|), sq_abs z]
  · rw [show ind (2*δ < |z-t|) = 0 by simp [ind, h], mul_zero, add_zero]
    have hab := abs_le.mp (le_of_not_gt h)
    have hbd : |z| ≤ signTest t * z + 4 * δ := by
      unfold signTest
      split <;> apply abs_le.mpr <;> constructor <;> linarith
    linarith [mul_le_mul_of_nonneg_left hbd hL.le, sq_nonneg z]

/-- The probability of missing any predictable target is bounded uniformly
using only the first absolute and cumulative second moments. -/
theorem Moments.anticoncentration (M : Moments P n Z a b) {j k : ℕ} (ht : j+k ≤ n)
    (hk : 0 < k) {δ L p : ℝ} (hδ : 0 ≤ δ) (hL : 0 < L)
    (hp : L^2 * p + 4 * δ * L + (∑ i ∈ range k, b i) ≤ L*a)
    (t f : Ω → ℝ) (htk : Known P j t) (hf : ∀ x, 0 ≤ f x) (hfk : Known P j f) :
    p * P.avg f ≤ P.avg (fun x => f x * ind (2*δ < |Z j k x - t x|)) := by
  have hh : P.avg (fun x => L * (f x * |Z j k x|)) ≤
      P.avg (fun x => L * ((f x * signTest (t x)) * Z j k x) +
         (4*δ*L) * f x + (f x * (Z j k x)^2) +
         L^2 * (f x * ind (2*δ < |Z j k x - t x|))) := by
    apply avg_mono
    intro x
    linarith [mul_le_mul_of_nonneg_left (anti_point hδ hL (Z j k x) (t x)) (hf x)]
  rw [avg_scale, avg_add, avg_add, avg_add, avg_scale, avg_scale, avg_scale,
      M.centered ht _ (hfk.mul (htk.post signTest))] at hh
  have hl := mul_le_mul_of_nonneg_left (M.abs_lower ht hk f hf hfk) hL.le
  have hp' := mul_le_mul_of_nonneg_right hp (avg_nonneg P hf)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hL)
  linarith [M.second ht f hf hfk]

def spike (n : ℕ) (Z : ℕ → ℕ → Ω → ℝ) (e : ℕ → ℝ)
    (j l : ℕ) (x : Ω) : Prop :=
  j+l ≤ n ∧ e l < |Z j l x - Z j (l-1) x|

def shownAt (Z : ℕ → ℕ → Ω → ℝ) (T : ℕ → Ω → ℝ) (δ : ℝ)
    (k : ℕ → ℕ) (j : ℕ) (x : Ω) : Prop := δ < |Z j (k j) x - T j x|

theorem Moments.spike_witness (M : Moments P n Z a b) {k : ℕ} (A : Finset ℕ)
    (e d : ℕ → ℝ) (he : ∀ l ∈ Ioc k n, 0 < e l)
    (hd : ∀ l ∈ Ioc k n, 0 ≤ d l)
    (hde : ∀ l ∈ Ioc k n, b (l-1) ≤ e l ^ 2 * d l) :
    Witnesses P A (Ioc k n) (spike n Z e) d where
  length := fun l hl => lt_of_le_of_lt (Nat.zero_le k) (mem_Ioc.mp hl).1
  nonneg := hd
  seen := by
    intro j _ l _ i hi x y hxy
    have e1 := M.adapted j l i hi x y hxy
    have e2 := M.adapted j (l-1) i (by omega) x y hxy
    simp only [spike, e1, e2]
  upper := by
    intro j _ l hl f hf hk
    by_cases h : j+l ≤ n
    · have hpos := he l hl
      have := (mem_Ioc.mp hl).1
      have hm := M.bound j (l-1) (by omega) f hf hk
      rw [show l-1+1=l by omega] at hm
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos hpos)
      rw [← avg_scale, ← mul_assoc]
      refine le_trans ?_ (hm.trans (mul_le_mul_of_nonneg_right (hde l hl) (avg_nonneg _ hf)))
      apply avg_mono
      intro x
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (hf x)
      by_cases hw : spike n Z e j l x
      · rw [show ind (spike n Z e j l x) = 1 by simp [ind, hw], mul_one]
        exact (pow_le_pow_left₀ hpos.le hw.2.le 2).trans (sq_abs _).le
      · rw [show ind (spike n Z e j l x) = 0 by simp [ind, hw], mul_zero]
        exact sq_nonneg _
    · simp only [spike, h, false_and, ind, ite_false, mul_zero, avg_const]
      exact mul_nonneg (hd l hl) (avg_nonneg P hf)

theorem spike_needed {k j : ℕ} (ht : j+k ≤ n) (T : ℕ → Ω → ℝ) (δ : ℝ)
    (e : ℕ → ℝ) (hbudget : ∀ m, k ≤ m → m ≤ n → ∑ i ∈ Ico k m, e (i+1) ≤ δ)
    (x : Ω) (hmiss : shownAt Z T (2*δ) (fun _ => k) j x)
    (hfinal : ¬ shownAt Z T δ (fun i => n - i) j x) :
    corrections (Ioc k n) (spike n Z e) j x := by
  by_contra hn
  have sm : |Z j (n-j) x - Z j k x| ≤ δ := by
    rw [← sum_Ico_sub (fun i => Z j i x) (show k ≤ n-j by omega)]
    refine le_trans (abs_sum_le_sum_abs _ _) (le_trans ?_ (hbudget (n-j) (by omega) (by omega)))
    apply sum_le_sum
    intro i hi
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    by_contra! h
    exact hn ⟨i+1, mem_Ioc.mpr ⟨by omega,by omega⟩, by omega, by simpa using h⟩
  have hf : |Z j (n-j) x - T j x| ≤ δ := le_of_not_gt hfinal
  have hh := abs_sub_le (Z j k x) (Z j (n-j) x) (T j x)
  rw [abs_sub_comm (Z j k x) (Z j (n-j) x)] at hh
  exact (not_lt.mpr (hh.trans ((add_le_add sm hf).trans (le_of_eq (two_mul δ).symm)))) hmiss

/-- All estimates needed from a block length k, a tolerance δ, the
positive-mean constant a and a second moment profile b. The parameter L
is an auxiliary truncation height, e allocates the total budget δ over
the increments, and d is a scalar upper bound for their spike probabilities. -/
structure Parameters (n k : ℕ) (a : ℝ) (b : ℕ → ℝ)
    (δ L p s : ℝ) (e d : ℕ → ℝ) : Prop where
  block : 0 < k
  tol : 0 ≤ δ
  height : 0 < L
  prob : 0 ≤ p
  lower : L^2 * p + 4 * δ * L + (∑ i ∈ range k, b i) ≤ L*a
  tilt : 0 ≤ s
  tilt_le : s ≤ 1
  epos : ∀ l ∈ Ioc k n, 0 < e l
  budget : ∀ m, k ≤ m → m ≤ n → ∑ i ∈ Ico k m, e (i+1) ≤ δ
  dpos : ∀ l ∈ Ioc k n, 0 ≤ d l
  chebyshev : ∀ l ∈ Ioc k n, b (l-1) ≤ e l ^ 2 * d l
  small : gain (Ioc k n) d s ≤ s * p / 16

/-- Arbitrary disjoint testing blocks and arbitrary predictable targets.
Only the elementary conditional inputs in Moments and scalar bounds in
Parameters are required. No hypothesis about the test outcomes or the
spike events themselves remains. -/
theorem Moments.many {k : ℕ} {δ L p s : ℝ} {e d : ℕ → ℝ} (M : Moments P n Z a b)
    (C : Parameters n k a b δ L p s e d)
    (T : ℕ → Ω → ℝ) (hT : ∀ j, Known P j (T j)) (A : Finset ℕ)
    (hA : ∀ j ∈ A, j+k ≤ n)
    (hsep : ∀ i ∈ A, ∀ j ∈ A, i < j → i+k ≤ j) :
    P.prob (fun x => count A (shownAt Z T δ (fun i => n-i)) x < p * A.card / 8) ≤
      2 * exp (-(s * p * A.card / 16)) := by
  have hF : Misses P A (shownAt Z T (2*δ) (fun _ => k)) p := by
    constructor
    · intro i hi j hj hij m hm x y hxy
      have he := (hsep i hi j hj hij).trans hm
      simp only [shownAt, M.adapted i k m he x y hxy, hT i m (by omega) x y hxy]
    · intro j hj f hf hk
      exact M.anticoncentration (hA j hj) C.block C.tol C.height C.lower (T j) f (hT j) hf hk
  exact many_survive P hF (M.spike_witness A e d C.epos C.dpos C.chebyshev)
    C.prob C.tilt C.tilt_le C.small (fun j hj => spike_needed (hA j hj) T δ e C.budget)

def starts (n k : ℕ) : Finset ℕ := (range (n / (2*k))).image (fun i => i*k+1)

theorem starts_card {n k : ℕ} (hk : 0 < k) : (starts n k).card = n/(2*k) := by
  unfold starts
  rw [card_image_of_injective, card_range]
  intro i j h
  exact Nat.eq_of_mul_eq_mul_right hk (Nat.succ.inj h)

theorem starts_bound {j n k : ℕ} (hj : j ∈ starts n k) : j+k ≤ n ∧ j ≤ n/2 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  have hi' := mem_range.mp hi
  have h1 := (Nat.mul_le_mul_right (2*k) hi').trans (Nat.div_mul_le_self n (2*k))
  have hk : 0 < k := by by_contra! h; simp [show k = 0 by omega] at hi'
  have he : (i+1)*(2*k)=2*(i*k+k) := by ring
  rw [he] at h1
  omega

theorem starts_sep {i j n k : ℕ} (hi : i ∈ starts n k) (hj : j ∈ starts n k)
    (hij : i < j) : i+k ≤ j := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp hi
  obtain ⟨v,_,rfl⟩ := mem_image.mp hj
  have huv : u < v := by
    by_contra! h
    have := Nat.mul_le_mul_right k h
    omega
  have := Nat.mul_le_mul_right k huv
  rw [Nat.succ_mul] at this
  omega

theorem Moments.test {k : ℕ} {δ L p s : ℝ} {e d : ℕ → ℝ} (M : Moments P n Z a b)
    (C : Parameters n k a b δ L p s e d)
    (T : ℕ → Ω → ℝ) (hT : ∀ j, Known P j (T j)) :
    P.prob (fun x => count (starts n k) (shownAt Z T δ (fun i => n-i)) x <
      p * (n / (2*k) : ℕ) / 8) ≤ 2 * exp (-(s * p * (n / (2*k) : ℕ) / 16)) := by
  have h := M.many C T hT (starts n k) (fun _ h => (starts_bound h).1)
    (fun _ hi _ hj => starts_sep hi hj)
  rwa [starts_card C.block] at h

end GroupBetti.MW.Visible
