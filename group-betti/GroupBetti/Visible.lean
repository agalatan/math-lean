-- group-betti/GroupBetti/Visible.lean
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted tests with overlapping correction intervals

This is the concentration argument in Proposition 6 of Mixed-Words.  Instead
of a pathwise choice of a disjoint witness family and expansion over its
subfamilies we use a recursion over *all* increasing sequences of disjoint
witness intervals. Its recurrence is proved pointwise, and every new
weight in the recursive estimate is measurable before the next start.

The law is any finite probability space. Conditional hypotheses are written
in their integrated form against nonnegative functions of the past. They
allow random coordinates depending on the entire available history.
-/

noncomputable section
namespace GroupBetti.MW.Visible
open Finset Real
open scoped Classical

variable {Ω : Type*}

structure PathMeasure (Ω : Type*) where
  paths : Finset Ω
  mass : Ω → ℝ
  pos : ∀ x ∈ paths, 0 ≤ mass x
  total : ∑ x ∈ paths, mass x = 1
  same : ℕ → Ω → Ω → Prop

def PathMeasure.avg (P : PathMeasure Ω) (f : Ω → ℝ) : ℝ := ∑ x ∈ P.paths, P.mass x * f x

def Known (P : PathMeasure Ω) (j : ℕ) (f : Ω → ℝ) : Prop :=
  ∀ m, j ≤ m → ∀ x y, P.same m x y → f x = f y

def ind (E : Prop) : ℝ := if E then 1 else 0

def count (A : Finset ℕ) (F : ℕ → Ω → Prop) (x : Ω) : ℝ :=
  ∑ j ∈ A, ind (F j x)

def PathMeasure.prob (P : PathMeasure Ω) (E : Ω → Prop) : ℝ := P.avg (fun x => ind (E x))

theorem ind_nonneg (E : Prop) : 0 ≤ ind E := by unfold ind; split <;> simp
theorem ind_le (E : Prop) : ind E ≤ 1 := by unfold ind; split <;> simp

theorem count_eq_card (A : Finset ℕ) (F : ℕ → Ω → Prop) (x : Ω) :
    count A F x = ((A.filter (fun j => F j x)).card : ℝ) := by
  unfold count ind
  rw [sum_boole]

variable (P : PathMeasure Ω)

theorem avg_nonneg {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ P.avg f :=
  sum_nonneg fun x hx => mul_nonneg (P.pos x hx) (hf x)

theorem avg_mono {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : P.avg f ≤ P.avg g :=
  sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x) (P.pos x hx)

theorem avg_add (f g : Ω → ℝ) :
    P.avg (fun x => f x + g x) = P.avg f + P.avg g := by
  simp only [PathMeasure.avg, mul_add, sum_add_distrib]

theorem avg_sum {ι : Type*} (A : Finset ι) (f : ι → Ω → ℝ) :
    P.avg (fun x => ∑ i ∈ A, f i x) = ∑ i ∈ A, P.avg (f i) := by
  simp only [PathMeasure.avg, Finset.mul_sum]
  exact sum_comm

theorem avg_scale (r : ℝ) (f : Ω → ℝ) :
    P.avg (fun x => r * f x) = r * P.avg f := by
  unfold PathMeasure.avg
  rw [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_one : P.avg (fun _ => 1) = 1 := by
  simpa only [PathMeasure.avg, mul_one] using P.total

theorem avg_const (a : ℝ) : P.avg (fun _ => a) = a := by
  rw [PathMeasure.avg, ← sum_mul, P.total, one_mul]

theorem Known.later {P : PathMeasure Ω} {j i : ℕ} {f : Ω → ℝ} (h : Known P j f)
    (hji : j ≤ i) : Known P i f :=
  fun m hm => h m (hji.trans hm)

/-- Local data for the block lower bound. Before the next test the current
test result can be read from the history. -/
structure Misses (A : Finset ℕ) (F : ℕ → Ω → Prop) (p : ℝ) : Prop where
  seen : ∀ i ∈ A, ∀ j ∈ A, i < j → Known P j (fun x => ind (F i x))
  lower : ∀ j ∈ A, ∀ f : Ω → ℝ, (∀ x, 0 ≤ f x) → Known P j f →
    p * P.avg f ≤ P.avg (fun x => f x * ind (F j x))

/-- Witness starts are arbitrary, with length ℓ covering the half-open
interval [j,j+ℓ). No independence for overlapping intervals is assumed. -/
structure Witnesses (A L : Finset ℕ) (W : ℕ → ℕ → Ω → Prop) (d : ℕ → ℝ) : Prop where
  length : ∀ l ∈ L, 0 < l
  nonneg : ∀ l ∈ L, 0 ≤ d l
  seen : ∀ j ∈ A, ∀ l ∈ L, Known P (j+l) (fun x => ind (W j l x))
  upper : ∀ j ∈ A, ∀ l ∈ L, ∀ f : Ω → ℝ, (∀ x, 0 ≤ f x) → Known P j f →
    P.avg (fun x => f x * ind (W j l x)) ≤ d l * P.avg f

def corrections (L : Finset ℕ) (W : ℕ → ℕ → Ω → Prop) (j : ℕ) (x : Ω) : Prop :=
  ∃ l ∈ L, W j l x

def gain (L : Finset ℕ) (d : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∑ l ∈ L, (exp (s * (l:ℝ)) - 1) * d l

private theorem inc_nonneg {s : ℝ} (hs : 0 ≤ s) (l : ℕ) :
    0 ≤ exp (s * (l:ℝ)) - 1 :=
  sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))

private theorem skip (A : Finset ℕ) (j l : ℕ) (hstart : ∀ i ∈ A, j ≤ i)
    (F : ℕ → Ω → Prop) (x : Ω) :
    count A F x ≤ (l:ℝ) + count (A.filter (fun i => j+l ≤ i)) F x := by
  have hsub : A.filter (fun i => ¬ j+l ≤ i) ⊆ Ico j (j+l) := by
    intro i hi
    obtain ⟨hi, hlt⟩ := mem_filter.mp hi
    exact mem_Ico.mpr ⟨hstart i hi, lt_of_not_ge hlt⟩
  have hcard := card_le_card hsub
  rw [Nat.card_Ico, Nat.add_sub_cancel_left] at hcard
  have hsum : ∑ i ∈ A with ¬ j+l ≤ i, ind (F i x) ≤ (l : ℝ) := by
    refine le_trans (sum_le_sum (g := fun _ => (1:ℝ)) fun i _ => ind_le _) ?_
    simpa using (Nat.cast_le.mpr hcard : ((A.filter fun i => ¬ j+l ≤ i).card:ℝ) ≤ l)
  unfold count
  rw [← sum_filter_add_sum_filter_not A (fun i => j+l ≤ i)]
  linarith

private theorem count_mono {A B : Finset ℕ} (h : A ⊆ B)
    (F : ℕ → Ω → Prop) (x : Ω) : count A F x ≤ count B F x :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => ind_nonneg _

/-- At the earliest available start either skip the test or branch on a
witness. A branch drops every later start it covers. -/
theorem witness_recursion {s : ℝ} (hs : 0 ≤ s) (A L : Finset ℕ)
    (W : ℕ → ℕ → Ω → Prop) {j : ℕ} (hj : j ∈ A)
    (hstart : ∀ i ∈ A, j ≤ i) (hL : ∀ l ∈ L, 0 < l) (x : Ω) :
    exp (s * count A (corrections L W) x) ≤
      exp (s * count (A.erase j) (corrections L W) x) +
      ∑ l ∈ L, (exp (s * l) - 1) * ind (W j l x) *
        exp (s * count (A.filter (fun i => j+l ≤ i)) (corrections L W) x) := by
  have hpos : ∀ l : ℕ, 0 ≤ (exp (s * l) - 1) * ind (W j l x) *
        exp (s * count (A.filter (fun i => j+l ≤ i)) (corrections L W) x) :=
    fun l => mul_nonneg (mul_nonneg (inc_nonneg hs l) (ind_nonneg _)) (exp_pos _).le
  by_cases he : corrections L W j x
  · obtain ⟨l, hl, hw⟩ := he
    have hsub : A.filter (fun i => j+l ≤ i) ⊆ A.erase j := by
      intro i hi
      obtain ⟨hi, he⟩ := mem_filter.mp hi
      have := hL l hl
      exact mem_erase.mpr ⟨by omega, hi⟩
    refine le_trans ?_ (add_le_add (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (count_mono hsub _ _) hs))
      (single_le_sum (fun i _ => hpos i) hl))
    refine le_trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (skip A j l hstart _ _) hs)) ?_
    rw [mul_add, exp_add, show ind (W j l x) = 1 by simp [ind, hw]]
    exact le_of_eq (by ring)
  · have hh : ind (corrections L W j x) = 0 := by simp [ind, he]
    have hEq : count A (corrections L W) x = count (A.erase j) (corrections L W) x := by
      unfold count
      rw [← add_sum_erase _ _ hj, hh, zero_add]
    rw [hEq]
    exact le_add_of_nonneg_right (sum_nonneg fun l _ => hpos l)

private theorem weighted_recurrence {s : ℝ} (hs : 0 ≤ s)
    (A L : Finset ℕ) (W : ℕ → ℕ → Ω → Prop) {j : ℕ} (hj : j ∈ A)
    (hstart : ∀ i ∈ A, j ≤ i) (hL : ∀ l ∈ L, 0 < l)
    (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) :
    P.avg (fun x => f x * exp (s * count A (corrections L W) x)) ≤
      P.avg (fun x => f x * exp (s * count (A.erase j) (corrections L W) x)) +
      ∑ l ∈ L, (exp (s * l) - 1) *
        P.avg (fun x => (f x * ind (W j l x)) *
          exp (s * count (A.filter (fun i => j+l ≤ i)) (corrections L W) x)) := by
  simp_rw [← avg_scale]
  rw [← avg_sum P L (fun l x => (exp (s * l) - 1) * ((f x * ind (W j l x)) *
          exp (s * count (A.filter (fun i => j+l ≤ i)) (corrections L W) x))), ← avg_add]
  apply avg_mono
  intro x
  refine le_trans (mul_le_mul_of_nonneg_left (witness_recursion hs A L W hj hstart hL x) (hf x)) ?_
  rw [mul_add, Finset.mul_sum]
  exact add_le_add le_rfl (sum_le_sum fun i _ => le_of_eq (by ring))

/-- The probability tilt bound for all corrections, including those whose
witness intervals overlap. Conditioning is used only on disjoint intervals. -/
theorem witness_mgf_aux {A L : Finset ℕ} {W : ℕ → ℕ → Ω → Prop} {d : ℕ → ℝ}
    (hW : Witnesses P A L W d) {s : ℝ} (hs : 0 ≤ s)
    (m : ℕ) (B : Finset ℕ) (hb : B ⊆ A) (hcard : B.card ≤ m)
    (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) (hk : ∀ i ∈ B, Known P i f) :
    P.avg (fun x => f x * exp (s * count B (corrections L W) x)) ≤
      exp (gain L d s * m) * P.avg f := by
  have gh : 0 ≤ gain L d s :=
    sum_nonneg fun l hl => mul_nonneg (inc_nonneg hs _) (hW.nonneg _ hl)
  induction m generalizing B f with
  | zero =>
    have : B = ∅ := card_eq_zero.mp (by omega)
    simp [this, count]
  | succ m ih =>
    by_cases hem : B.Nonempty
    · let j := B.min' hem
      have hj : j ∈ B := B.min'_mem hem
      have hstart : ∀ i ∈ B, j ≤ i := fun i hi => B.min'_le i hi
      have hcard' : (B.erase j).card ≤ m := by
        have := card_erase_lt_of_mem hj
        omega
      refine le_trans (weighted_recurrence P hs B L W hj hstart hW.length f hf) ?_
      let b := exp (gain L d s * m)
      have rec1 := ih (B.erase j) ((erase_subset j B).trans hb) hcard' f hf
        (fun i hi => hk i (erase_subset j B hi))
      have rec2 : ∀ l ∈ L,
          (exp (s * l) - 1) * P.avg (fun x => (f x * ind (W j l x)) *
              exp (s * count (B.filter (fun i => j+l ≤ i)) (corrections L W) x)) ≤
          ((exp (s * l) - 1) * d l) * (b * P.avg f) := by
        intro l hl
        have sub : B.filter (fun i => j+l ≤ i) ⊆ B.erase j := by
          intro i hi
          obtain ⟨hi, he⟩ := mem_filter.mp hi
          have := hW.length l hl
          exact mem_erase.mpr ⟨by omega, hi⟩
        have v := ih _ (sub.trans ((erase_subset j B).trans hb))
          ((card_le_card sub).trans hcard') (fun x => f x * ind (W j l x))
          (fun x => mul_nonneg (hf x) (ind_nonneg _)) (by
            intro i hi n hn x y hxy
            obtain ⟨hi, hil⟩ := mem_filter.mp hi
            dsimp only
            exact congrArg₂ (· * ·) (hk i hi n hn x y hxy) (hW.seen j (hb hj) l hl n (hil.trans hn) x y hxy))
        rw [mul_assoc, mul_left_comm (d l)]
        exact mul_le_mul_of_nonneg_left (v.trans
          (mul_le_mul_of_nonneg_left (hW.upper j (hb hj) l hl f hf (hk j hj))
           (exp_pos _).le)) (inc_nonneg hs _)
      refine le_trans (add_le_add rec1 (sum_le_sum rec2)) ?_
      rw [← sum_mul]
      change b * P.avg f + gain L d s * (b * P.avg f) ≤ _
      rw [Nat.cast_succ, mul_add, mul_one, exp_add]
      calc
        _ = (gain L d s + 1) * (b * P.avg f) := by ring
        _ ≤ exp (gain L d s) * (b * P.avg f) :=
          mul_le_mul_of_nonneg_right (Real.add_one_le_exp _)
            (mul_nonneg (exp_pos _).le (avg_nonneg P hf))
        _ = _ := by dsimp [b]; ring
    · have : B = ∅ := not_nonempty_iff_eq_empty.mp hem
      simp only [this, count, sum_empty, mul_zero, exp_zero, mul_one]
      exact le_mul_of_one_le_left (avg_nonneg P hf) (Real.one_le_exp_iff.mpr (by positivity))

theorem witness_mgf {A L : Finset ℕ} {W : ℕ → ℕ → Ω → Prop} {d : ℕ → ℝ}
    (hW : Witnesses P A L W d) {s : ℝ} (hs : 0 ≤ s) :
    P.avg (fun x => exp (s * count A (corrections L W) x)) ≤
      exp (gain L d s * A.card) := by
  have h := witness_mgf_aux P hW hs A.card A (by rfl) le_rfl (fun _ => 1)
    (by simp) (by intro i hi n hn x y hxy; rfl)
  simpa only [one_mul, avg_one, mul_one] using h

/-- Exponential lower tail for misses. -/
theorem miss_mgf {A : Finset ℕ} {F : ℕ → Ω → Prop} {p : ℝ}
    (hF : Misses P A F p) :
    P.avg (fun x => exp (-count A F x)) ≤
      exp ((exp (-1) - 1) * p * A.card) := by
  induction A using Finset.induction_on_max with
  | empty => simp [count, avg_one]
  | insert j A hj ih =>
    have hj' : j ∉ A := fun h => (lt_irrefl j) (hj j h)
    have hsub : A ⊆ insert j A := subset_insert _ _
    have hFA : Misses P A F p :=
      ⟨fun i hi k hk => hF.seen i (hsub hi) k (hsub hk),
       fun i hi => hF.lower i (hsub hi)⟩
    let f := fun x => exp (- count A F x)
    have hpre : Known P j f := by
      intro m hm x y hxy
      unfold f count
      have eq := sum_congr (s₁ := A) (s₂ := A) rfl
        (fun i hi => hF.seen i (hsub hi) j (mem_insert_self _ _) (hj i hi) m hm x y hxy)
      rw [eq]
    have low := hF.lower j (mem_insert_self _ _) f (fun x => (exp_pos _).le) hpre
    have eq : (fun x => exp (-count (insert j A) F x)) =
        fun x => f x + (exp (-1) - 1) * (f x * ind (F j x)) := by
      funext x
      unfold count f
      simp only [count, sum_insert hj', neg_add, exp_add]
      unfold ind
      split
      · ring
      · simp
    rw [eq, avg_add, avg_scale, card_insert_of_notMem hj', Nat.cast_succ, mul_add, mul_one,
      exp_add, mul_comm (exp (_ * _ * (A.card : ℝ)))]
    have he : exp (-1) - 1 ≤ 0 := sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by norm_num))
    calc
      _ ≤ P.avg f + (exp (-1) - 1) * (p * P.avg f) :=
        add_le_add le_rfl (mul_le_mul_of_nonpos_left low he)
      _ = ((exp (-1)-1)*p + 1) * P.avg f := by ring
      _ ≤ exp ((exp (-1)-1)*p) * P.avg f :=
        mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (avg_nonneg P (fun _ => (exp_pos _).le))
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih hFA) (exp_pos _).le


/-- Finite-sample many-coordinates bound. Any corrected miss must have
a witness. The same witness may cover many test starts. -/
theorem many_survive {A L : Finset ℕ} {F V : ℕ → Ω → Prop} {W : ℕ → ℕ → Ω → Prop}
    {d : ℕ → ℝ} {p s : ℝ} (hF : Misses P A F p) (hW : Witnesses P A L W d)
    (hp : 0 ≤ p) (hs : 0 ≤ s) (hs' : s ≤ 1) (hg : gain L d s ≤ s * p / 16)
    (hc : ∀ j ∈ A, ∀ x, F j x → ¬ V j x → corrections L W j x) :
    P.prob (fun x => count A V x < p * A.card / 8) ≤
      2 * exp (-(s * p * A.card / 16)) := by
  let B := fun x => count A (corrections L W) x
  have hcnt (x) : count A F x ≤ count A V x + B x := by
    unfold B count
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro j hj
    by_cases hm : F j x
    · by_cases hv : V j x
      · exact le_trans (ind_le _) (by
          rw [show ind (V j x) = 1 by simp [ind, hv]]
          exact le_add_of_nonneg_right (ind_nonneg _))
      · have hw := hc j hj x hm hv
        exact le_trans (ind_le _) (by
          rw [show ind (corrections L W j x) = 1 by simp [ind, hw]]
          exact le_add_of_nonneg_left (ind_nonneg _))
    · rw [show ind (F j x) = 0 by simp [ind, hm]]
      exact add_nonneg (ind_nonneg _) (ind_nonneg _)
  let m := (A.card : ℝ)
  have hm : 0 ≤ m := by unfold m; positivity
  have hb (x) : ind (count A V x < p * m / 8) ≤
      exp (p * m / 4) * exp (-count A F x) +
      exp (-(s * p * m / 8)) * exp (s * B x) := by
    by_cases hv : count A V x < p * m / 8
    · apply le_trans (ind_le _)
      by_cases hw : count A F x ≤ p * m / 4
      · apply le_add_of_le_of_nonneg _ (by positivity)
        rw [← exp_add]
        exact Real.one_le_exp_iff.mpr (by linarith)
      · apply le_add_of_nonneg_of_le (by positivity)
        rw [← exp_add]
        have hi : p * m / 8 ≤ B x := by linarith [hcnt x]
        exact Real.one_le_exp_iff.mpr (by linarith [mul_le_mul_of_nonneg_left hi hs])
    · simp only [ind, ite_eq_right hv]; positivity
  refine le_trans (avg_mono P hb) ?_
  rw [avg_add, avg_scale, avg_scale, two_mul]
  apply add_le_add
  · have he : exp (-1) ≤ 1/2 := by
      rw [exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
    refine le_trans (mul_le_mul_of_nonneg_left (miss_mgf P hF) (exp_pos _).le) ?_
    rw [← exp_add, exp_le_exp]
    change p * m / 4 + (exp (-1) - 1) * p * m ≤ -(s * p * m / 16)
    have pm := mul_nonneg hp hm
    linarith [mul_le_mul_of_nonneg_right he pm, mul_le_mul_of_nonneg_right hs' pm]
  · refine le_trans (mul_le_mul_of_nonneg_left (witness_mgf P hW hs) (exp_pos _).le) ?_
    rw [← exp_add, exp_le_exp]
    change -(s * p * m / 8) + gain L d s * m ≤ -(s * p * m / 16)
    linarith [mul_le_mul_of_nonneg_right hg hm]

/-- Useful for all stretched-exponential profiles. The function u majorizes
the tilt times the length on the finite admissible lengths. -/
theorem gain_le {L : Finset ℕ} {d : ℕ → ℝ} {s : ℝ}
    (hs : 0 ≤ s) (hd : ∀ l ∈ L, 0 ≤ d l)
    (u : ℕ → ℝ) (hu : ∀ l ∈ L, s * l ≤ u l) :
    gain L d s ≤ s * ∑ l ∈ L, d l * l * exp (u l) := by
  unfold gain
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro l hl
  have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(s * l))) (exp_pos (s * l)).le
  rw [← exp_add, add_neg_cancel, exp_zero] at h1
  have h2 : exp (s * l) - 1 ≤ s * l * exp (s * l) := by linarith
  have h3 := h2.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hu l hl)) (by positivity))
  exact le_trans (mul_le_mul_of_nonneg_right h3 (hd l hl)) (le_of_eq (by ring))

end GroupBetti.MW.Visible
