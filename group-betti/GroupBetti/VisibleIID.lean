-- group-betti/GroupBetti/VisibleIID.lean
import GroupBetti.VisibleProcess
import GroupBetti.OverlapIID
import GroupBetti.Shortcut

/-! # From independent group increments to the visibility event in the shortcut proof -/
namespace GroupBetti.MW.Visible
open Finset Real Overlap
open scoped Classical
noncomputable section

variable {Ω G : Type*} [Fintype Ω] [Group G]

def expect (μ : Overlap.Law Ω) (f : Ω → ℝ) : ℝ := ∑ x, μ.w x * f x

def onPaths (μ : Overlap.Law Ω) (n : ℕ) : PathMeasure (Fin n → Ω) where
  paths := univ
  mass := (μ.iid (Fin n)).w
  pos := fun x _ => (μ.iid (Fin n)).pos x
  total := (μ.iid (Fin n)).total
  same := fun j ω η => ∀ i : Fin n, i.val < j → ω i = η i

theorem onPaths_prob (μ : Overlap.Law Ω) (n : ℕ) (E : (Fin n → Ω) → Prop) :
    (onPaths μ n).prob E = (μ.iid (Fin n)).pr E := by
  simp [PathMeasure.prob, PathMeasure.avg, onPaths, Overlap.Law.pr, ind, mul_ite]

theorem expect_image {Y : Type*} (μ : Overlap.Law Ω) (f : Ω → Y)
    (g : Y → ℝ) (A : Finset Y) (hA : ∀ x, f x ∈ A) :
    expect μ (fun x => g (f x)) = ∑ y ∈ A, μ.pr (fun x => f x = y) * g y := by
  unfold expect Overlap.Law.pr
  simp only [Finset.sum_mul]
  rw [sum_comm (s := A)]
  apply sum_congr rfl
  intro x _
  simp [ite_mul, hA]

variable {n : ℕ} (μ : Overlap.Law Ω) (step : Ω → G)

theorem exchange (D : Fin n → Prop) (F : (Fin n → Ω) → ℝ) :
    (onPaths μ n).avg F = (onPaths μ n).avg
      (fun ω => (onPaths μ n).avg (fun η => F (splice D ω η))) := by
  let A := univ.image F
  have ha (ω) : F ω ∈ A := mem_image_of_mem F (mem_univ ω)
  let ν := μ.iid (Fin n)
  have he (ω) : (onPaths μ n).avg (fun η => F (splice D ω η)) =
      ∑ y ∈ A, ν.pr (fun η => F (splice D ω η) = y) * y :=
    expect_image ν (fun η => F (splice D ω η)) id A (fun η => ha _)
  simp_rw [he]
  change expect ν (fun ω => id (F ω)) = _
  rw [expect_image ν F id A ha, avg_sum (onPaths μ n) A
    (fun y ω => ν.pr (fun η => F (splice D ω η) = y) * y)]
  apply sum_congr rfl
  intro y _
  change (μ.iid (Fin n)).pr (fun ω => F ω = y) * y = _
  rw [μ.exchange D, Finset.sum_mul]
  apply sum_congr rfl
  intro ω _
  exact mul_assoc _ _ _

theorem marginal_avg (i : Fin n) (g : Ω → ℝ) :
    (onPaths μ n).avg (fun x => g (x i)) = expect μ g := by
  change expect (μ.iid (Fin n)) (fun x => g (x i)) = _
  rw [expect_image (μ.iid (Fin n)) (fun x => x i) g univ (fun _ => mem_univ _)]
  have he (z : Ω) : (μ.iid (Fin n)).pr (fun x => x i = z) = μ.w z := by
    rw [μ.marginal i (fun x => x = z)]
    simp [Overlap.Law.pr]
  simp only [he, expect]

theorem future_avg {j i : ℕ}
    (f : (Fin n → Ω) → ℝ) (hf : Known (onPaths μ n) j f) (g : G → ℝ) :
    (onPaths μ n).avg
        (fun ω => f ω * g (seg (walk step ω) j (j+i))) =
    (onPaths μ n).avg f *
      (onPaths μ n).avg (fun ω => g (seg (walk step ω) j (j+i))) := by
  rw [exchange μ (inside n j (j+i)), mul_comm, ← avg_scale]
  apply avg_ext
  intro ω
  have he (η) : f (splice (inside n j (j+i)) ω η) = f ω :=
    hf j le_rfl _ _ (by intro k hk; simp [splice, inside, not_le.mpr hk])
  simp_rw [he, walk_in step (show j ≤ j+i by omega)]
  rw [avg_scale, mul_comm]

theorem next_avg {j i : ℕ} (hi : j+i < n)
    (f : (Fin n → Ω) → ℝ) (hf : Known (onPaths μ n) (j+i) f)
    (g : G → Ω → ℝ) :
    (onPaths μ n).avg
      (fun ω => f ω * g (seg (walk step ω) j (j+i)) (ω ⟨j+i,hi⟩)) =
    (onPaths μ n).avg
      (fun ω => f ω * expect μ (g (seg (walk step ω) j (j+i)))) := by
  let k : Fin n := ⟨j+i,hi⟩
  let D := fun l => l = k
  rw [exchange μ D]
  apply avg_ext
  intro ω
  have he (η) (l : Fin n) (hl : l.val < j+i) : splice D ω η l = ω l := by
    have hne : l ≠ k := fun heq => by rw [heq] at hl; exact lt_irrefl _ hl
    simp [D,splice,hne]
  have hw (η) : f (splice D ω η) = f ω := hf (j+i) le_rfl _ _ (he η)
  have hseg (η) : seg (walk step (splice D ω η)) j (j+i) = seg (walk step ω) j (j+i) :=
    seg_agree step (by omega) (fun l _ => he η l)
  have hk (η) : splice D ω η ⟨j+i,hi⟩ = η k := by simp [k,D,splice]
  simp_rw [hw,hseg,hk]
  rw [avg_scale,marginal_avg]

def process (f : G → ℝ) (y : G) (j i : ℕ) (ω : Fin n → Ω) : ℝ :=
  signal f (seg (walk step ω) j (j+i)) y

def increment (f : G → ℝ) (y : G) (h : G) (x : Ω) : ℝ :=
  signal f (step x) (h⁻¹*y)

omit [Fintype Ω] in
theorem process_step (f : G → ℝ) (y : G) {j i : ℕ} (hi : j+i < n)
    (ω : Fin n → Ω) :
    process step f y j (i+1) ω - process step f y j i ω =
      increment step f y (seg (walk step ω) j (j+i)) (ω ⟨j+i,hi⟩) := by
  unfold process increment signal seg
  rw [← Nat.add_assoc, walk, dite_eq_left hi]
  simp only [mul_inv_rev, inv_inv, mul_assoc]
  ring

theorem known_process (f : G → ℝ) (y : G) (j i : ℕ) :
    Known (onPaths μ n) (j+i) (process step f y j i) := by
  intro m hm ω η h
  exact congrArg (fun z => signal f z y)
    (seg_agree step (show j ≤ j+i by omega) (fun k _ hk => h k (by omega)))


def energy (f : G → ℝ) (y : G) (h : G) : ℝ :=
  expect μ (fun x => (increment step f y h x)^2)

theorem weighted_moments (f : G → ℝ) (y : G)
    {a : ℝ} {b : ℕ → ℝ}
    (hmean : ∀ z, expect μ (fun x => signal f (step x) z) = 0)
    (hfirst : a ≤ expect μ (fun x => |signal f (step x) y|))
    (hvar : ∀ j i, j+i < n →
      (onPaths μ n).avg (fun ω => energy μ step f y (seg (walk step ω) j (j+i))) ≤ b i) :
    Moments (onPaths μ n) n (process step f y) a b where
  start := by simp [process, signal, seg]
  adapted := known_process μ step f y
  first := by
    intro j hj g hg hk
    have h (ω : Fin n → Ω) : process step f y j 1 ω = signal f (step (ω ⟨j,hj⟩)) y := by
      simp [process, seg, walk, hj]
    simp_rw [h]
    have he := next_avg μ step (j := j) (i := 0) hj g hk
      (fun _ x => |signal f (step x) y|)
    simp only [Nat.add_zero] at he
    rw [he]
    have heq : (fun x => g x * expect μ (fun z => |signal f (step z) y|)) =
        (fun x => expect μ (fun z => |signal f (step z) y|) * g x) := funext (fun x => mul_comm _ _)
    rw [heq, avg_scale]
    exact mul_le_mul_of_nonneg_right hfirst (avg_nonneg _ hg)
  mart := by
    intro j i hi g hk
    simp_rw [process_step step f y hi]
    rw [next_avg μ step hi g hk (increment step f y)]
    have he (h) : expect μ (increment step f y h) = 0 := hmean _
    simp only [he, mul_zero, avg_const]
  bound := by
    intro j i hi g hg hk
    simp_rw [process_step step f y hi]
    rw [next_avg μ step hi g (hk.later (by omega)) (fun h x => (increment step f y h x)^2)]
    change (onPaths μ n).avg (fun ω => g ω * energy μ step f y (seg (walk step ω) j (j+i))) ≤ _
    rw [future_avg μ step g hk (energy μ step f y), mul_comm]
    exact mul_le_mul_of_nonneg_right (hvar j i hi) (avg_nonneg _ hg)

/-- The simple l² envelope bound in terms of the largest segment atom. -/
theorem variance_bound (f : G → ℝ) (y : G)
    {C : ℝ} (hC : ∀ x (A : Finset G), ∑ z ∈ A, (signal f (step x) z)^2 ≤ C)
    (j i : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (hatom : ∀ z, (μ.iid (Fin n)).pr (fun ω => seg (walk step ω) j (j+i) = z) ≤ r) :
    (onPaths μ n).avg (fun ω => energy μ step f y (seg (walk step ω) j (j+i))) ≤ C * r := by
  let A := univ.image (fun ω : Fin n → Ω => seg (walk step ω) j (j+i))
  have em (z) : 0 ≤ energy μ step f y z :=
    sum_nonneg (fun x _ => mul_nonneg (μ.pos x) (sq_nonneg _))
  have hs : ∑ z ∈ A, energy μ step f y z ≤ C := by
    unfold energy expect
    rw [sum_comm]
    calc
      _ ≤ ∑ x, μ.w x * C := by
        apply sum_le_sum
        intro x _
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (μ.pos x)
        have hi : Function.Injective (fun z : G => z⁻¹*y) := by
          intro z w hz
          exact inv_injective (mul_right_cancel hz)
        have hx := hC x (A.image (fun z => z⁻¹*y))
        rw [sum_image hi.injOn] at hx
        exact hx
      _ = C := by rw [← sum_mul, μ.total, one_mul]
  change expect (μ.iid (Fin n)) (fun ω => energy μ step f y (seg (walk step ω) j (j+i))) ≤ _
  rw [expect_image (μ.iid (Fin n)) (fun ω => seg (walk step ω) j (j+i))
    (energy μ step f y) A (fun ω => mem_image_of_mem _ (mem_univ ω)), mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs hr)
  rw [mul_sum]
  exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hatom z) (em z)

def target (f : G → ℝ) (y : G) (u : G → ℝ) (j : ℕ) (ω : Fin n → Ω) : ℝ :=
  u (walk step ω j * y) - signal f (walk step ω j) (walk step ω j * y)

theorem known_target (f : G → ℝ) (y : G) (u : G → ℝ) (j : ℕ) :
    Known (onPaths μ n) j (target step f y u j) := by
  intro m hm ω η h
  have he := seg_agree step (ω := ω) (η := η) (Nat.zero_le j)
    (fun k _ hk => h k (by omega))
  simp only [seg,walk,inv_one,one_mul] at he
  simp only [target,he]

omit [Fintype Ω] in
theorem shown_iff (f : G → ℝ) (y : G) (u : G → ℝ) (δ : ℝ)
    {j : ℕ} (hj : j ≤ n) (ω : Fin n → Ω) :
    shownAt (process step f y) (target step f y u) δ (fun i => n-i) j ω ↔
      δ < |signal f (walk step ω n) (walk step ω j * y) - u (walk step ω j * y)| := by
  unfold shownAt process signal target seg
  rw [Nat.add_sub_of_le hj]
  simp only [signal, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  ring_nf

/-- Visibility against an arbitrary fixed target on the group, for the
actual product measure on n independent increments. -/
theorem visibility (f : G → ℝ) (y : G) (u : G → ℝ)
    {a C : ℝ} {r : ℕ → ℝ} {k : ℕ} {δ L p s : ℝ} {e d : ℕ → ℝ}
    (hmean : ∀ z, expect μ (fun x => signal f (step x) z) = 0)
    (hfirst : a ≤ expect μ (fun x => |signal f (step x) y|))
    (hC : ∀ x (A : Finset G), ∑ z ∈ A, (signal f (step x) z)^2 ≤ C)
    (hr : ∀ i, 0 ≤ r i)
    (hatom : ∀ j i, j+i < n → ∀ z,
      (μ.iid (Fin n)).pr (fun ω => seg (walk step ω) j (j+i) = z) ≤ r i)
    (hpar : Parameters n k a (fun i => C * r i) δ L p s e d) :
    (μ.iid (Fin n)).pr (fun ω =>
      (((range (n+1)).filter (fun j =>
        δ < |signal f (walk step ω n) (walk step ω j * y) - u (walk step ω j * y)|)).card : ℝ)
           < p * (n/(2*k) : ℕ) / 8) ≤ 2 * exp (-(s * p * (n/(2*k) : ℕ) / 16)) := by
  have M := weighted_moments μ step f y hmean hfirst (fun j i hi =>
    variance_bound μ step f y hC j i (hr i) (hatom j i hi))
  have hh := M.test hpar (target step f y u) (known_target μ step f y u)
  rw [onPaths_prob] at hh
  refine le_trans ((μ.iid (Fin n)).mono ?_) hh
  intro ω h
  rw [count_eq_card]
  refine lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card ?_)) h
  intro j hj
  obtain ⟨hj,hshow⟩ := mem_filter.mp hj
  have hidx : j ≤ n := by have := (starts_bound hj).2; omega
  exact mem_filter.mpr ⟨mem_range.mpr (by omega), (shown_iff step f y u δ hidx ω).mp hshow⟩


end
end GroupBetti.MW.Visible
