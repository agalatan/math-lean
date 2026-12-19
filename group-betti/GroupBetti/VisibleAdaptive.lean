-- group-betti/GroupBetti/VisibleAdaptive.lean
import GroupBetti.VisibleIID
import GroupBetti.VisibleStretch

/-! # Tests chosen as a function of the prefix
For every fixed prefix value we only need an ordinary martingale and
a witness at some short time. Testing uses the full block. -/
namespace GroupBetti.MW.Visible
open Finset Real Overlap
open scoped Classical
noncomputable section

section
variable {X : Type*} {P : PathMeasure X} {n : ℕ} {Z : ℕ → ℕ → X → ℝ}
    {a : ℝ} {b : ℕ → ℝ} {δ L p s : ℝ} {e d : ℕ → ℝ}

theorem Moments.unconditional_miss (M : Moments P n Z 0 b) {j k : ℕ} (ht : j+k ≤ n)
    (C : Parameters n k a b δ L p s e d)
    (h : ∃ i ≤ k, a ≤ P.avg (fun x => |Z j i x|)) (t : ℝ) :
    p ≤ P.avg (fun x => ind (2*δ < |Z j k x - t|)) := by
  obtain ⟨i,hi,h⟩ := h
  have hm := M.mean hi ht (fun x => signTest (Z j i x)) ((M.adapted _ _).post _)
  simp only [sign_mul] at hm
  have ha := h.trans (hm.ge.trans (avg_mono P (g := fun x => |Z j k x|)
    (fun x => sign_le _ _)))
  have cent := M.centered ht (fun _ => 1) (by intro; intros; rfl)
  have sec := M.second ht (fun _ => 1) (fun _ => zero_le_one) (by intro; intros; rfl)
  simp only [one_mul, avg_one, mul_one] at cent sec
  have hpt := avg_mono P (fun x => anti_point C.tol C.height (Z j k x) t)
  rw [avg_scale,avg_add,avg_add,avg_add,avg_scale,avg_scale,cent,avg_const,avg_scale] at hpt
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos C.height)
  linarith [C.lower, mul_le_mul_of_nonneg_left ha C.height.le]

theorem Moments.unconditional_spike (M : Moments P n Z 0 b) {j k l : ℕ}
    (C : Parameters n k a b δ L p s e d) (hl : l ∈ Ioc k n) :
    P.avg (fun x => ind (spike n Z e j l x)) ≤ d l := by
  have h := (M.spike_witness {j} e d C.epos C.dpos C.chebyshev).upper
    j (mem_singleton_self j) l hl (fun _ => 1) (fun _ => zero_le_one) (by intro; intros; rfl)
  simpa only [one_mul,avg_one,mul_one] using h

/-- Two coordinate estimates combine by the elementary square inequality. -/
theorem Moments.diff {W : ℕ → ℕ → X → ℝ} (M : Moments P n Z 0 b) (N : Moments P n W 0 b) :
    Moments P n (fun j i x => Z j i x - W j i x) 0 (fun i => 4*b i) where
  start := by simp [M.start,N.start]
  adapted := fun j i => (M.adapted j i).sub (N.adapted j i)
  first := by
    intro j _ f hf _
    rw [zero_mul]
    exact avg_nonneg P fun x => mul_nonneg (hf x) (abs_nonneg _)
  mart := by
    intro j i hi f hf
    have h := congrArg₂ (· - ·) (M.mart j i hi f hf) (N.mart j i hi f hf)
    rw [sub_self, ← avg_sub] at h
    exact Eq.trans (avg_ext P fun x => by ring) h
  bound := by
    intro j i hi f hf hk
    have hm := M.bound j i hi f hf hk
    have hn := N.bound j i hi f hf hk
    refine le_trans (avg_mono P (g := fun x => 2 * (f x * (Z j (i+1) x - Z j i x)^2) +
        2 * (f x * (W j (i+1) x - W j i x)^2)) ?_) ?_
    · intro x
      linarith [mul_nonneg (hf x)
        (sq_nonneg ((Z j (i+1) x - Z j i x) + (W j (i+1) x - W j i x)))]
    · rw [avg_add,avg_scale,avg_scale]
      linarith
end

variable {G Ω : Type*} [Group G] [Fintype Ω] {n : ℕ}
    (μ : Overlap.Law Ω) (step : Ω → G)

omit [Fintype Ω] in
theorem prefix_same {j : ℕ} {ω η : Fin n → Ω} (h : ∀ i : Fin n, i.val < j → ω i = η i) :
    walk step ω j = walk step η j := by
  have he := seg_agree step (ω := ω) (η := η) (Nat.zero_le j) (fun i _ hi => h i hi)
  simpa only [seg,walk,inv_one,one_mul] using he

/-- Separating the prefix from the suffix by exchanging two independent walks. -/
theorem suffix_avg (j : ℕ) (f : (Fin n → Ω) → ℝ) (hf : Known (onPaths μ n) j f)
    (F : G → (Fin n → Ω) → ℝ)
    (hF : ∀ g ω η, F g (splice (fun i : Fin n => j ≤ i.val) ω η) = F g η) :
    (onPaths μ n).avg (fun ω => f ω * F (walk step ω j) ω) =
      (onPaths μ n).avg (fun ω => f ω * (onPaths μ n).avg (F (walk step ω j))) := by
  let D := fun i : Fin n => j ≤ i.val
  rw [exchange μ D]
  apply avg_ext
  intro ω
  have he (η) (i : Fin n) (hi : i.val < j) : splice D ω η i = ω i :=
    by simp [D,splice,not_le.mpr hi]
  have hw (η) := prefix_same step (he η)
  have hg (η) : f (splice D ω η) = f ω := hf j le_rfl _ _ (he η)
  simp_rw [hg,hw]
  dsimp only [D]
  simp_rw [hF]
  rw [avg_scale]

def chosen (Z : G → ℕ → ℕ → (Fin n → Ω) → ℝ)
    (j i : ℕ) (ω : Fin n → Ω) : ℝ := Z (walk step ω j) j i ω

theorem adaptive_test {k : ℕ} {a : ℝ} {b : ℕ → ℝ}
    {δ L p s : ℝ} {e d : ℕ → ℝ}
    (Z : G → ℕ → ℕ → (Fin n → Ω) → ℝ)
    (M : ∀ g, Moments (onPaths μ n) n (Z g) 0 b)
    (C : Parameters n k a b δ L p s e d)
    (hshort : ∀ g j, j+k ≤ n → ∃ i ≤ k, a ≤ (onPaths μ n).avg (fun ω => |Z g j i ω|))
    (hseg : ∀ g j i ω η, Z g j i (splice (fun l : Fin n => j ≤ l.val) ω η) = Z g j i η)
    (T : G → ℝ) :
    (onPaths μ n).prob (fun ω => count (starts n k)
      (shownAt (chosen step Z) (fun j η => T (walk step η j)) δ (fun j => n-j)) ω <
      p * (n/(2*k) : ℕ) / 8) ≤ 2 * exp (-(s * p * (n/(2*k) : ℕ) / 16)) := by
  let U := fun j (η : Fin n → Ω) => T (walk step η j)
  let P := onPaths μ n
  let A := starts n k
  have hz (j i) : Known P (j+i) (chosen step Z j i) := by
    intro m hm ω η h
    have he := prefix_same step (ω := ω) (η := η) (j := j) (fun l hl => h l (by omega))
    simp only [chosen,he]
    exact (M _).adapted _ _ m hm ω η h
  have hF : Misses P A (shownAt (chosen step Z) U (2*δ) (fun _ => k)) p := by
    constructor
    · intro i hi j hj hij m hm ω η h
      have hle := (starts_sep hi hj hij).trans hm
      have he := prefix_same step (ω := ω) (η := η) (j := i) (fun l hl => h l (by omega))
      simp only [shownAt,hz i k m hle ω η h,U,he]
    · intro j hj f hf hk
      let F := fun g ω => ind (2*δ < |Z g j k ω - T g|)
      change p * P.avg f ≤ (onPaths μ n).avg (fun ω => f ω * F (walk step ω j) ω)
      rw [suffix_avg μ step j f hk F (by intros; simp only [F,hseg]), ← avg_scale]
      apply avg_mono
      intro ω
      rw [mul_comm]
      have ht := (starts_bound hj).1
      exact mul_le_mul_of_nonneg_left ((M _).unconditional_miss ht C (hshort _ j ht) _) (hf ω)
  have hW : Witnesses P A (Ioc k n) (spike n (chosen step Z) e) d := by
    refine ⟨fun l hl => by have := (mem_Ioc.mp hl).1; omega, C.dpos, ?_, ?_⟩
    · intro j _ l _ m hm ω η h
      simp only [spike,hz j l m hm ω η h,hz j (l-1) m (by omega) ω η h]
    · intro j hj l hl f hf hk
      let F := fun g ω => ind (spike n (Z g) e j l ω)
      change (onPaths μ n).avg (fun ω => f ω * F (walk step ω j) ω) ≤ d l * P.avg f
      rw [suffix_avg μ step j f hk F (by intros; simp only [F,spike,hseg]), ← avg_scale]
      apply avg_mono
      intro ω
      rw [mul_comm (d l)]
      exact mul_le_mul_of_nonneg_left ((M _).unconditional_spike C hl) (hf ω)
  have hh := many_survive P hF hW C.prob C.tilt C.tilt_le C.small
    (fun j hj => spike_needed (starts_bound hj).1 U δ e C.budget)
  unfold A at hh
  rwa [starts_card C.block] at hh

end
end GroupBetti.MW.Visible
