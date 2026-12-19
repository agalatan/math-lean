-- group-betti/GroupBetti/HeatTransferWeighted.lean
import GroupBetti.HeatTransferOverlap
import GroupBetti.Rates

/-! Exponential regular and conjugation decay for directed walks.
Compare the lazy walk with the uniform walk on its symmetric closure.
-/
noncomputable section
namespace GroupBetti.MW.HeatTransfer
open Finset Filter
open scoped ENNReal Pointwise

variable {G : Type*} [Group G] [DecidableEq G] (ν : StepMeasure G)

/-- Symmetrization with the identity. -/
def symmetric : Finset G := insert 1 (ν.S ∪ ν.S⁻¹)

namespace Comparison
variable (a : G → G → G)

def U (f : G → ℝ) (x : G) := ∑ s ∈ ν.S, ν.w s * f (a s x)
def V (f : G → ℝ) (x : G) := (f x + U ν a f x) / 2
def Z (f : G → ℝ) (x : G) := (∑ s ∈ symmetric ν, f (a s x)) / (symmetric ν).card
def D (f : G → ℝ) (s x : G) := (f x - f (a s x))^2

omit [Group G] [DecidableEq G] in
private theorem vvar (f : G → ℝ) (x : G) :
    (∑ s ∈ ν.S, ν.w s * D a f s x) ≤ 4 * (V ν a (sq f) x - sq (V ν a f) x) := by
  let m := U ν a f x
  have hh (t : ℝ) : ∑ s ∈ ν.S, ν.w s * (t - f (a s x))^2 =
      t ^ 2 - 2*t*m + U ν a (sq f) x := by
    calc
      _ = ∑ s ∈ ν.S, (ν.w s * t ^ 2 - 2 * t * (ν.w s * f (a s x)) +
             ν.w s * f (a s x) ^ 2) := Finset.sum_congr rfl fun s _ => by ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul, ← Finset.mul_sum, ν.mass, one_mul, m,U,sq]
  have h : 0 ≤ ∑ s ∈ ν.S, ν.w s * (m - f (a s x))^2 :=
    sum_nonneg fun s hs => mul_nonneg (ν.pos s hs) (sq_nonneg _)
  rw [hh] at h
  unfold D
  rw [hh]
  dsimp only [V,sq,m] at h ⊢
  linarith

omit [Group G] [DecidableEq G] in
private theorem vpositive (f : G → ℝ) (x : G) : 0 ≤ 4 * (V ν a (sq f) x - sq (V ν a f) x) :=
  (sum_nonneg fun s hs => mul_nonneg (ν.pos s hs) (show 0 ≤ D a f s x from sq_nonneg _)).trans
    (vvar ν a f x)

private theorem zvar (f : G → ℝ) (x : G) :
    (∑ s ∈ symmetric ν, sq f (a s x)) - (symmetric ν).card * sq (Z ν a f) x ≤
      ∑ s ∈ symmetric ν, D a f s x := by
  let N := ((symmetric ν).card:ℝ)
  have hn : 0 < N := by
    dsimp [N]
    exact_mod_cast card_pos.mpr (show (symmetric ν).Nonempty from ⟨1,by simp [symmetric]⟩)
  have hh : ∑ s ∈ symmetric ν, f (a s x) = Z ν a f x * N :=
    (div_mul_cancel₀ _ hn.ne').symm
  have hv := mul_nonneg hn.le (sq_nonneg (f x - Z ν a f x))
  simp only [D,sub_sq,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul,hh,sq]
  dsimp only [N] at hv ⊢
  linarith

variable (ha : ∀ s x, a s⁻¹ (a s x) = x) (h1 : ∀ x, a 1 x = x)
    {A B : Finset G} {f : G → ℝ}

private theorem hs : ν.S ⊆ symmetric ν := fun _ h =>
  mem_insert_of_mem (mem_union_left _ h)

include ha in
private theorem reindex (hf : Function.support f ⊆ ↑A)
    (hB : ∀ s ∈ symmetric ν, ∀ x ∈ A, a s⁻¹ x ∈ B)
    {s : G} (h : s ∈ symmetric ν) :
    ∑ y ∈ B, sq f (a s y) = ∑ x ∈ A, sq f x := by
  have hsub : A.image (a s⁻¹) ⊆ B := image_subset_iff.mpr (hB s h)
  rw [← sum_subset hsub, Finset.sum_image]
  · have hh (x : G) : a s (a s⁻¹ x) = x := by simpa using ha s⁻¹ x
    simp only [hh]
  · exact (Function.LeftInverse.injective (ha s⁻¹)).injOn
  · intro y _ hny
    have hz : f (a s y) = 0 := by
      by_contra hn
      exact hny (Finset.mem_image.mpr ⟨a s y,hf hn,ha s y⟩)
    simp [sq,hz]

include ha h1 in
private theorem vmass (hf : Function.support f ⊆ ↑A)
    (hB : ∀ s ∈ symmetric ν, ∀ x ∈ A, a s⁻¹ x ∈ B) :
    ∑ y ∈ B, V ν a (sq f) y = ∑ x ∈ A, sq f x := by
  have h : ∑ y ∈ B, sq f y = ∑ x ∈ A, sq f x := by
    simpa only [h1] using reindex ν a ha hf hB (s := 1) (by simp [symmetric])
  have hu : ∑ y ∈ B, U ν a (sq f) y = ∑ x ∈ A, sq f x := by
    unfold U
    rw [sum_comm]
    calc
      _ = ∑ s ∈ ν.S, ν.w s * ∑ x ∈ A, sq f x := by
        refine sum_congr rfl fun s h => ?_
        rw [← Finset.mul_sum,reindex ν a ha hf hB (hs ν h)]
      _ = _ := by rw [← Finset.sum_mul,ν.mass,one_mul]
  simp only [V,← Finset.sum_div,sum_add_distrib,h,hu]
  ring

include ha h1 in
private theorem vbound (hf : Function.support f ⊆ ↑A)
    (hB : ∀ s ∈ symmetric ν, ∀ x ∈ A, a s⁻¹ x ∈ B)
    {s : G} (h : s ∈ ν.S) (C : Finset G) :
    ν.w s * (∑ x ∈ C, D a f s x) ≤ 4 * ((∑ x ∈ A, sq f x) - ∑ x ∈ B, sq (V ν a f) x) := by
  let T := B ∪ C
  have hh : ∀ s ∈ symmetric ν, ∀ x ∈ A, a s⁻¹ x ∈ T :=
    fun s hs x hx => mem_union_left _ (hB s hs x hx)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ x ∈ T, 4 * (V ν a (sq f) x - sq (V ν a f) x) := by
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show C ⊆ T from subset_union_right)
        (fun x _ _ => vpositive ν a f x))
      exact sum_le_sum fun x _ =>
        (single_le_sum (f := fun t => ν.w t * D a f t x)
          (fun t ht => mul_nonneg (ν.pos t ht) (sq_nonneg _)) h).trans (vvar ν a f x)
    _ ≤ _ := by
      rw [← Finset.mul_sum,sum_sub_distrib,vmass ν a ha h1 hf hh]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left
        (sum_le_sum_of_subset_of_nonneg (show B ⊆ T from subset_union_left)
          (fun _ _ _ => sq_nonneg _)) _) (by norm_num)

include ha h1 in
private theorem vmove (hf : Function.support f ⊆ ↑A)
    (hB : ∀ s ∈ symmetric ν, ∀ x ∈ A, a s⁻¹ x ∈ B)
    {m : ℝ} (_hm : 0 < m) (hw : ∀ s ∈ ν.S, m ≤ ν.w s)
    {s : G} (h : s ∈ symmetric ν) :
    m * (∑ x ∈ B, D a f s x) ≤ 4 * ((∑ x ∈ A, sq f x) - ∑ x ∈ B, sq (V ν a f) x) := by
  have h0 (t : G) (ht : t ∈ ν.S) (C : Finset G) :
      m * (∑ x ∈ C, D a f t x) ≤ 4 * ((∑ x ∈ A, sq f x) - ∑ x ∈ B, sq (V ν a f) x) :=
    (mul_le_mul_of_nonneg_right (hw t ht)
      (sum_nonneg fun _ _ => sq_nonneg _)).trans (vbound ν a ha h1 hf hB ht C)
  rcases mem_insert.mp h with rfl|h
  · have hb := sum_nonneg (s := B) (fun x _ => vpositive ν a f x)
    rw [← Finset.mul_sum,sum_sub_distrib,vmass ν a ha h1 hf hB] at hb
    simpa [D,h1] using hb
  rcases mem_union.mp h with h|h
  · exact h0 s h B
  obtain ⟨t,ht,rfl⟩ := mem_inv.mp h
  have hh := h0 t ht (B.image (a t⁻¹))
  rw [sum_image (Function.LeftInverse.injective (ha t⁻¹)).injOn] at hh
  have ht' (x : G) : a t (a t⁻¹ x) = x := by simpa using ha t⁻¹ x
  simpa only [D,ht',sub_sq_comm (f (a t⁻¹ _))] using hh

include ha h1 in
private theorem vcontract (hf : Function.support f ⊆ ↑A)
    (hB : ∀ s ∈ symmetric ν, ∀ x ∈ A, a s⁻¹ x ∈ B)
    {m d : ℝ} (hm : 0 < m) (hw : ∀ s ∈ ν.S, m ≤ ν.w s)
    (hd : ∑ x ∈ B, sq (Z ν a f) x ≤ (1-d) * ∑ x ∈ A, sq f x) :
    (d*m/4) * (∑ x ∈ A, sq f x) ≤ (∑ x ∈ A, sq f x) - ∑ x ∈ B, sq (V ν a f) x := by
  have hz := sum_le_sum (s := B) fun x _ => zvar ν a f x
  rw [sum_sub_distrib, ← Finset.mul_sum, sum_comm, sum_comm (s := B)] at hz
  have hmass : (∑ s ∈ symmetric ν, ∑ x ∈ B, sq f (a s x)) =
      (symmetric ν).card * ∑ x ∈ A, sq f x := by
    have hh := sum_congr (s₁ := symmetric ν) (s₂ := symmetric ν) rfl
      (fun s h => reindex ν a ha hf hB h)
    simpa only [sum_const,nsmul_eq_mul] using hh
  rw [hmass] at hz
  have h := mul_le_mul_of_nonneg_left hz hm.le
  conv_rhs at h => rw [Finset.mul_sum]
  have hh := h.trans (sum_le_sum (s := symmetric ν) fun s h => vmove ν a ha h1 hf hB hm hw h)
  rw [sum_const,nsmul_eq_mul] at hh
  have hn : 0 < ((symmetric ν).card:ℝ) := by
    exact_mod_cast card_pos.mpr (show (symmetric ν).Nonempty from ⟨1,by simp [symmetric]⟩)
  apply le_of_mul_le_mul_left _ hn
  linarith only [hh,mul_le_mul_of_nonneg_left hd (mul_pos hm hn).le]
omit [Group G] [DecidableEq G] in
private theorem delazy (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) (j k : ℕ) (x : G) :
    (Nat.choose j k:ℝ) * ((U ν a)^[k] f) x ≤ (2:ℝ)^j * ((V ν a)^[j] f) x := by
  have hQ (i : ℕ) (x : G) : 0 ≤ ((V ν a)^[i] f) x := by
    induction i generalizing x with
    | zero => exact hf x
    | succ i ih =>
      rw [Function.iterate_succ_apply', V, U]
      exact div_nonneg (add_nonneg (ih x)
        (Finset.sum_nonneg fun s hs => mul_nonneg (ν.pos s hs) (ih _))) (by norm_num)
  induction j generalizing k x with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simpa using hf x
  | succ j ih =>
    rw [Function.iterate_succ_apply' (V ν a), V, pow_succ]
    cases k with
    | zero =>
      have h := ih 0 x
      have hh : 0 ≤ U ν a ((V ν a)^[j] f) x :=
        Finset.sum_nonneg fun s hs => mul_nonneg (ν.pos s hs) (hQ j _)
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul] at h ⊢
      refine h.trans ?_
      rw [mul_assoc, mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hh) (by positivity)
    | succ k =>
      have hs : (Nat.choose j k:ℝ) * U ν a ((U ν a)^[k] f) x ≤
          (2:ℝ)^j * U ν a ((V ν a)^[j] f) x := by
        rw [U,U,Finset.mul_sum,Finset.mul_sum]
        refine Finset.sum_le_sum fun s h => ?_
        rw [mul_left_comm _ (ν.w s), mul_left_comm ((2:ℝ)^j) (ν.w s)]
        exact mul_le_mul_of_nonneg_left (ih k _) (ν.pos s h)
      have hh := ih (k+1) x
      rw [Nat.choose_succ_succ, Nat.cast_add, Function.iterate_succ_apply' (U ν a)]
      rw [Function.iterate_succ_apply' (U ν a)] at hh
      linarith only [hs,hh]

omit [Group G] [DecidableEq G] in
private theorem delazy_middle (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) (j : ℕ) (x : G) :
    ((U ν a)^[j] f) x ≤ ((2*j+1:ℕ):ℝ) * ((V ν a)^[2*j] f) x := by
  have hP (i : ℕ) (x : G) : 0 ≤ ((U ν a)^[i] f) x := by
    induction i generalizing x with
    | zero => exact hf x
    | succ i ih =>
      rw [Function.iterate_succ_apply', U]
      exact Finset.sum_nonneg fun s hs => mul_nonneg (ν.pos s hs) (ih _)
  have hc : (4:ℝ)^j ≤ ((2*j+1:ℕ):ℝ) * (Nat.choose (2*j) j:ℝ) := by
    exact_mod_cast Nat.four_pow_le_two_mul_add_one_mul_centralBinom j
  have hd := delazy ν a f hf (2*j) j x
  rw [pow_mul, show (2:ℝ) ^ 2 = 4 by norm_num] at hd
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4^j by positivity)
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (hP j x)
    _ = _ := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (2*j+1))
    _ = _ := mul_left_comm _ _ _


include ha h1 in
private theorem propagate (hf : Function.support f ⊆ ↑A)
    (hB : ∀ s ∈ symmetric ν, ∀ x ∈ A, a s⁻¹ x ∈ B) :
    Function.support (V ν a f) ⊆ ↑B := by
  intro x hx
  by_contra hn
  have hh (s : G) (hs : s ∈ symmetric ν) : f (a s x) = 0 := by
    by_contra h
    exact hn (show x ∈ B by simpa only [ha] using hB s hs _ (hf h))
  have hz : f x = 0 := by simpa only [h1] using hh 1 (by simp [symmetric])
  have hu : U ν a f x = 0 := sum_eq_zero fun s h => by rw [hh s (hs ν h), mul_zero]
  exact hx (by simp [V,hz,hu])

include ha h1 in
theorem geometric (hw : ∀ s ∈ ν.S, 0 < ν.w s)
    (P : G → Prop) (F : Finset G → Finset G)
    (hF : ∀ A, ∀ s ∈ symmetric ν, ∀ x ∈ A, a s⁻¹ x ∈ F A)
    (hP : ∀ A, (∀ x ∈ A, P x) → (∀ x ∈ F A, P x))
    {d : ℝ} (hd : 0 < d)
    (he : ∀ (A : Finset G) (f : G → ℝ), (∀ x ∈ A, P x) → Function.support f ⊆ ↑A →
      ∑ x ∈ F A, sq (Z ν a f) x ≤ (1-d) * ∑ x ∈ A, sq f x) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ z, P z → ∀ (n : ℕ) (y : G),
      (U ν a)^[n] (spike z) y ≤ K * Real.exp (-c * n) := by
  have hu : ν.S.Nonempty := by
    by_contra! h
    have h' := ν.mass
    simp [h] at h'
  obtain ⟨s,hs,hmin⟩ := ν.S.exists_min_image ν.w hu
  let c := d * ν.w s / 4 / 2
  have hm := hw s hs
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨2/c+1,c,by positivity,hc,fun z hz n y => ?_⟩
  let A (i : ℕ) := F^[i] {z}
  let f (i : ℕ) := (V ν a)^[i] (spike z)
  have hy (i : ℕ) : ∀ x ∈ A i, P x := by
    induction i with
    | zero => simp [A,hz]
    | succ i ih => dsimp only [A]; rw [Function.iterate_succ_apply']; exact hP _ ih
  have hf (i : ℕ) : Function.support (f i) ⊆ ↑(A i) := by
    induction i with
    | zero => simp [f,A,spike,Function.support,eq_comm]
    | succ i ih =>
      dsimp only [f,A]
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact propagate ν a ha h1 ih (hF _)
  have hE (i : ℕ) : (∑ x ∈ A i, sq (f i) x) ≤ Real.exp (-(2*c)*i) := by
    induction i with
    | zero => simp [A,f,spike,sq]
    | succ i ih =>
      have h := vcontract ν a ha h1 (hf i) (hF _) hm hmin (he _ _ (hy i) (hf i))
      have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(2*c)))
        (sum_nonneg (s := A i) (fun x _ => show 0 ≤ sq (f i) x from sq_nonneg _))
      dsimp only [f,A]
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
        Nat.cast_succ,mul_add,mul_one,Real.exp_add,mul_comm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)
      change (∑ x ∈ F (A i), sq (V ν a (f i)) x) ≤ _
      dsimp [c] at hh ⊢
      linarith only [h,hh]
  have hval : f (2*n) y ≤ Real.exp (-(2*c)*n) := by
    refine (Real.le_sqrt_of_sq_le (y := (Real.exp (-(2*c)*n))^2) ?_).trans
      (Real.sqrt_sq (Real.exp_pos _).le).le
    rw [← Real.exp_nat_mul,show ((2:ℕ):ℝ)*(-(2*c)*n) = -(2*c)*((2*n:ℕ):ℝ) by push_cast; ring]
    refine le_trans ?_ (hE (2*n))
    by_cases h : f (2*n) y = 0
    · rw [h,zero_pow (by decide : 2 ≠ 0)]
      exact sum_nonneg fun _ _ => sq_nonneg _
    · exact single_le_sum (f := sq (f (2*n))) (fun _ _ => sq_nonneg _) (hf (2*n) h)
  have hh : ((2*n+1 : ℕ):ℝ) ≤ (2/c+1) * Real.exp (c*n) := by
    push_cast
    rw [add_mul,one_mul]
    refine add_le_add ?_ (Real.one_le_exp_iff.mpr (by positivity))
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith only [Real.add_one_le_exp (c*n)]
  refine (delazy_middle ν a (spike z) (fun x => by
    rw [spike];split <;> norm_num) n y).trans ?_
  refine (mul_le_mul_of_nonneg_left hval (Nat.cast_nonneg (2*n+1))).trans ?_
  refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, ← Real.exp_add, show c*n+ -(2*c)*n = -c*n by ring]

theorem left_geometric (hw : ∀ s ∈ ν.S, 0 < ν.w s) (he : Burnside.Expands (symmetric ν)) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ (n : ℕ) (y : G),
      (U ν (fun s x => s⁻¹*x))^[n] (spike 1) y ≤ K * Real.exp (-c * n) := by
  let S := symmetric ν
  obtain ⟨ε,hε,he⟩ := he
  let δ := ε/2
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hs : S.Nonempty := ⟨1,by simp [S,symmetric]⟩
  have hn : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  have he' : ∀ A : Finset G, (1+2*δ) * (A.card : ℝ) ≤ ((S * A).card : ℝ) := by
    rwa [show 1+2*δ = 1+ε by dsimp [δ]; ring]
  have h := geometric ν (fun s x => s⁻¹*x) (fun s x => by simp)
    (fun x => by simp) hw (fun _ => True) (fun A => S*A)
    (fun A s hs x hx => by simpa using Finset.mul_mem_mul hs hx)
    (fun _ _ _ _ => trivial)
    (d := δ^2 / ((1+δ) * S.card)) (by positivity)
    (fun A f _ hf => Burnside.energy_step hs hd he' f hf)
  obtain ⟨K,c,hK,hc,h⟩ := h
  exact ⟨K,c,hK,hc,h 1 trivial⟩

theorem conj_geometric (hw : ∀ s ∈ ν.S, 0 < ν.w s)
    (P : G → Prop) (he : Burnside.ConjExpands (symmetric ν) P)
    (hinv : ∀ s ∈ symmetric ν, ∀ h : G, P h → P (s*h*s⁻¹)) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ z, P z → ∀ (n : ℕ) (y : G),
      (U ν (fun s x => s⁻¹*x*s))^[n] (spike z) y ≤ K * Real.exp (-c * n) := by
  let S := symmetric ν
  obtain ⟨ε,hε,he⟩ := he
  let δ := ε/2
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hs : S.Nonempty := ⟨1,by simp [S,symmetric]⟩
  have hn : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  have he' : ∀ A : Finset G, (∀ a ∈ A, P a) →
      (1+2*δ) * (A.card : ℝ) ≤ ((Burnside.conjSet S A).card : ℝ) := by
    rwa [show 1+2*δ = 1+ε by dsimp [δ]; ring]
  refine geometric ν _ (fun s x => by simp [mul_assoc]) (fun x => by simp) hw P
    (Burnside.conjSet S) ?_ ?_ (d := δ^2 / ((1+δ) * S.card)) (by positivity)
    (fun A f hA hf => Burnside.conj_energy_step hs hd he' f hA hf)
  · intro A s hs x hx
    exact Burnside.mem_conjSet.mpr ⟨s,hs,x,hx,by simp⟩
  · intro A hA y hy
    obtain ⟨s,hs,x,hx,rfl⟩ := Burnside.mem_conjSet.mp hy
    exact hinv s hs x (hA x hx)

end Comparison

variable {Ω : Type*} [Fintype Ω] (μ : Overlap.Law Ω) (step : Ω → G)

theorem push_endpoint_action (a : G → G → G) (z : G) (b : G → G)
    (hb : b 1 = z) (ha : ∀ s x y, b (s*x) = y ↔ b x = a s y) (n : ℕ) (y : G) :
    (μ.iid (Fin n)).pr (fun ω => b (Overlap.walk step ω n) = y) =
      (Comparison.U (push μ step) a)^[n] (spike z) y := by
  induction n generalizing y with
  | zero =>
    by_cases h : z = y
    · simp [hb,h,Overlap.Law.pr,Overlap.Law.iid,Overlap.walk,spike]
    · simp [hb,h,Overlap.Law.pr,Overlap.walk,spike]
  | succ n ih =>
    rw [Overlap.endpoint_rec μ step n (fun x => b x = y), Function.iterate_succ_apply',Comparison.U]
    refine Eq.trans ?_ (active_sum μ step
      (fun s => (Comparison.U (push μ step) a)^[n] (spike z) (a s y))).symm
    exact sum_congr rfl fun t _ => by simp only [ha,ih]

/-- Simultaneous endpoint estimates on any conjugation-invariant part
of the conjugation action on which vertex expansion holds. -/
theorem weighted_decay_on (P : G → Prop)
    (he : Burnside.Expands (symmetric (push μ step)))
    (hc : Burnside.ConjExpands (symmetric (push μ step)) P)
    (hinv : ∀ s ∈ symmetric (push μ step), ∀ h : G, P h → P (s*h*s⁻¹)) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ n : ℕ,
      (∀ z, (μ.iid (Fin n)).pr (fun ω => Overlap.walk step ω n = z) ≤
        K * Real.exp (-c * n)) ∧
      (∀ x y, P x → (μ.iid (Fin n)).pr (fun ω =>
        Overlap.walk step ω n * x * (Overlap.walk step ω n)⁻¹ = y) ≤
          K * Real.exp (-c * n)) := by
  obtain ⟨K,c,hK,hc',hleft⟩ :=
    Comparison.left_geometric _ (push_pos μ step) he
  obtain ⟨B,d,hB,hd,hconj⟩ :=
    Comparison.conj_geometric _ (push_pos μ step) P hc hinv
  refine ⟨max K B,min c d, hK.trans_le (le_max_left _ _), lt_min hc' hd, fun n => ⟨?_,?_⟩⟩
  · intro z
    have hh := push_endpoint_action μ step (fun s y => s⁻¹*y) 1 (fun x => x) rfl
      (fun s x y => (eq_inv_mul_iff_mul_eq).symm) n z
    refine hh.le.trans ((hleft n z).trans ?_)
    exact mul_le_mul (le_max_left _ _)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg _)))
      (Real.exp_pos _).le (hK.le.trans (le_max_left _ _))
  · intro x y hx
    have hh := push_endpoint_action μ step (fun s z => s⁻¹*z*s) x
      (fun z => z*x*z⁻¹) (by simp) (fun s t z => by
        rw [← mul_inv_eq_iff_eq_mul,eq_inv_mul_iff_mul_eq]
        simp only [mul_inv_rev,mul_assoc]) n y
    refine hh.le.trans ((hconj x hx n y).trans ?_)
    exact mul_le_mul (le_max_right _ _)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg (min_le_right _ _)) (Nat.cast_nonneg _)))
      (Real.exp_pos _).le (hK.le.trans (le_max_left _ _))

/-- Arbitrary finite laws, with no symmetry, aperiodicity, or lower bound
on their individual probabilities. Expansion is tested on the symmetric
closure of the positive support with the identity adjoined. -/
theorem weighted_decay
    (he : Burnside.Expands (symmetric (push μ step)))
    (hc : Burnside.ConjExpands (symmetric (push μ step)) (fun x => x ≠ 1)) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ MW.Disperses μ step K c 1 := by
  have hi : ∀ s ∈ symmetric (push μ step), ∀ x : G, x ≠ 1 → s*x*s⁻¹ ≠ 1 := by
    intro s _ x hx heq
    apply hx
    calc x = s⁻¹ * (s*x*s⁻¹) * s := by group
         _ = 1 := by simp [heq]
  obtain ⟨K,c,hK,hc,h⟩ := weighted_decay_on μ step _ he hc hi
  exact ⟨K,c,hK,hc,by simpa only [MW.Disperses, Real.rpow_one] using h⟩

end GroupBetti.MW.HeatTransfer
