-- group-betti/GroupBetti/HeatTransferGrowth.lean
import GroupBetti.HeatTransfer
import Mathlib.Data.Nat.Choose.Central

/-!
Heat-kernel estimates by displacement and averaging in word balls.
The norm estimates below do not require a finitely generated ambient group.
-/

open Filter Finset
open scoped ENNReal Topology Pointwise

noncomputable section
namespace GroupBetti.MW.HeatTransfer
variable {G : Type*} [Group G] (μ : StepMeasure G)

/-- Lazification is used only to estimate the kernels of the original walk. -/
def Q (f : G → ℝ) (x : G) := (f x + P μ f x) / 2

def sq (f : G → ℝ) (x : G) := f x ^ 2
def osc (f : G → ℝ) (g x : G) := (f x - f (g⁻¹ * x)) ^ 2

theorem Q_mass {f : G → ℝ} (hf : Summable f) : HasSum (Q μ f) (∑' x, f x) := by
  have hp : HasSum (P μ f) (∑' x, f x) := mass_preserved μ 1 hf
  have h := (hf.hasSum.add hp).div_const (2:ℝ)
  rw [show ((∑' x, f x) + ∑' x, f x) / 2 = ∑' x, f x by ring] at h
  exact h

theorem Q_var (f : G → ℝ) (x : G) :
    (∑ s ∈ μ.S, μ.w s * osc f s x) + (P μ (sq f) x - (P μ f x)^2) =
      4 * (Q μ (sq f) x - sq (Q μ f) x) := by
  have h : (∑ s ∈ μ.S, μ.w s * osc f s x) =
      f x ^ 2 - 2 * f x * P μ f x + P μ (sq f) x := by
    calc
      _ = ∑ s ∈ μ.S, (μ.w s * f x ^ 2 - 2 * f x * (μ.w s * f (s⁻¹*x)) +
             μ.w s * f (s⁻¹*x) ^ 2) := by
        exact Finset.sum_congr rfl fun s _ => by rw [osc]; ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul, ← Finset.mul_sum, μ.mass, one_mul, P, sq]
  rw [h]
  simp only [sq,Q]
  ring

theorem Q_var_bound (f : G → ℝ) (x : G) :
    (∑ s ∈ μ.S, μ.w s * osc f s x) ≤ 4 * (Q μ (sq f) x - sq (Q μ f) x) := by
  rw [← Q_var]
  have h := iterate_Jensen μ (show (1:ℝ) ≤ 2 by norm_num) f 1 x
  simp only [Function.iterate_one, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
  exact le_add_of_nonneg_right (sub_nonneg.mpr h)

theorem Q_jensen (f : G → ℝ) (x : G) :
    sq (Q μ f) x ≤ Q μ (sq f) x := by
  have h := (Finset.sum_nonneg (fun s hs =>
    mul_nonneg (μ.pos s hs) (show 0 ≤ osc f s x from sq_nonneg _))).trans (Q_var_bound μ f x)
  linarith

theorem Q_mem {f : G → ℝ} (hf : Summable (sq f)) :
    Summable (sq (Q μ f)) ∧ (∑' x, sq (Q μ f) x) ≤ ∑' x, sq f x := by
  have h := Q_mass μ hf
  have hm := h.summable.of_nonneg_of_le (fun _ => sq_nonneg _) (Q_jensen μ f)
  exact ⟨hm, (hm.tsum_le_tsum (Q_jensen μ f) h.summable).trans h.tsum_eq.le⟩

theorem variance_bound {f : G → ℝ} (hf : Summable (sq f)) {s : G} (hs : s ∈ μ.S)
    (A : Finset G) :
    μ.w s * (∑ x ∈ A, osc f s x) ≤ 4 * ((∑' x, sq f x) - ∑' x, sq (Q μ f) x) := by
  have hv := ((Q_mass μ hf).sub (Q_mem μ hf).1.hasSum).mul_left 4
  rw [← hv.tsum_eq, Finset.mul_sum]
  refine le_trans (b := ∑ x ∈ A, 4 * (Q μ (sq f) x - sq (Q μ f) x)) ?_
    (hv.summable.sum_le_tsum A (fun x _ => by linarith [Q_jensen μ f x]))
  exact Finset.sum_le_sum (fun x _ =>
    (Finset.single_le_sum (f := fun s => μ.w s * osc f s x)
      (fun s hs => mul_nonneg (μ.pos s hs) (sq_nonneg _)) hs).trans (Q_var_bound μ f x))

/-- Uniform displacement bound on a finite set of generators. -/
def Moves (S : Finset G) (f : G → ℝ) (D : ℝ) : Prop :=
  ∀ s ∈ S, ∀ A : Finset G, ∑ x ∈ A, osc f s x ≤ D

variable [DecidableEq G]

theorem osc_reindex (f : G → ℝ) (s g : G) (A : Finset G) :
    ∑ y ∈ A.image (fun x => s⁻¹ * x), osc f g y =
      ∑ x ∈ A, osc f g (s⁻¹ * x) :=
    Finset.sum_image (mul_right_injective s⁻¹).injOn

theorem Moves.symm {f : G → ℝ} {D : ℝ} {S : Finset G} (h : Moves S f D) :
    Moves (S ∪ S⁻¹) f D := by
  intro s hs A
  rcases Finset.mem_union.mp hs with hs|hs
  · exact h s hs A
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_inv.mp hs
    have hh := h t ht (A.image (fun x => (t⁻¹)⁻¹ * x))
    rw [osc_reindex] at hh
    simpa only [osc, inv_inv, inv_mul_cancel_left, sub_sq_comm (f (t * _))] using hh

theorem Moves.ball {f : G → ℝ} {D : ℝ} {S : Finset G} (h : Moves S f D)
    (R : ℕ) {g : G} (hg : g ∈ S ^ R) (A : Finset G) :
    ∑ x ∈ A, osc f g x ≤ (R : ℝ)^2 * D := by
  induction R generalizing g A with
  | zero =>
    simp at hg
    simp [hg, osc]
  | succ R ih =>
    cases R with
    | zero =>
      simpa only [Nat.cast_zero, zero_add, Nat.cast_one, one_pow, one_mul]
        using h g (by simpa using hg) A
    | succ r =>
      let N : ℝ := ((r+1 : ℕ):ℝ)
      have hn : 0 < N := by dsimp [N]; positivity
      rw [pow_succ'] at hg
      obtain ⟨s, hs, g, hg', rfl⟩ := Finset.mem_mul.mp hg
      have hh := ih hg' (A.image fun x => s⁻¹ * x)
      rw [osc_reindex] at hh
      have hi (x : G) :
          N * osc f (s*g) x ≤ N * (N+1) * osc f s x + (N+1) * osc f g (s⁻¹*x) := by
        simp only [osc, mul_inv_rev, mul_assoc]
        nlinarith only [sq_nonneg (N * (f x - f (s⁻¹*x)) - (f (s⁻¹*x)-f (g⁻¹*(s⁻¹*x))))]
      have hs' := Finset.sum_le_sum (s := A) (fun x _ => hi x)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hs'
      rw [Nat.cast_succ]
      change _ ≤ (N + 1)^2 * D
      change _ ≤ N^2 * D at hh
      apply le_of_mul_le_mul_left _ hn
      refine hs'.trans ?_
      have h := add_le_add (mul_le_mul_of_nonneg_left (h s hs A)
        (show 0 ≤ N * (N+1) by positivity))
        (mul_le_mul_of_nonneg_left hh (show 0 ≤ N+1 by positivity))
      exact h.trans_eq (by ring)

/-- Compare total displacement with mass averaged over an entire ball.
This formulation does not require the function to have finite support. -/
theorem volume_inequality {f : G → ℝ} (hf : Summable (sq f))
    (h1 : HasSum f 1) (hn : ∀ x, 0 ≤ f x) {S : Finset G} {D : ℝ} (h : Moves S f D)
    (R : ℕ) :
    ((S ^ R).card : ℝ) * ((∑' x, sq f x) - (R : ℝ)^2 * D) ≤ 2 := by
  let B := S ^ R
  let M := (R : ℝ)^2 * D
  have H (A : Finset G) :
      (B.card : ℝ) * ((∑ x ∈ A, sq f x) - M) ≤ 2 := by
    have hg (g : G) (hg : g ∈ B) :
        (∑ x ∈ A, sq f x) - M ≤ ∑ x ∈ A, 2 * f x * f (g⁻¹*x) := by
      have ht := Finset.sum_le_sum (s := A) (f := sq f)
        (g := fun x => osc f g x + 2 * f x * f (g⁻¹*x))
        (fun x _ => by rw [osc,sq]; nlinarith only [sq_nonneg (f (g⁻¹*x))])
      rw [Finset.sum_add_distrib] at ht
      exact sub_le_iff_le_add'.mpr (ht.trans (add_le_add_left (h.ball R hg A) _))
    have hi (x : G) : ∑ g ∈ B, f (g⁻¹*x) ≤ 1 := by
      have inj : Function.Injective (fun g : G => g⁻¹ * x) :=
        fun _ _ he => inv_injective (mul_right_cancel he)
      rw [← Finset.sum_image inj.injOn]
      exact (h1.summable.sum_le_tsum _ (fun y _ => hn y)).trans h1.tsum_eq.le
    have hsum := Finset.sum_le_sum hg
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_comm] at hsum
    refine hsum.trans (le_trans (b := ∑ x ∈ A, 2 * f x) ?_ ?_)
    · refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (mul_nonneg (by norm_num) (hn x)) (hi x)
    · rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (by norm_num)
        ((h1.summable.sum_le_tsum _ (fun y _ => hn y)).trans h1.tsum_eq.le)
  exact le_of_tendsto ((hf.hasSum.sub_const M).const_mul (B.card:ℝ)) (Eventually.of_forall H)

theorem ball_energy (hw : ∀ s ∈ μ.S, 0 < μ.w s) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : G → ℝ, Summable (sq f) → HasSum f 1 →
      (∀ x, 0 ≤ f x) → ∀ R : ℕ,
      (((μ.S ∪ μ.S⁻¹)^R).card:ℝ) * ((∑' x, sq f x) -
        (R : ℝ)^2 * (C * ((∑' x, sq f x) - ∑' x, sq (Q μ f) x))) ≤ 2 := by
  have hS : μ.S.Nonempty := by
    by_contra! h
    have h' := μ.mass
    simp [h] at h'
  obtain ⟨s,hs,hmin⟩ := μ.S.exists_min_image μ.w hS
  have hp := hw s hs
  refine ⟨4 / μ.w s, by positivity, fun f hf h1 hn R => volume_inequality hf h1 hn
    (Moves.symm ?_) R⟩
  intro t ht A
  rw [div_mul_eq_mul_div, le_div_iff₀ hp, mul_comm _ (μ.w s)]
  exact (mul_le_mul_of_nonneg_right (hmin _ ht)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (variance_bound μ hf ht A)

/-- Faster than any polynomial volume growth, in the symmetric generating set. -/
def FastGrowth (S : Finset G) : Prop :=
  ∀ b : ℝ, 0 < b → ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ,
    c * (R:ℝ) ^ b ≤ ((S ∪ S⁻¹) ^ R).card

private theorem scale_ball (hg : FastGrowth μ.S) {t : ℝ} (ht : 0 < t) :
    ∃ B : ℝ, 0 < B ∧ ∀ u : ℝ, 0 < u → u ≤ 1 → ∃ R : ℕ,
      4 ≤ (((μ.S ∪ μ.S⁻¹)^R).card:ℝ) * u ∧ (R:ℝ)^2 * u^t ≤ B := by
  let b := 2 / t
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨c,hc,hvol⟩ := hg b hb
  let K := (4/c)^(b⁻¹)
  have hk : 0 < K := by dsimp [K]; positivity
  refine ⟨(K+1)^2, by positivity, fun u hu hu1 => ?_⟩
  let v := u ^ (t/2)
  have hv : 0 < v := Real.rpow_pos_of_pos hu _
  have hv1 : v ≤ 1 := Real.rpow_le_one hu.le hu1 (by positivity)
  have hvb : v ^ b = u := by
    dsimp [v,b]
    rw [← Real.rpow_mul hu.le, show t/2 * (2/t) = 1 by
      rw [← mul_div_assoc, div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), div_self ht.ne'],
      Real.rpow_one]
  let R := ⌈K / v⌉₊
  have hR : K / v ≤ (R:ℝ) := Nat.le_ceil _
  have hR' : (R:ℝ) < K / v + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨R, ?_, ?_⟩
  · have hh := Real.rpow_le_rpow hk.le ((div_le_iff₀ hv).mp hR) hb.le
    rw [Real.mul_rpow (Nat.cast_nonneg _) hv.le, hvb] at hh
    have hK : K ^ b = 4/c := Real.rpow_inv_rpow (by positivity) hb.ne'
    rw [hK, div_le_iff₀ hc] at hh
    exact hh.trans (by
      rw [mul_comm _ c, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hvol _) hu.le)
  · have hr' : (R:ℝ)*v ≤ K+1 := by
      have h := mul_lt_mul_of_pos_right hR' hv
      rw [add_mul, div_mul_cancel₀ _ hv.ne', one_mul] at h
      linarith
    have hv2 : v^2 = u^t := by
      dsimp [v]
      rw [← Real.rpow_two, ← Real.rpow_mul hu.le, div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    rw [← hv2, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hr' 2

private theorem scalar_step {u v t B C : ℝ} (hu : 0 < u) (hv : 0 ≤ v) (_hle : v ≤ u)
    (ht : 0 < t) (ht1 : t ≤ 1) (hC : 0 < C) (hB : 0 < B)
    (hineq : u * u^t ≤ B * (C * (u-v))) :
    u^(t+t) ≤ (B*C/t) * (u^t - v^t) := by
  have h := rpow_one_add_le_one_add_mul_self
    (show (-1:ℝ) ≤ v/u - 1 by linarith [div_nonneg hv hu.le]) ht.le ht1
  rw [add_sub_cancel, Real.div_rpow hv hu.le, div_le_iff₀ (Real.rpow_pos_of_pos hu t)] at h
  have h' := mul_le_mul_of_nonneg_right h hu.le
  rw [mul_assoc, mul_comm (u^t) u, ← mul_assoc] at h'
  have he : (1 + t * (v / u - 1)) * u = u - t*(u-v) := by
    rw [add_mul, one_mul, mul_assoc, sub_mul, div_mul_cancel₀ _ hu.ne']
    ring
  rw [he] at h'
  have hh : t * (u-v) * u^t ≤ u * (u^t - v^t) := by linarith
  rw [Real.rpow_add hu, div_mul_eq_mul_div, le_div_iff₀ ht]
  apply le_of_mul_le_mul_left _ hu
  calc
    _ = (u * u^t) * (t * u^t) := by ring
    _ ≤ B * (C * (u-v)) * (t * u^t) :=
      mul_le_mul_of_nonneg_right hineq (by positivity)
    _ = (B*C) * (t * (u-v) * u^t) := by ring
    _ ≤ (B*C) * (u * (u^t - v^t)) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

/-- Abstract summability from the inequality on balls. -/
theorem sum_of_ball_energy (hg : FastGrowth μ.S)
    {C : ℝ} (hC : 0 < C) {u : ℕ → ℝ} (h0 : ∀ i, 0 ≤ u i)
    (h1 : ∀ i, u i ≤ 1) (hle : ∀ i, u (i+1) ≤ u i)
    (he : ∀ i R : ℕ, (((μ.S ∪ μ.S⁻¹)^R).card:ℝ) *
      (u i - (R : ℝ)^2 * (C * (u i - u (i+1)))) ≤ 2)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    Summable fun i => u i ^ (t+t) := by
  obtain ⟨B,hB,hb⟩ := scale_ball μ hg ht
  let D := 2*B*C/t
  have hd : 0 ≤ D := by dsimp [D]; positivity
  apply summable_of_sum_range_le (c := D * (u 0)^t) (fun i => Real.rpow_nonneg (h0 _) _)
  intro n
  have hh (i : ℕ) : u i ^ (t+t) ≤ D * (u i ^ t - u (i+1) ^ t) := by
    by_cases h : u i = 0
    · have h' : u (i+1) = 0 := le_antisymm ((hle i).trans_eq h) (h0 _)
      simp [h, h', Real.zero_rpow ht.ne', Real.zero_rpow (add_pos ht ht).ne']
    have hu := lt_of_le_of_ne (h0 i) (Ne.symm h)
    obtain ⟨R,hR,hB'⟩ := hb _ hu (h1 i)
    let L : ℝ := ((μ.S ∪ μ.S⁻¹)^R).card
    have hl : 0 < L := pos_of_mul_pos_left (show 0 < L * u i from
        lt_of_lt_of_le (by norm_num) hR) hu.le
    have hu' : u i ≤ 2 * (R:ℝ)^2 * (C * (u i - u (i+1))) := by
      apply le_of_mul_le_mul_left _ hl
      dsimp [L]
      linarith only [he i R, hR]
    refine scalar_step hu (h0 _) (hle i) ht ht1 hC (mul_pos (by norm_num) hB) ?_
    have h4 := mul_le_mul_of_nonneg_right hu' (Real.rpow_nonneg hu.le t)
    have h5 := mul_le_mul_of_nonneg_right hB' (mul_nonneg hC.le (sub_nonneg.mpr (hle i)))
    linarith only [h4,h5]
  refine (Finset.sum_le_sum (s := Finset.range n) (fun i _ => hh i)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub' (fun i => u i ^ t)]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.rpow_nonneg (h0 _) _)) hd

def spike (y x : G) : ℝ := if y = x then 1 else 0
def lazyHeat (j : ℕ) := (Q μ)^[j] (spike 1)
def energy (j : ℕ) := ∑' x, sq (lazyHeat μ j) x

theorem lazy_mass (j : ℕ) : HasSum (lazyHeat μ j) 1 := by
  induction j with
  | zero => exact hasSum_ite_eq' (1:G) (1:ℝ)
  | succ j ih =>
    have h := Q_mass μ ih.summable
    rw [ih.tsum_eq] at h
    simpa only [lazyHeat, Function.iterate_succ_apply'] using h

theorem lazy_nonneg (j : ℕ) (x : G) : 0 ≤ lazyHeat μ j x := by
  induction j generalizing x with
  | zero => simp [lazyHeat, spike]; split <;> norm_num
  | succ j ih =>
    rw [lazyHeat, Function.iterate_succ_apply', Q, P]
    exact div_nonneg (add_nonneg (ih x)
      (Finset.sum_nonneg fun s hs => mul_nonneg (μ.pos s hs) (ih _))) (by norm_num)

theorem lazy_sq (j : ℕ) : Summable (sq (lazyHeat μ j)) := by
  induction j with
  | zero =>
    have h : sq (lazyHeat μ 0) = spike 1 := by
      funext x
      simp only [sq, lazyHeat, Function.iterate_zero_apply, spike]
      split <;> simp
    rw [h]
    exact (lazy_mass μ 0).summable
  | succ j ih =>
    rw [lazyHeat, Function.iterate_succ_apply']
    exact (Q_mem μ ih).1

theorem energy_antitone : Antitone (energy μ) := by
  refine antitone_nat_of_succ_le fun i => ?_
  unfold energy
  rw [lazyHeat, Function.iterate_succ_apply']
  exact (Q_mem μ (lazy_sq μ i)).2

theorem energy_unit (j : ℕ) : energy μ j ≤ 1 := by
  refine (energy_antitone μ (Nat.zero_le j)).trans ?_
  have h : sq (lazyHeat μ 0) = spike 1 := by
    funext x
    simp only [sq, lazyHeat, Function.iterate_zero_apply, spike]
    split <;> simp
  rw [energy, h]
  exact (lazy_mass μ 0).tsum_eq.le

theorem energy_nonneg (j : ℕ) : 0 ≤ energy μ j := tsum_nonneg fun _ => sq_nonneg _

theorem energy_summable (hw : ∀ s ∈ μ.S, 0 < μ.w s) (hg : FastGrowth μ.S)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    Summable fun i => energy μ i ^ (t+t) := by
  obtain ⟨C,hC,hh⟩ := ball_energy μ hw
  refine sum_of_ball_energy μ hg hC (energy_nonneg μ) (energy_unit μ)
    (fun i => energy_antitone μ (Nat.le_succ i)) ?_ ht ht1
  intro i R
  have h := hh _ (lazy_sq μ i) (lazy_mass μ i) (lazy_nonneg μ i) R
  simpa only [energy,lazyHeat,Function.iterate_succ_apply'] using h

omit [DecidableEq G] in
theorem delazy (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) (j k : ℕ) (x : G) :
    (Nat.choose j k:ℝ) * ((P μ)^[k] f) x ≤ (2:ℝ)^j * ((Q μ)^[j] f) x := by
  have hQ (i : ℕ) (x : G) : 0 ≤ ((Q μ)^[i] f) x := by
    induction i generalizing x with
    | zero => exact hf x
    | succ i ih =>
      rw [Function.iterate_succ_apply', Q, P]
      exact div_nonneg (add_nonneg (ih x)
        (Finset.sum_nonneg fun s hs => mul_nonneg (μ.pos s hs) (ih _))) (by norm_num)
  induction j generalizing k x with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simpa using hf x
  | succ j ih =>
    rw [Function.iterate_succ_apply' (Q μ), Q, pow_succ]
    cases k with
    | zero =>
      have h := ih 0 x
      have hh : 0 ≤ P μ ((Q μ)^[j] f) x :=
        Finset.sum_nonneg fun s hs => mul_nonneg (μ.pos s hs) (hQ j _)
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul] at h ⊢
      refine h.trans ?_
      rw [mul_assoc, mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hh) (by positivity)
    | succ k =>
      have hs : (Nat.choose j k:ℝ) * P μ ((P μ)^[k] f) x ≤
          (2:ℝ)^j * P μ ((Q μ)^[j] f) x := by
        rw [P,P,Finset.mul_sum,Finset.mul_sum]
        refine Finset.sum_le_sum fun s h => ?_
        rw [mul_left_comm _ (μ.w s), mul_left_comm ((2:ℝ)^j) (μ.w s)]
        exact mul_le_mul_of_nonneg_left (ih k _) (μ.pos s h)
      have hh := ih (k+1) x
      rw [Nat.choose_succ_succ, Nat.cast_add, Function.iterate_succ_apply' (P μ)]
      rw [Function.iterate_succ_apply' (P μ)] at hh
      linarith only [hs,hh]

omit [DecidableEq G] in
theorem delazy_middle (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) (j : ℕ) (x : G) :
    ((P μ)^[j] f) x ≤ ((2*j+1:ℕ):ℝ) * ((Q μ)^[2*j] f) x := by
  have hP (i : ℕ) (x : G) : 0 ≤ ((P μ)^[i] f) x := by
    induction i generalizing x with
    | zero => exact hf x
    | succ i ih =>
      rw [Function.iterate_succ_apply', P]
      exact Finset.sum_nonneg fun s hs => mul_nonneg (μ.pos s hs) (ih _)
  have hc : (4:ℝ)^j ≤ ((2*j+1:ℕ):ℝ) * (Nat.choose (2*j) j:ℝ) := by
    exact_mod_cast Nat.four_pow_le_two_mul_add_one_mul_centralBinom j
  have hd := delazy μ f hf (2*j) j x
  rw [pow_mul, show (2:ℝ) ^ 2 = 4 by norm_num] at hd
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4^j by positivity)
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (hP j x)
    _ = _ := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (2*j+1))
    _ = _ := mul_left_comm _ _ _

theorem lazy_translate (j : ℕ) (y x : G) :
    ((Q μ)^[j] (spike y)) x = lazyHeat μ j (x * y⁻¹) := by
  induction j generalizing x with
  | zero =>
    simp [lazyHeat, spike, eq_mul_inv_iff_mul_eq]
  | succ j ih =>
    rw [Function.iterate_succ_apply', lazyHeat, Function.iterate_succ_apply', Q, Q, ih]
    congr 2
    exact Finset.sum_congr rfl fun s _ => by rw [ih, mul_assoc]; rfl

theorem atomic_bound (j : ℕ) (x y : G) :
    kernel μ j x y ≤ ((2*j+1:ℕ):ℝ) * Real.sqrt (energy μ (2*j)) := by
  have hk : kernel μ j x y = ((P μ)^[j] (spike y)) x := by
    unfold kernel
    apply congrArg (fun f => ((P μ)^[j] f) x)
    funext z
    by_cases h : y = z <;> simp [spike,h]
  rw [hk]
  refine (delazy_middle μ _ (fun x => show 0 ≤ spike y x by
    rw [spike]; split <;> norm_num) j x).trans ?_
  rw [lazy_translate]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Real.le_sqrt_of_sq_le
  have h := (lazy_sq μ (2*j)).sum_le_tsum {x * y⁻¹} (fun _ _ => sq_nonneg _)
  rw [Finset.sum_singleton] at h
  exact h

theorem atomic_summable (hw : ∀ s ∈ μ.S, 0 < μ.w s) (hg : FastGrowth μ.S)
    {q : ℝ} (hq : 0 < q) :
    Summable fun i : ℕ => (((2*i+1:ℕ):ℝ) * Real.sqrt (energy μ (2*i)))^q := by
  let t := q / (4 * (q+1))
  let s := t+t
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by dsimp [t]; rw [div_le_iff₀ (by positivity)]; linarith
  have hs : Summable fun i => energy μ i ^ s := energy_summable μ hw hg ht ht1
  have hs0 : 0 < s := add_pos ht ht
  have hs1 : s*q+s = 1/2*q := by
    have hh : t * (4*(q+1)) = q := div_mul_cancel₀ _ (by positivity)
    dsimp [s]
    linarith only [hh]
  let C := ∑' i, energy μ i ^ s
  have hc : 0 ≤ C := tsum_nonneg fun _ => Real.rpow_nonneg (energy_nonneg _ _) _
  have hs' : Summable fun i : ℕ => energy μ (2*i) ^ s := by
    exact hs.comp_injective (i := fun n => 2*n) (fun _ _ h => by dsimp at h; omega)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (hs'.mul_left (C ^ q))
  have hl : ((2*n+1 : ℕ) : ℝ) * (energy μ (2*n) ^ s) ≤ C := by
    refine le_trans ?_ (hs.sum_le_tsum (range (2*n+1))
      (fun i _ => Real.rpow_nonneg (energy_nonneg μ i) s))
    have h : ∑ _j ∈ range (2*n+1), energy μ (2*n) ^ s ≤
        ∑ j ∈ range (2*n+1), energy μ j ^ s := by
      refine Finset.sum_le_sum fun j hj => Real.rpow_le_rpow (energy_nonneg _ _)
        (energy_antitone μ (Nat.lt_succ_iff.mp (mem_range.mp hj))) hs0.le
    simpa only [Finset.sum_const, card_range, nsmul_eq_mul] using h
  have hu := energy_nonneg μ (2*n)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
    (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hu _)) hl hq.le) (Real.rpow_nonneg hu s))
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
    Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hu _), ← Real.rpow_mul hu,
    ← Real.rpow_mul hu, mul_assoc, ← Real.rpow_add' hu (show s*q+s ≠ 0 by positivity), hs1]

/-- Harmonic replacement for all finite exponents r>p≥1 on superpolynomial
groups, for a finite step distribution. Neither symmetry nor aperiodicity is needed. -/
theorem harmonic_replacement_of_growth (hw : ∀ s ∈ μ.S, 0 < μ.w s)
    (hg : FastGrowth μ.S) {p r : ℝ≥0∞}
    (hp : 1 ≤ p.toReal) (hr : p.toReal < r.toReal)
    {b : G → G → ℝ} (hb : RegularCocycle b) (hm : ∀ g, Memℓp (b g) p)
    (hn : ¬ AlmostInner p b) :
    ∃ v : G → ℝ, Memℓp v r ∧ RegularCocycle (center b v) ∧ Harmonic μ (center b v) ∧
      (∀ g, Memℓp (center b v g) r) ∧ ∃ g x, center b v g x ≠ 0 := by
  have hq : 0 < 1 / p.toReal - 1 / r.toReal :=
    sub_pos.mpr (one_div_lt_one_div_of_lt (by linarith) hr)
  exact harmonic_replacement μ hp hr (fun i => mul_nonneg (Nat.cast_nonneg (2*i+1))
    (Real.sqrt_nonneg (energy μ (2*i)))) (atomic_bound μ)
    (atomic_summable μ hw hg hq) hb hm hn

end GroupBetti.MW.HeatTransfer
