-- group-betti/GroupBetti/Hilbert/RectangleAverage.lean
import GroupBetti.Hilbert.Heat

/-! # Walk collision decay and two-variable cyclic rectangle averaging

Under vertex expansion, the `n`-step uniform walk on `S` has exponentially
decaying collision probability `∑_y p_n(y)² ≤ ρⁿ` while keeping zero mean on
every `S`-harmonic cocycle and at most linear cocycle-norm growth. Pairing two
independent walk samples through the shifted cyclic identity for `b(a u) - b(v)`
bounds `|⟪b a, ξ⟫|` by row and column operator averages. -/

noncomputable section

namespace GroupBetti.Hilbert
open Finset Filter
open scoped Pointwise RealInnerProductSpace

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {π : Rep G E} {b : G → E}

/-- Shifted cyclic identity for differences `b u - b v` when `(u * v⁻¹)^m = 1`. -/
theorem split_sum (hb : Cocycle π b) (u v : G) {m : ℕ} (hm : (u * v⁻¹) ^ m = 1) :
    (∑ i ∈ range m, π ((u * v⁻¹) ^ i) (b u - b v)) = 0 := by
  let g := u * v⁻¹
  have huv : b u = b g + π g (b v) := by
    rw [← hb, show g * v = u by simp [g]]
  have aux (n : ℕ) :
      (∑ i ∈ range n, π (g ^ i) (b u - b v)) = b (g ^ n) + π (g ^ n) (b v) - b v := by
    induction n with
    | zero => simp [cocycle_one hb]
    | succ n ih =>
      rw [sum_range_succ, ih, pow_succ, hb, rep_mul, huv, map_sub, map_add]
      abel
  change (∑ i ∈ range m, π (g ^ i) (b u - b v)) = 0
  change g ^ m = 1 at hm
  rw [aux, hm, cocycle_one hb]
  simp

section WalkSamples
variable [DecidableEq G] {S : Finset G}

private def deltaOne (y : G) : ℝ := if y = 1 then 1 else 0

private theorem walk_support (S : Finset G) (n : ℕ) :
    Function.support ((averageStep S)^[n] (deltaOne (G := G))) ⊆ ↑(S ^ n) := by
  induction n with
  | zero => simp [Function.support, deltaOne]
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    intro y hy
    by_contra hn
    have hz (s : G) (hs : s ∈ S) : ((averageStep S)^[n] deltaOne) (s⁻¹ * y) = 0 := by
      by_contra h
      have hh := Finset.mul_mem_mul hs (Finset.mem_coe.mp (ih h))
      exact hn (Finset.mem_coe.mpr (by simpa only [mul_inv_cancel_left] using hh))
    exact hy (by rw [averageStep, Finset.sum_eq_zero hz, zero_div])

private theorem walk_expectation_succ (S : Finset G) (n : ℕ)
    {V : Type*} [AddCommMonoid V] [Module ℝ V] (f : G → V) :
    (∑ y ∈ S ^ (n + 1), ((averageStep S)^[n + 1] deltaOne) y • f y) =
      (S.card : ℝ)⁻¹ • ∑ s ∈ S, ∑ z ∈ S ^ n, ((averageStep S)^[n] deltaOne) z • f (s * z) := by
  rw [Function.iterate_succ_apply', pow_succ']
  simp only [averageStep, div_eq_inv_mul, mul_smul, Finset.sum_smul]
  rw [← Finset.smul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hi : (S ^ n).image (fun x ↦ s * x) ⊆ S * S ^ n :=
    Finset.image_subset_iff.mpr fun _ hz ↦ Finset.mul_mem_mul hs hz
  rw [← Finset.sum_subset hi, Finset.sum_image (mul_right_injective s).injOn]
  · simp
  · intro y _ hnot
    have hz : ((averageStep S)^[n] deltaOne) (s⁻¹ * y) = 0 := by
      by_contra hn
      exact hnot (Finset.mem_image.mpr
        ⟨_, Finset.mem_coe.mp (walk_support S n hn), mul_inv_cancel_left s y⟩)
    rw [hz, zero_smul]

private theorem walk_total (hS : S.Nonempty) (n : ℕ) :
    (∑ y ∈ S ^ n, ((averageStep S)^[n] deltaOne) y) = 1 := by
  induction n with
  | zero => simp [deltaOne]
  | succ n ih =>
    have h : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
    simpa [smul_eq_mul, ih, h.ne'] using walk_expectation_succ S n fun _ ↦ (1 : ℝ)

private theorem walk_nonnegative (S : Finset G) (n : ℕ) (g : G) :
    0 ≤ ((averageStep S)^[n] deltaOne) g := by
  induction n generalizing g with
  | zero =>
    simp only [Function.iterate_zero_apply, deltaOne]
    split <;> simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', averageStep]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ ih _) (Nat.cast_nonneg _)

private theorem walk_mean (hb : Cocycle π b) (hS : S.Nonempty) (hmean : ∑ s ∈ S, b s = 0)
    (n : ℕ) : (∑ y ∈ S ^ n, ((averageStep S)^[n] deltaOne) y • b y) = 0 := by
  induction n with
  | zero => simp [deltaOne, ite_smul, cocycle_one hb]
  | succ n ih =>
    rw [walk_expectation_succ]
    have hs (s : G) :
        (∑ z ∈ S ^ n, ((averageStep S)^[n] deltaOne) z • b (s * z)) = b s := by
      simp only [hb s, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, walk_total hS,
        one_smul, ← LinearIsometryEquiv.map_smul, ← map_sum, ih, map_zero, add_zero]
    simp only [hs, hmean, smul_zero]

/-- Exponential collision decay for the `S`-random walk under vertex expansion. -/
theorem heat_decay (h1 : (1 : G) ∈ S) (he : Expands S) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ n : ℕ,
      (∑ y ∈ S ^ n, (((averageStep S)^[n] deltaOne) y) ^ 2) ≤ ρ ^ n := by
  obtain ⟨ε, hε, he⟩ := he
  let δ := ε / 2
  have hd : 0 < δ := by dsimp [δ]; positivity
  have he' : ∀ A : Finset G, (1 + 2 * δ) * (A.card : ℝ) ≤ ((S * A).card : ℝ) := by
    rwa [show 1 + 2 * δ = 1 + ε by dsimp [δ]; ring]
  let ρ := max 0 (1 - δ ^ 2 / ((1 + δ) * (S.card : ℝ)))
  have hs : S.Nonempty := ⟨1, h1⟩
  have hc : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hs
  have hr : 0 ≤ ρ := le_max_left _ _
  have hr' : ρ < 1 := max_lt zero_lt_one (sub_lt_self 1 (by positivity))
  refine ⟨ρ, hr, hr', fun n ↦ ?_⟩
  induction n with
  | zero => simp [deltaOne]
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', pow_succ' ρ n]
    refine (energy_step hs hd he' _ (walk_support S n)).trans ?_
    exact mul_le_mul (le_max_right _ _) ih (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hr

/-- Centered finite probability samples with exponentially small collision mass
and linear cocycle-norm growth. -/
theorem diffuse_of_heat (hb : Cocycle π b) (h1 : (1 : G) ∈ S)
    (hmean : ∑ s ∈ S, b s = 0) {ρ : ℝ}
    (hd : ∀ n : ℕ, (∑ y ∈ S ^ n, (((averageStep S)^[n] deltaOne) y) ^ 2) ≤ ρ ^ n) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ n : ℕ, ∃ (A : Finset G) (p : G → ℝ),
      (∀ g ∈ A, 0 ≤ p g) ∧ (∑ g ∈ A, p g) = 1 ∧ (∑ g ∈ A, p g ^ 2) ≤ ρ ^ n ∧
      (∑ g ∈ A, p g • b g) = 0 ∧ (∀ g ∈ A, ‖b g‖ ≤ (n : ℝ) * L) := by
  have hS : S.Nonempty := ⟨1, h1⟩
  obtain ⟨s, _, hs⟩ := S.exists_max_image (fun x ↦ ‖b x‖) hS
  exact ⟨‖b s‖, norm_nonneg _, fun n ↦ ⟨S ^ n, (averageStep S)^[n] deltaOne,
    fun g _ ↦ walk_nonnegative S n g, walk_total hS n, hd n,
    walk_mean hb hS hmean n, norm_le_length hb hs n⟩⟩

end WalkSamples

section Rectangle
variable {A : Finset G} {p : G → ℝ}

omit [Group G] in
private theorem avg_bound (hp : ∀ g ∈ A, 0 ≤ p g) (ht : ∑ g ∈ A, p g = 1)
    (f : G → E) (z : G → G → E) {B D : ℝ}
    (hf : ∀ u ∈ A, ‖f u‖ ≤ B)
    (hz : ∀ u ∈ A, ‖∑ v ∈ A, p v • z u v‖ ≤ D) :
    |∑ u ∈ A, ∑ v ∈ A, p u * p v * ⟪f u, z u v⟫| ≤ B * D := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ u ∈ A, p u * (B * D) := by
      refine sum_le_sum fun u hu ↦ ?_
      simp_rw [mul_assoc, ← mul_sum, ← real_inner_smul_right, ← inner_sum]
      rw [abs_mul, abs_of_nonneg (hp u hu)]
      exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hf u hu) (hz u hu) (norm_nonneg _)
          ((norm_nonneg _).trans (hf u hu)))) (hp u hu)
    _ = _ := by rw [← sum_mul, ht, one_mul]

private def term (A : Finset G) (p : G → ℝ) (b : G → E) (a : G) (z : G → G → E) : ℝ :=
  ∑ u ∈ A, ∑ v ∈ A, p u * p v * ⟪b (a * u) - b v, z u v⟫

private theorem term_bound (hb : Cocycle π b) (hp : ∀ g ∈ A, 0 ≤ p g)
    (ht : ∑ g ∈ A, p g = 1) (a : G) (z : G → G → E) {L D : ℝ}
    (hL : ∀ u ∈ A, ‖b u‖ ≤ L)
    (hrow : ∀ u ∈ A, ‖∑ v ∈ A, p v • z u v‖ ≤ D)
    (hcol : ∀ v ∈ A, ‖∑ u ∈ A, p u • z u v‖ ≤ D) :
    |term A p b a z| ≤ (‖b a‖ + 2 * L) * D := by
  have up : ∀ u ∈ A, ‖b (a * u)‖ ≤ ‖b a‖ + L := by
    intro u hu
    rw [hb]
    apply (norm_add_le _ _).trans
    rw [LinearIsometryEquiv.norm_map]
    exact add_le_add le_rfl (hL u hu)
  have col := avg_bound hp ht b (fun v u ↦ z u v) hL hcol
  rw [sum_comm] at col
  conv at col =>
    lhs; arg 1; arg 2; ext u; arg 2; ext v; lhs; rw [mul_comm]
  unfold term
  simp only [inner_sub_left, mul_sub, sum_sub_distrib]
  refine (abs_sub _ _).trans ((add_le_add (avg_bound hp ht _ _ up hrow) col).trans ?_)
  exact le_of_eq (by ring)

private theorem term_const (hb : Cocycle π b) (ht : ∑ g ∈ A, p g = 1)
    (hz : ∑ g ∈ A, p g • b g = 0) (a : G) (ξ : E) :
    term A p b a (fun _ _ ↦ ξ) = ⟪b a, ξ⟫ := by
  have hb' : (∑ u ∈ A, p u • b (a * u)) = b a := by
    simp_rw [hb a, smul_add, sum_add_distrib, ← sum_smul, ht, one_smul,
      ← map_smul, ← map_sum, hz, map_zero, add_zero]
  have hv : (∑ u ∈ A, p u * ⟪b u, ξ⟫) = 0 := by
    rw [show (∑ u ∈ A, p u * ⟪b u, ξ⟫) = ⟪∑ u ∈ A, p u • b u, ξ⟫ by
      simp only [sum_inner, real_inner_smul_left], hz, inner_zero_left]
  unfold term
  simp_rw [inner_sub_left, mul_assoc, mul_sub, sum_sub_distrib,
    ← mul_sum, ← sum_mul, hv, ht, one_mul]
  simp only [sub_zero, ← real_inner_smul_left, ← sum_inner, hb']

/-- Two-variable averaging bound for `|⟪b a, ξ⟫|` under exponent `m`. -/
theorem rectangle_bound (hb : Cocycle π b) (hp : ∀ g ∈ A, 0 ≤ p g)
    (ht : ∑ g ∈ A, p g = 1) (hz : ∑ g ∈ A, p g • b g = 0)
    (a : G) (ξ : E) {L D : ℝ} (hL : ∀ u ∈ A, ‖b u‖ ≤ L)
    (hL0 : 0 ≤ L) (hD : 0 ≤ D) {m : ℕ} (hm : 0 < m)
    (hexp : ∀ w : G, w ^ m = 1)
    (hrow : ∀ i, 0 < i → i < m → ∀ u ∈ A,
      ‖∑ v ∈ A, p v • π (((a * u * v⁻¹) ^ i)⁻¹) ξ‖ ≤ D)
    (hcol : ∀ i, 0 < i → i < m → ∀ v ∈ A,
      ‖∑ u ∈ A, p u • π (((a * u * v⁻¹) ^ i)⁻¹) ξ‖ ≤ D) :
    |⟪b a, ξ⟫| ≤ (m : ℝ) * ((‖b a‖ + 2 * L) * D) := by
  let z := fun (i : ℕ) (u v : G) ↦ π (((a * u * v⁻¹) ^ i)⁻¹) ξ
  let T := fun i ↦ term A p b a (z i)
  have he : T 0 = ⟪b a, ξ⟫ := by
    have eq : z 0 = fun _ _ ↦ ξ := by funext u v; simp [z]; rfl
    exact (congrArg (term A p b a) eq).trans (term_const hb ht hz a ξ)
  have hs : ∑ i ∈ range m, T i = 0 := by
    unfold T term
    rw [sum_comm]
    apply sum_eq_zero
    intro u _
    rw [sum_comm]
    apply sum_eq_zero
    intro v _
    rw [← mul_sum]
    have hsum : (∑ i ∈ range m, ⟪b (a * u) - b v, z i u v⟫) = 0 := by
      have hterm (i : ℕ) :
          ⟪b (a * u) - b v, z i u v⟫ = ⟪π ((a * u * v⁻¹) ^ i) (b (a * u) - b v), ξ⟫ := by
        dsimp only [z]
        rw [← (π ((a * u * v⁻¹) ^ i)).inner_map_map _ _, ← rep_mul, mul_inv_cancel]
        simp
      simp_rw [hterm, ← sum_inner, split_sum hb (a * u) v (hexp _), inner_zero_left]
    rw [hsum, mul_zero]
  have h0 := sum_erase_add (range m) T (mem_range.mpr hm)
  rw [hs, he] at h0
  rw [← neg_eq_of_add_eq_zero_right h0, abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ (range m).erase 0, (‖b a‖ + 2 * L) * D := by
      refine sum_le_sum fun i hi ↦ ?_
      obtain ⟨hne, hi'⟩ := mem_erase.mp hi
      have hpos := Nat.pos_of_ne_zero hne
      exact term_bound hb hp ht a (z i) hL (hrow i hpos (mem_range.mp hi'))
        (hcol i hpos (mem_range.mp hi'))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (card_le_card (erase_subset 0 (range m))).trans_eq (card_range m)

/-- Linear-times-geometric sequence squeeze to zero. -/
theorem squeeze_geometric {x B L C t : ℝ} (m : ℕ)
    (ht : 0 ≤ t) (ht' : t < 1)
    (h : ∀ n : ℕ, |x| ≤ (m : ℝ) * ((B + 2 * ((n : ℝ) * L)) * (C * t ^ n))) :
    x = 0 := by
  have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one ht ht'
  have h2 := tendsto_pow_const_mul_const_pow_of_lt_one 1 ht ht'
  have lim : Tendsto (fun n : ℕ ↦ (m : ℝ) * ((B + 2 * ((n : ℝ) * L)) * (C * t ^ n)))
      atTop (nhds 0) := by
    have q := (h1.const_mul ((m : ℝ) * B * C)).add (h2.const_mul ((m : ℝ) * 2 * L * C))
    simp only [pow_one, mul_zero, add_zero] at q
    exact q.congr' (Eventually.of_forall fun _ ↦ by ring)
  exact abs_nonpos_iff.mp (ge_of_tendsto lim (Eventually.of_forall h))

end Rectangle

end GroupBetti.Hilbert
