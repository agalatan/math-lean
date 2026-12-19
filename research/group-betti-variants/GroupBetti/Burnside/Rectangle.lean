-- group-betti/GroupBetti/Burnside/Rectangle.lean
import GroupBetti.Burnside.Cyclic

/-! # Averaging a cyclic identity in two variables -/

noncomputable section

/-! Conditional averaging of a cyclic identity, with variable period. -/

namespace GroupBetti.Burnside
open Finset Filter
open scoped RealInnerProductSpace
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {π : Rep G E} {b : G → E} {A : Finset G} {p : G → ℝ}

def mask (π : Rep G E) (ξ : E) (r : G → ℕ) (i : ℕ) (w : G) : E :=
  if i < r w then π ((w ^ i)⁻¹) ξ else 0

lemma mask_sum (ξ : E) (r : G → ℕ) (w : G) (v : E) {m : ℕ} (hm : r w ≤ m)
    (hid : ∑ i ∈ range (r w), π (w^i) v = 0) :
    ∑ i ∈ range m, ⟪v, mask π ξ r i w⟫ = 0 := by
  rw [← sum_subset (range_mono hm) (by
    intro i _ hi
    simp [mask, show ¬i < r w by simpa using hi])]
  have hh : ⟪∑ i ∈ range (r w), π (w^i) v, ξ⟫ = 0 := by rw [hid, inner_zero_left]
  rw [sum_inner] at hh
  refine Eq.trans (sum_congr rfl ?_) hh
  intro i hi
  rw [mask, ite_eq_left (mem_range.mp hi), ← (π (w^i)).inner_map_map v, ← rep_mul, mul_inv_cancel]
  simp

omit [Group G] in
private lemma avg_bound (hp : ∀ g ∈ A, 0 ≤ p g) (ht : ∑ g ∈ A, p g = 1)
    (f : G → E) (z : G → G → E) {B D : ℝ}
    (hf : ∀ u ∈ A, ‖f u‖ ≤ B) (_hD : 0 ≤ D)
    (hz : ∀ u ∈ A, ‖∑ v ∈ A, p v • z u v‖ ≤ D) :
    |∑ u ∈ A, ∑ v ∈ A, p u * p v * ⟪f u, z u v⟫| ≤ B * D := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ u ∈ A, p u * (B * D) := by
      refine sum_le_sum fun u hu => ?_
      simp_rw [mul_assoc, ← mul_sum, ← real_inner_smul_right, ← inner_sum]
      rw [abs_mul, abs_of_nonneg (hp u hu)]
      exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hf u hu) (hz u hu) (norm_nonneg _) ((norm_nonneg _).trans (hf u hu)))) (hp u hu)
    _ = _ := by rw [← sum_mul, ht, one_mul]

def term (A : Finset G) (p : G → ℝ) (b : G → E) (a : G) (z : G → G → E) : ℝ :=
  ∑ u ∈ A, ∑ v ∈ A, p u * p v * ⟪b (a*u) - b v, z u v⟫

lemma term_bound (hb : Cocycle π b) (hp : ∀ g ∈ A, 0 ≤ p g)
    (ht : ∑ g ∈ A, p g = 1) (a : G) (z : G → G → E) {L D : ℝ}
    (hL : ∀ u ∈ A, ‖b u‖ ≤ L) (hD : 0 ≤ D)
    (hrow : ∀ u ∈ A, ‖∑ v ∈ A, p v • z u v‖ ≤ D)
    (hcol : ∀ v ∈ A, ‖∑ u ∈ A, p u • z u v‖ ≤ D) :
    |term A p b a z| ≤ (‖b a‖ + 2 * L) * D := by
  have up : ∀ u ∈ A, ‖b (a*u)‖ ≤ ‖b a‖ + L := by
    intro u hu
    rw [hb]
    apply (norm_add_le _ _).trans
    rw [LinearIsometryEquiv.norm_map]
    exact add_le_add le_rfl (hL u hu)
  have col := avg_bound hp ht b (fun v u => z u v) hL hD hcol
  rw [sum_comm] at col
  conv at col =>
    lhs; arg 1; arg 2; ext u; arg 2; ext v; lhs; rw [mul_comm]
  unfold term
  simp only [inner_sub_left, mul_sub, sum_sub_distrib]
  refine (abs_sub _ _).trans ((add_le_add (avg_bound hp ht _ _ up hD hrow) col).trans ?_)
  exact le_of_eq (by ring)

lemma term_const (hb : Cocycle π b) (ht : ∑ g ∈ A, p g = 1)
    (hz : ∑ g ∈ A, p g • b g = 0) (a : G) (ξ : E) :
    term A p b a (fun _ _ => ξ) = ⟪b a, ξ⟫ := by
  have hb' : (∑ u ∈ A, p u • b (a*u)) = b a := by
    simp_rw [hb a, smul_add, sum_add_distrib, ← sum_smul, ht, one_smul,
      ← map_smul, ← map_sum, hz, map_zero, add_zero]
  have hv : (∑ u ∈ A, p u * ⟪b u, ξ⟫) = 0 := by
    rw [show (∑ u ∈ A, p u * ⟪b u, ξ⟫) = ⟪∑ u ∈ A, p u • b u, ξ⟫ by
      simp only [sum_inner, real_inner_smul_left], hz, inner_zero_left]
  unfold term
  simp_rw [inner_sub_left, mul_assoc, mul_sub, sum_sub_distrib,
    ← mul_sum, ← sum_mul, hv, ht, one_mul]
  simp only [sub_zero, ← real_inner_smul_left, ← sum_inner, hb']

/-- Each marginal can be averaged against the independent variable. -/
theorem rectangle_bound (hb : Cocycle π b) (hp : ∀ g ∈ A, 0 ≤ p g)
    (ht : ∑ g ∈ A, p g = 1) (hz : ∑ g ∈ A, p g • b g = 0)
    (a : G) (ξ : E) {L D : ℝ} (hL : ∀ u ∈ A, ‖b u‖ ≤ L)
    (hL0 : 0 ≤ L) (hD : 0 ≤ D) {m : ℕ} (hm : 0 < m)
    (r : G → ℕ) (hr : ∀ w, 0 < r w) (hle : ∀ w, r w ≤ m)
    (hid : ∀ x y, ∑ i ∈ range (r (x*y⁻¹)), π ((x*y⁻¹)^i) (b x - b y) = 0)
    (hrow : ∀ i, 0 < i → i < m → ∀ u ∈ A,
      ‖∑ v ∈ A, p v • mask π ξ r i (a*u*v⁻¹)‖ ≤ D)
    (hcol : ∀ i, 0 < i → i < m → ∀ v ∈ A,
      ‖∑ u ∈ A, p u • mask π ξ r i (a*u*v⁻¹)‖ ≤ D) :
    |⟪b a, ξ⟫| ≤ (m : ℝ) * ((‖b a‖ + 2 * L) * D) := by
  let z := fun i u v => mask π ξ r i (a*u*v⁻¹)
  let T := fun i => term A p b a (z i)
  have he : T 0 = ⟪b a, ξ⟫ := by
    have eq : z 0 = fun _ _ => ξ := by funext u v; simp [z, mask, hr]; rfl
    exact (congrArg (term A p b a) eq).trans (term_const hb ht hz a ξ)
  have hs : ∑ i ∈ range m, T i = 0 := by
    unfold T term
    rw [sum_comm]
    apply sum_eq_zero
    intro u _
    rw [sum_comm]
    apply sum_eq_zero
    intro v _
    rw [← mul_sum, mask_sum ξ r _ _ (hle _) (hid (a*u) v), mul_zero]
  have h0 := sum_erase_add (range m) T (mem_range.mpr hm)
  rw [hs, he] at h0
  rw [← neg_eq_of_add_eq_zero_right h0, abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ (range m).erase 0, (‖b a‖ + 2 * L) * D := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hne,hi'⟩ := mem_erase.mp hi
      have hpos := Nat.pos_of_ne_zero hne
      exact term_bound hb hp ht a (z i) hL hD (hrow i hpos (mem_range.mp hi'))
        (hcol i hpos (mem_range.mp hi'))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (card_le_card (erase_subset 0 (range m))).trans_eq (card_range m)

theorem squeeze_geometric {x B L C t : ℝ} (m : ℕ)
    (ht : 0 ≤ t) (ht' : t < 1)
    (h : ∀ n : ℕ, |x| ≤ (m : ℝ) * ((B + 2 * ((n:ℝ) * L)) * (C * t^n))) :
    x = 0 := by
  have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one ht ht'
  have h2 := tendsto_pow_const_mul_const_pow_of_lt_one 1 ht ht'
  have lim : Tendsto (fun n : ℕ => (m:ℝ) * ((B + 2 * ((n:ℝ) * L)) * (C * t^n)))
      atTop (nhds 0) := by
    have q := (h1.const_mul ((m:ℝ)*B*C)).add (h2.const_mul ((m:ℝ)*2*L*C))
    simp only [pow_one, mul_zero, add_zero] at q
    exact q.congr' (Eventually.of_forall (fun n => by ring))
  exact abs_nonpos_iff.mp (ge_of_tendsto lim (Eventually.of_forall h))
end GroupBetti.Burnside

end
