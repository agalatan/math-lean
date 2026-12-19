-- group-betti/GroupBetti/OrderExponent.lean
import GroupBetti.Statement.Groups
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Pathwise order exponents and bounded-exponent kernels -/
noncomputable section
namespace GroupBetti.MW.Order
open Filter Real
open scoped ENNReal Classical Topology

variable {G H : Type*} [Group G] [Group H]

/-- Infinite order contributes +∞, irrespective of how orderOf encodes it. -/
def orderExponent (n : ℕ) (g : G) : ℝ≥0∞ :=
  if IsOfFinOrder g then ENNReal.ofReal (log (orderOf g) / n) else ∞

private theorem compare_exponents (φ : G →* H) {m : ℕ} (hm : 0 < m)
    (hk : ∀ g, φ g = 1 → g ^ m = 1) (n : ℕ) (g : G) :
    orderExponent n (φ g) ≤ orderExponent n g ∧
    orderExponent n g ≤ orderExponent n (φ g) + ENNReal.ofReal (log m / n) := by
  have hd := orderOf_map_dvd φ g
  by_cases h : IsOfFinOrder (φ g)
  · have hy := h.orderOf_pos
    have hpow : g ^ (orderOf (φ g) * m) = 1 := by
      rw [pow_mul]
      exact hk _ (by rw [map_pow, pow_orderOf_eq_one])
    have hg := isOfFinOrder_iff_pow_eq_one.mpr ⟨_, mul_pos hy hm, hpow⟩
    have hx := hg.orderOf_pos
    simp only [orderExponent, h, hg, ↓reduceIte]
    constructor
    · exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
        (log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_of_dvd hx hd))) (by positivity))
    have hu : (orderOf g : ℝ) ≤ ↑(orderOf (φ g) * m) :=
      Nat.cast_le.mpr (orderOf_le_of_pow_eq_one (mul_pos hy hm) hpow)
    rw [Nat.cast_mul] at hu
    have hl := log_le_log (by positivity) hu
    rw [log_mul (by positivity) (by positivity)] at hl
    apply le_trans _ ENNReal.ofReal_add_le
    rw [← add_div]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hl (by positivity))
  · have hg : ¬IsOfFinOrder g := fun ht =>
      h (orderOf_pos_iff.mp (Nat.pos_of_dvd_of_pos hd ht.orderOf_pos))
    simp [orderExponent, h, hg]

/-- For any sequence, a homomorphism with kernel of exponent dividing m
preserves both exponential order rates, even if some orders are infinite. -/
theorem rates_of_bounded_kernel (φ : G →* H) {m : ℕ} (hm : 0 < m)
    (hk : ∀ g, φ g = 1 → g ^ m = 1) (x : ℕ → G) :
    liminf (fun n => orderExponent n (x n)) atTop =
      liminf (fun n => orderExponent n (φ (x n))) atTop ∧
    limsup (fun n => orderExponent n (x n)) atTop =
      limsup (fun n => orderExponent n (φ (x n))) atTop := by
  let a := fun n => orderExponent n (x n)
  let b := fun n => orderExponent n (φ (x n))
  let e := fun n : ℕ => ENNReal.ofReal (log m / n)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat (log m))
  have hl : b ≤ᶠ[atTop] a := .of_forall fun n => (compare_exponents φ hm hk n (x n)).1
  have hu : a ≤ᶠ[atTop] b + e := .of_forall fun n => (compare_exponents φ hm hk n (x n)).2
  exact ⟨le_antisymm ((liminf_le_liminf hu).trans_eq
    (ENNReal.liminf_add_of_right_tendsto_zero he b)) (liminf_le_liminf hl),
    le_antisymm ((limsup_le_limsup hu).trans_eq
    (ENNReal.limsup_add_of_right_tendsto_zero he b)) (limsup_le_limsup hl)⟩

/-- Finite FC-centre suffices. No law or coupling of the sequence is needed. -/
theorem rates_mod_fc (hf : (FC.centre G : Set G).Finite) (x : ℕ → G) :
    liminf (fun n => orderExponent n (x n)) atTop =
      liminf (fun n => orderExponent n (FC.proj G (x n))) atTop ∧
    limsup (fun n => orderExponent n (x n)) atTop =
      limsup (fun n => orderExponent n (FC.proj G (x n))) atTop := by
  have : Finite (FC.centre G) := hf.to_subtype
  apply rates_of_bounded_kernel (FC.proj G) (m := Nat.card (FC.centre G)) Nat.card_pos
  intro g hg
  exact orderOf_dvd_iff_pow_eq_one.mp
    ((FC.centre G).orderOf_dvd_natCard ((QuotientGroup.eq_one_iff _).mp hg))

end GroupBetti.MW.Order
