-- group-betti/GroupBetti/Hilbert/GoldenExample.lean
import GroupBetti.Hilbert.MixingDichotomy
import GroupBetti.Hilbert.Regular
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

/-! # Cofinite attainment of the exponent-five bound

The regular representation attains `(5 + √5) C² / 4` on every infinite group
containing an element of order five, with the sublevel set cofinite. Taking the
countable direct sum of cyclic groups of order five gives a concrete group of
exponent five realizing equality.
-/

noncomputable section

namespace GroupBetti.Hilbert
open Filter
open scoped ENNReal lp RealInnerProductSpace
variable {G : Type*} [Group G]

private def atom [DecidableEq G] (g : G) : ℓ²(G, ℝ) := lp.single 2 g 1

private lemma translate_atom [DecidableEq G] (h g : G) :
    regular G h (atom g) = atom (h * g) := by
  apply lp.ext
  funext i
  rw [regular_apply]
  by_cases hi : i = h * g
  · rw [hi, inv_mul_cancel_left]
    simp [atom]
  · have hn : h⁻¹ * i ≠ g := fun t => hi (inv_mul_eq_iff_eq_mul.mp t)
    simp only [atom, lp.single_apply_ne _ _ _ hn, lp.single_apply_ne _ _ _ hi]

private lemma off_support [DecidableEq G] (g : G) (q : ℝ) :
    let v := atom (1 : G) - q • atom g + q • atom (g ^ 2) - atom (g ^ 3)
    ∀ᶠ h : G in cofinite, ⟪regular G h v, v⟫ = 0 := by
  intro v
  have he : ∀ᶠ i : G in cofinite, v i = 0 := by
    filter_upwards [eventually_cofinite_ne 1, eventually_cofinite_ne g,
      eventually_cofinite_ne (g ^ 2), eventually_cofinite_ne (g ^ 3)] with i h₀ h₁ h₂ h₃
    change atom (1 : G) i - q * atom g i + q * atom (g ^ 2) i - atom (g ^ 3) i = 0
    simp [atom, Pi.single_eq_of_ne, h₀, h₁, h₂, h₃]
  have hf (i : G) : ∀ᶠ h : G in cofinite, ⟪regular G h v, atom i⟫ = 0 := by
    have hi : Function.Injective (fun h : G => h⁻¹ * i) := fun _ _ ht =>
      inv_injective (mul_right_cancel ht)
    filter_upwards [hi.tendsto_cofinite.eventually he] with h hh
    rw [atom, lp.inner_single_right, regular_apply, hh, inner_zero_left]
  filter_upwards [hf 1, hf g, hf (g ^ 2), hf (g ^ 3)] with h h₀ h₁ h₂ h₃
  change ⟪regular G h v, atom (1 : G) - q • atom g + q • atom (g ^ 2) - atom (g ^ 3)⟫ = 0
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right, h₀, h₁, h₂, h₃]
  ring

private lemma extremal_vector [DecidableEq G] {g : G} (hg : g ^ 5 = 1) (hne : g ≠ 1) :
    let q := (1 + Real.sqrt 5) / 2
    let v := atom (1 : G) - q • atom g + q • atom (g ^ 2) - atom (g ^ 3)
    v ≠ 0 ∧ v + q • (regular G g v) + regular G g (regular G g v) = 0 := by
  intro q v
  constructor
  · let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have hg' := orderOf_eq_prime hg hne
    have h₂ : (1 : G) ≠ g ^ 2 :=
      (pow_ne_one_of_lt_orderOf (by decide : 2 ≠ 0) (by rw [hg']; decide)).symm
    have h₃ : (1 : G) ≠ g ^ 3 :=
      (pow_ne_one_of_lt_orderOf (by decide : 3 ≠ 0) (by rw [hg']; decide)).symm
    have h : v 1 = 1 := by
      change atom (1 : G) 1 - q * atom g 1 + q * atom (g ^ 2) 1 - atom (g ^ 3) 1 = 1
      simp [atom, Pi.single_eq_of_ne, hne.symm, h₂, h₃]
    intro hv
    simp [hv] at h
  · have hq : q ^ 2 - q - 1 = 0 := by
      unfold q
      linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    have ht (i : ℕ) : regular G g (atom (g ^ i)) = atom (g ^ (i + 1)) := by
      rw [translate_atom, pow_succ']
    have hv : regular G g v = atom g - q • atom (g ^ 2) + q • atom (g ^ 3) - atom (g ^ 4) := by
      unfold v
      rw [map_sub, map_add, map_sub, map_smul, map_smul,
        ht 2, ht 3, translate_atom g g, translate_atom g 1, mul_one, pow_two]
    have hw : regular G g (regular G g v) =
        atom (g ^ 2) - q • atom (g ^ 3) + q • atom (g ^ 4) - atom (1 : G) := by
      rw [hv, map_sub, map_add, map_sub, map_smul, map_smul,
        ht 2, ht 3, ht 4, hg, translate_atom g g, pow_two]
    rw [hw, hv]
    unfold v
    calc
      _ = (q ^ 2 - q - 1) • (atom (g ^ 3) - atom (g ^ 2)) := by module
      _ = 0 := by rw [hq, zero_smul]

/-- Equality in the order-five uniform estimate, attained with a cofinite sublevel set. -/
theorem golden_sharp [Infinite G] {g : G} (hg : g ^ 5 = 1) (hne : g ≠ 1) :
    ∃ (b : G → ℓ²(G, ℝ)) (C : ℝ), 0 < C ∧ Mixing (regular G) ∧ Cocycle (regular G) b ∧
      (∀ᶠ h in cofinite, ‖b h‖ = C) ∧ {h | ‖b h‖ ≤ C}.Infinite ∧
      4 * ‖b g‖ ^ 2 = (5 + Real.sqrt 5) * C ^ 2 := by
  classical
  let q := (1 + Real.sqrt 5) / 2
  let v := atom (1 : G) - q • atom g + q • atom (g ^ 2) - atom (g ^ 3)
  let U := regular G g
  let b := fun h : G => v - regular G h v
  let C := Real.sqrt 2 * ‖v‖
  have hx : v ≠ 0 ∧ v + q • U v + U (U v) = 0 := extremal_vector hg hne
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hx.1
  have hC : 0 < C := by unfold C; positivity
  have hsq : C ^ 2 = 2 * ‖v‖ ^ 2 := by
    unfold C
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have he : ∀ᶠ h in cofinite, ‖b h‖ = C := by
    have hs : ∀ᶠ h in cofinite, ⟪regular G h v, v⟫ = 0 := off_support g q
    filter_upwards [hs] with h hh
    apply (sq_eq_sq₀ (norm_nonneg _) hC.le).mp
    unfold b
    rw [norm_sub_sq_real, real_inner_comm (regular G h v) v, hh, LinearIsometryEquiv.norm_map,
      hsq]
    ring
  refine ⟨b, C, hC, regular_mixing G, (coboundary (regular G) v).property, he, ?_, ?_⟩
  · exact Set.infinite_of_finite_compl (eventually_cofinite.mp (he.mono fun _ h => h.le))
  · have h : ⟪v + q • U v + U (U v), U v⟫ = 0 := by rw [hx.2, inner_zero_left]
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      LinearIsometryEquiv.norm_map, U.inner_map_map, real_inner_comm v (U v)] at h
    change 4 * ‖v - U v‖ ^ 2 = _
    rw [norm_sub_sq_real, LinearIsometryEquiv.norm_map, hsq]
    unfold q at h
    linarith only [h]

/-- The countable direct sum of cyclic groups of order five. -/
abbrev FiveSum := Multiplicative (ℕ →₀ ZMod 5)

private theorem fiveSum_pow (g : FiveSum) : g ^ 5 = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one]
  ext i
  rw [Finsupp.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Finsupp.zero_apply]

/-- An infinite group of exponent five realizing equality in `sharp_five`. -/
theorem golden_sharp_example :
    Countable FiveSum ∧ Infinite FiveSum ∧ (∀ g : FiveSum, g ^ 5 = 1) ∧
    ∃ (g : FiveSum) (b : FiveSum → ℓ²(FiveSum, ℝ)) (C : ℝ), 0 < C ∧
      Mixing (regular FiveSum) ∧ Cocycle (regular FiveSum) b ∧
      (∀ᶠ h in cofinite, ‖b h‖ = C) ∧ {h | ‖b h‖ ≤ C}.Infinite ∧
      4 * ‖b g‖ ^ 2 = (5 + Real.sqrt 5) * C ^ 2 := by
  let f : ℕ → FiveSum := fun n => Multiplicative.ofAdd (Finsupp.single n (1 : ZMod 5))
  have hi : Function.Injective f :=
    Multiplicative.ofAdd.injective.comp
      (Finsupp.single_left_injective (by decide : (1 : ZMod 5) ≠ 0))
  have : Infinite FiveSum := Infinite.of_injective f hi
  have hc : Countable FiveSum := Multiplicative.toAdd.injective.countable
  refine ⟨hc, this, fiveSum_pow, f 0, golden_sharp (fiveSum_pow (f 0)) ?_⟩
  change Finsupp.single (0 : ℕ) (1 : ZMod 5) ≠ 0
  exact Finsupp.single_ne_zero.mpr (by decide)

end GroupBetti.Hilbert

end
