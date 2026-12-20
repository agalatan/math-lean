-- gemini-6135, #143
import Burnside5.Core.EdgeCollapse
import Burnside5.Core.TripleCentral
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Basic

/-!
Machine-checked Lean 4 formalization of two universal structural reductions for `B(2,5)` and its
Range doubling-twist / permutation representations (#143):

1. **Universal Infinite-Permutation Single-5-Cycle Centralizer Theorem
   (`IsFiveCycleOn`, `IsSingleFiveCycle`, `isFiveCycleOn_pow_five`,
   `fin5_perm_level1_classification`, `maps_range_of_isFiveCycleOn_level1`,
   `commute_of_isFiveCycleOn_level1`, `commute_of_isSingleFiveCycle_level1`,
   `row_commute_of_isSingleFiveCycle_level1`, `perm_hom_commute_of_isSingleFiveCycle`):**
   For *any* type `α : Type u` (requiring **zero** `Finite α` or finite-support hypothesis),
   if `u : Equiv.Perm α` is a single 5-cycle on a 5-element subset `Set.range f` and
   `a : Equiv.Perm α` satisfies the six Level-1 fifth-power laws `a ^ 5 = 1` and
   `(a * (u ^ k)⁻¹) ^ 5 = 1` (`k ∈ {1, 2, 3, 4}`), then `a` stabilizes `Set.range f`, acts on
   `Set.range f` as a power of `u`, and satisfies `Commute u a` (`Commute a (u⁻¹ * a * u)`).
   The infinite-set reduction uses first-return minimality and primality of `5` to rule out
   excursions outside `Set.range f`, reducing to a kernel-checked `decide +kernel` classification
   over the `120` permutations of `Equiv.Perm (Fin 5)`.

2. **Standard-Axioms Offset-`k` Twist Row Reduction and Exact `5^5 = 3125` Commuting-Row Bound
   (`TwistTest`, `twistSub`, `twist_finite_row`, `twist_normal_generator`, `twist_row_derived`,
   `twistSub_finite_of_test`, `commuting_row_card_le_3125`, `twist_commute_and_finite_of_relIndex`,
   `twist_quotient_K_card_le_3125`):**
   For *every* offset `k : ℤ` (covering `tw1_plus` `k = 1`, `tw1_minus` `k = -1`, and the two
   Open Problem 33 Range doubling twists `tw2_plus` `k = 2` and `tw2_minus` `k = -2`), proves
   using `[propext, Classical.choice, Quot.sound]` alone (zero `PC.rank_test` or `native_decide`):
   - Every finite exponent-5 solution of `[a, a^t * a^k * (a^(t^2))⁻¹] = 1` has `Commute a a^t`.
   - For any generating pair `⟨a, t⟩ = ⊤` satisfying `TwistTest a t k`, `[a, a^t]` normally
     generates `K G`, `[G : K G] ≤ 3125`, `K G` is perfect, and
     `⁅Normalizer.N t a, Normalizer.N t a⁆ = K G`.
   - Finiteness of the relative index `(twistSub a t k).IsFiniteRelIndex (Normalizer.N t a)` forces
     `Commute a (cj a t)`, `Finite ⟨a, t⟩`, and `Nat.card ⟨a, t⟩ ≤ 3125`.
-/

namespace Burnside5.Burnside.InfinitePermAndTwistRow

open Subgroup Burnside.Residual

universe u v

/-! ### Section 1: Universal Infinite-Permutation Single-5-Cycle Centralizer Theorem -/

section InfinitePermFiveCycle

open Fin.NatCast

/-- Standard 5-cycle `i ↦ i + 1` on `Fin 5`. -/
def shiftFin5 : Equiv.Perm (Fin 5) where
  toFun i := i + 1
  invFun i := i - 1
  left_inv i := add_sub_cancel_right i 1
  right_inv i := sub_add_cancel i 1

@[simp]
theorem shiftFin5_apply (i : Fin 5) : shiftFin5 i = i + 1 := rfl

@[simp]
theorem shiftFin5_symm_apply (i : Fin 5) : shiftFin5.symm i = i - 1 := rfl

theorem shiftFin5_inv_pow_apply (k : ℕ) (i : Fin 5) :
    ((shiftFin5⁻¹ : Equiv.Perm (Fin 5)) ^ k) i = i - (k : Fin 5) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    change (i - (k : Fin 5)) - 1 = i - ((k + 1 : ℕ) : Fin 5)
    rw [Nat.cast_add, Nat.cast_one, sub_sub]

/-- Kernel-checked classification of all `120` permutations `π : Equiv.Perm (Fin 5)` satisfying
`π ^ 5 = 1` and `(π * (shiftFin5 ^ k)⁻¹) ^ 5 = 1` (`k = 1..4`): the only solutions are the
five powers `i ↦ i + c` (`c : Fin 5`), all commuting with `shiftFin5`. -/
theorem fin5_perm_level1_classification :
    ∀ π : Equiv.Perm (Fin 5),
      π ^ 5 = 1 →
      (π * shiftFin5⁻¹) ^ 5 = 1 →
      (π * (shiftFin5 ^ 2)⁻¹) ^ 5 = 1 →
      (π * (shiftFin5 ^ 3)⁻¹) ^ 5 = 1 →
      (π * (shiftFin5 ^ 4)⁻¹) ^ 5 = 1 →
      ∃ c : Fin 5, ∀ i : Fin 5, π i = i + c := by
  decide +kernel

/-- `IsFiveCycleOn u f` means `f : Fin 5 ↪ α` enumerates a 5-cycle of `u : Equiv.Perm α`
(`u (f i) = f (i + 1)`) and `u` fixes every element of `α` outside `Set.range f`. -/
def IsFiveCycleOn {α : Type u} (u : Equiv.Perm α) (f : Fin 5 ↪ α) : Prop :=
  (∀ i : Fin 5, u (f i) = f (i + 1)) ∧ ∀ z : α, z ∉ Set.range f → u z = z

/-- `IsSingleFiveCycle u` means `u : Equiv.Perm α` is a single 5-cycle on `α`. -/
def IsSingleFiveCycle {α : Type u} (u : Equiv.Perm α) : Prop :=
  ∃ f : Fin 5 ↪ α, IsFiveCycleOn u f

private theorem isFiveCycleOn_inv_apply_range {α : Type u} {u : Equiv.Perm α} {f : Fin 5 ↪ α}
    (hu : IsFiveCycleOn u f) (i : Fin 5) : u⁻¹ (f i) = f (i - 1) := by
  apply u.injective
  have hcancel : u (u⁻¹ (f i)) = f i := by
    change (u * u⁻¹) (f i) = f i
    simp
  rw [hcancel, hu.1 (i - 1), sub_add_cancel]

private theorem isFiveCycleOn_inv_pow_apply_range {α : Type u} {u : Equiv.Perm α}
    {f : Fin 5 ↪ α} (hu : IsFiveCycleOn u f) (k : ℕ) (i : Fin 5) :
    ((u⁻¹ : Equiv.Perm α) ^ k) (f i) = f (i - (k : Fin 5)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, isFiveCycleOn_inv_apply_range hu]
    congr 1
    rw [Nat.cast_add, Nat.cast_one, sub_sub]

private theorem isFiveCycleOn_pow_apply_range {α : Type u} {u : Equiv.Perm α}
    {f : Fin 5 ↪ α} (hu : IsFiveCycleOn u f) (k : ℕ) (i : Fin 5) :
    (u ^ k) (f i) = f (i + (k : Fin 5)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, hu.1]
    congr 1
    rw [Nat.cast_add, Nat.cast_one, add_assoc]

private theorem isFiveCycleOn_inv_outside {α : Type u} {u : Equiv.Perm α} {f : Fin 5 ↪ α}
    (hu : IsFiveCycleOn u f) {z : α} (hz : z ∉ Set.range f) : u⁻¹ z = z := by
  apply u.injective
  have hcancel : u (u⁻¹ z) = z := by
    change (u * u⁻¹) z = z
    simp
  rw [hcancel, hu.2 z hz]

private theorem isFiveCycleOn_inv_pow_outside {α : Type u} {u : Equiv.Perm α} {f : Fin 5 ↪ α}
    (hu : IsFiveCycleOn u f) (k : ℕ) {z : α} (hz : z ∉ Set.range f) :
    ((u⁻¹ : Equiv.Perm α) ^ k) z = z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, isFiveCycleOn_inv_outside hu hz]

/-- Every single 5-cycle `u : Equiv.Perm α` satisfies `u ^ 5 = 1`. -/
theorem isFiveCycleOn_pow_five {α : Type u} {u : Equiv.Perm α} {f : Fin 5 ↪ α}
    (hu : IsFiveCycleOn u f) : u ^ 5 = 1 := by
  classical
  ext z
  by_cases hz : z ∈ Set.range f
  · rcases hz with ⟨i, rfl⟩
    rw [isFiveCycleOn_pow_apply_range hu 5 i]
    have h5 : ((5 : ℕ) : Fin 5) = 0 := rfl
    rw [h5, add_zero, Equiv.Perm.one_apply]
  · have hfix : ∀ k : ℕ, (u ^ k) z = z := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hu.2 z hz]
    rw [hfix 5, Equiv.Perm.one_apply]

private theorem shifted_perm_pow_five {α : Type u} {u a : Equiv.Perm α}
    (ha : a ^ 5 = 1) (h1 : (a * u⁻¹) ^ 5 = 1) (h2 : (a * (u ^ 2)⁻¹) ^ 5 = 1)
    (h3 : (a * (u ^ 3)⁻¹) ^ 5 = 1) (h4 : (a * (u ^ 4)⁻¹) ^ 5 = 1) (k : Fin 5) :
    (((u⁻¹ : Equiv.Perm α) ^ k.val) * a) ^ 5 = 1 := by
  have hconj (w : Equiv.Perm α) (hw : (a * w) ^ 5 = 1) : (w * a) ^ 5 = 1 := by
    have hmul : w * (a * w) ^ 5 * w⁻¹ = 1 := by rw [hw, mul_one, mul_inv_cancel]
    have hexp : (w * a) ^ 5 = w * (a * w) ^ 5 * w⁻¹ := by
      simp only [pow_succ, pow_zero, one_mul]
      group
    exact hexp.trans hmul
  fin_cases k
  · simpa using ha
  · simpa using hconj u⁻¹ h1
  · simpa [inv_pow] using hconj ((u ^ 2)⁻¹) h2
  · simpa [inv_pow] using hconj ((u ^ 3)⁻¹) h3
  · simpa [inv_pow] using hconj ((u ^ 4)⁻¹) h4

/-- **No-Excursion / First-Return Lemma on Arbitrary Types:** If `u : Equiv.Perm α` is a 5-cycle
on `Set.range f` and `a : Equiv.Perm α` satisfies `a ^ 5 = 1` and `(a * (u ^ k)⁻¹) ^ 5 = 1`
(`k = 1..4`), then `a` maps `Set.range f` into `Set.range f`. -/
theorem maps_range_of_isFiveCycleOn_level1 {α : Type u} {u a : Equiv.Perm α} {f : Fin 5 ↪ α}
    (hu : IsFiveCycleOn u f) (ha : a ^ 5 = 1)
    (h1 : (a * u⁻¹) ^ 5 = 1) (h2 : (a * (u ^ 2)⁻¹) ^ 5 = 1)
    (h3 : (a * (u ^ 3)⁻¹) ^ 5 = 1) (h4 : (a * (u ^ 4)⁻¹) ^ 5 = 1) :
    ∀ i : Fin 5, a (f i) ∈ Set.range f := by
  classical
  intro i
  by_contra hnot1
  have hex : ∃ m : ℕ, 1 ≤ m ∧ (a ^ m) (f i) ∈ Set.range f := by
    refine ⟨5, by omega, ?_⟩
    rw [ha, Equiv.Perm.one_apply]
    exact ⟨i, rfl⟩
  let m := Nat.find hex
  have hm_spec := Nat.find_spec hex
  have hm1 : 1 ≤ m := hm_spec.1
  have hm_mem : (a ^ m) (f i) ∈ Set.range f := hm_spec.2
  have hm_le5 : m ≤ 5 := Nat.find_min' hex ⟨by omega, by rw [ha]; exact ⟨i, rfl⟩⟩
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt2
    have hm_eq1 : m = 1 := by omega
    rw [hm_eq1, pow_one] at hm_mem
    exact hnot1 hm_mem
  have hbefore : ∀ t : ℕ, 1 ≤ t → t < m → (a ^ t) (f i) ∉ Set.range f := by
    intro t ht1 htm hmem
    exact Nat.find_min hex htm ⟨ht1, hmem⟩
  rcases hm_mem with ⟨j, hj⟩
  let k : Fin 5 := j - i
  let g : Equiv.Perm α := ((u⁻¹ : Equiv.Perm α) ^ k.val) * a
  have hg5 : g ^ 5 = 1 := shifted_perm_pow_five ha h1 h2 h3 h4 k
  have hg_before : ∀ t : ℕ, 1 ≤ t → t < m → (g ^ t) (f i) = (a ^ t) (f i) := by
    intro t ht1 htm
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases ht0 : t = 0
      · subst ht0
        simp only [ zero_add, pow_one, g, Equiv.Perm.mul_apply ]
        exact isFiveCycleOn_inv_pow_outside hu k.val hnot1
      · have ht_pos : 1 ≤ t := by omega
        have ht_lt : t < m := by omega
        rw [pow_succ', Equiv.Perm.mul_apply, ih ht_pos ht_lt]
        have ha_step : a ((a ^ t) (f i)) = (a ^ (t + 1)) (f i) := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        simp only [g, Equiv.Perm.mul_apply, ha_step]
        exact isFiveCycleOn_inv_pow_outside hu k.val (hbefore (t + 1) (by omega) htm)
  have hg_m : (g ^ m) (f i) = f i := by
    have hm_pred_pos : 1 ≤ m - 1 := by omega
    have hm_pred_lt : m - 1 < m := by omega
    have hm_split : m = (m - 1) + 1 := by omega
    have hgm_step : (g ^ m) (f i) = g ((g ^ (m - 1)) (f i)) := by
      conv_lhs => rw [hm_split]
      rw [pow_succ', Equiv.Perm.mul_apply]
    rw [hgm_step, hg_before (m - 1) hm_pred_pos hm_pred_lt]
    have ha_m : a ((a ^ (m - 1)) (f i)) = (a ^ m) (f i) := by
      conv_rhs => rw [hm_split, pow_succ', Equiv.Perm.mul_apply]
    simp only [g, Equiv.Perm.mul_apply, ha_m, ← hj, isFiveCycleOn_inv_pow_apply_range hu]
    have hk_cast : ((k.val : ℕ) : Fin 5) = k := Fin.cast_val_eq_self k
    rw [hk_cast]
    dsimp [k]
    rw [sub_sub_cancel]
  have hm_eq5 : m = 5 := by
    have hg_qm : ∀ q : ℕ, (g ^ (m * q)) (f i) = f i := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hg_m, ih]
    let r := 5 % m
    let q := 5 / m
    have hdiv : r + m * q = 5 := Nat.mod_add_div 5 m
    have hgr : (g ^ r) (f i) = f i := by
      calc
        (g ^ r) (f i) = (g ^ r) ((g ^ (m * q)) (f i)) := by rw [hg_qm q]
        _ = (g ^ (r + m * q)) (f i) := by rw [pow_add, Equiv.Perm.mul_apply]
        _ = (g ^ 5) (f i) := by rw [hdiv]
        _ = f i := by rw [hg5, Equiv.Perm.one_apply]
    have hr_lt : r < m := Nat.mod_lt 5 (by omega)
    have hr0 : r = 0 := by
      by_contra hr_ne
      have hr1 : 1 ≤ r := by omega
      have hmem_r : (a ^ r) (f i) ∈ Set.range f := by
        rw [← hg_before r hr1 hr_lt, hgr]
        exact ⟨i, rfl⟩
      exact hbefore r hr1 hr_lt hmem_r
    have hdvd : m ∣ 5 := Nat.dvd_of_mod_eq_zero hr0
    rcases (Nat.Prime.eq_one_or_self_of_dvd Nat.prime_five m hdvd) with h1' | h5'
    · omega
    · exact h5'
  -- Now m = 5, so a^1(f i), a^2(f i), a^3(f i), a^4(f i) are all outside Set.range f.
  -- Applying g₁ = u⁻¹ * a (g₁ ^ 5 = 1) yields g₁^5(f i) = f(i - 1) ≠ f i.
  let g1 : Equiv.Perm α := u⁻¹ * a
  have hg1_5 : g1 ^ 5 = 1 := by
    simpa using shifted_perm_pow_five ha h1 h2 h3 h4 1
  have hg1_before : ∀ t : ℕ, 1 ≤ t → t ≤ 4 → (g1 ^ t) (f i) = (a ^ t) (f i) := by
    intro t ht1 ht4
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases ht0 : t = 0
      · subst ht0
        simp only [zero_add, pow_one, g1, Equiv.Perm.mul_apply]
        exact isFiveCycleOn_inv_outside hu hnot1
      · rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega) (by omega)]
        have ha_step : a ((a ^ t) (f i)) = (a ^ (t + 1)) (f i) := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        simp only [g1, Equiv.Perm.mul_apply, ha_step]
        exact isFiveCycleOn_inv_outside hu (hbefore (t + 1) (by omega) (by omega))
  have hg1_5_eval : (g1 ^ 5) (f i) = f (i - 1) := by
    have hg1_split : g1 ^ 5 = g1 * g1 ^ 4 := pow_succ' g1 4
    rw [hg1_split, Equiv.Perm.mul_apply, hg1_before 4 (by omega) (by omega)]
    have ha5 : a ((a ^ 4) (f i)) = f i := by
      have ha_split : a ^ 5 = a * a ^ 4 := pow_succ' a 4
      calc
        a ((a ^ 4) (f i)) = (a ^ 5) (f i) := by rw [ha_split, Equiv.Perm.mul_apply]
        _ = f i := by rw [ha, Equiv.Perm.one_apply]
    simp only [g1, Equiv.Perm.mul_apply, ha5, isFiveCycleOn_inv_apply_range hu]
  rw [hg1_5, Equiv.Perm.one_apply] at hg1_5_eval
  have hi_eq : i = i - 1 := f.injective hg1_5_eval
  have hsub := congrArg (fun x : Fin 5 ↦ i - x) hi_eq
  simp [sub_self, sub_sub_cancel] at hsub

/-- **Universal Infinite-Permutation 5-Cycle Centralizer Theorem (Marked Cycle):**
On *any* type `α : Type u`, if `IsFiveCycleOn u f` holds and `a : Equiv.Perm α` satisfies
`a ^ 5 = 1` and `(a * (u ^ k)⁻¹) ^ 5 = 1` (`k = 1..4`), then `Commute u a` and `a` acts on
`Set.range f` as `f i ↦ f (i + c)` for a unique shift `c : Fin 5`. -/
theorem commute_of_isFiveCycleOn_level1 {α : Type u} {u a : Equiv.Perm α} {f : Fin 5 ↪ α}
    (hu : IsFiveCycleOn u f) (ha : a ^ 5 = 1)
    (h1 : (a * u⁻¹) ^ 5 = 1) (h2 : (a * (u ^ 2)⁻¹) ^ 5 = 1)
    (h3 : (a * (u ^ 3)⁻¹) ^ 5 = 1) (h4 : (a * (u ^ 4)⁻¹) ^ 5 = 1) :
    Commute u a ∧ ∃ c : Fin 5, ∀ i : Fin 5, a (f i) = f (i + c) := by
  classical
  have hmap := maps_range_of_isFiveCycleOn_level1 hu ha h1 h2 h3 h4
  choose πFun hπFun using hmap
  have hπ_inj : Function.Injective πFun := by
    intro i j hij
    apply f.injective
    apply a.injective
    rw [← hπFun i, ← hπFun j, hij]
  have hπ_bij : Function.Bijective πFun := Finite.injective_iff_bijective.mp hπ_inj
  let π : Equiv.Perm (Fin 5) := Equiv.ofBijective πFun hπ_bij
  have hπ_apply : ∀ i : Fin 5, a (f i) = f (π i) := fun i ↦ (hπFun i).symm
  -- Lift each (a * (u ^ k)⁻¹) ^ 5 = 1 to (π * (shiftFin5 ^ k)⁻¹) ^ 5 = 1 on Fin 5
  have h_step : ∀ (k : ℕ) (i : Fin 5),
      (a * (u ^ k)⁻¹) (f i) = f ((π * (shiftFin5 ^ k)⁻¹) i) := by
    intro k i
    simp only [Equiv.Perm.mul_apply, ← inv_pow, isFiveCycleOn_inv_pow_apply_range hu,
      shiftFin5_inv_pow_apply, hπ_apply]
  have h_iter : ∀ (k m : ℕ) (i : Fin 5),
      ((a * (u ^ k)⁻¹) ^ m) (f i) = f (((π * (shiftFin5 ^ k)⁻¹) ^ m) i) := by
    intro k m
    induction m with
    | zero => intro i; simp
    | succ m ih =>
      intro i
      rw [pow_succ', Equiv.Perm.mul_apply, ih, h_step, ← Equiv.Perm.mul_apply, ← pow_succ']
  have h_lift :
      ∀ k : ℕ, (a * (u ^ k)⁻¹) ^ 5 = 1 → (π * (shiftFin5 ^ k)⁻¹) ^ 5 = 1 := by
    intro k hk
    refine Equiv.Perm.ext_iff.mpr (fun i ↦ f.injective ?_)
    rw [← h_iter k 5 i, hk, Equiv.Perm.one_apply, Equiv.Perm.one_apply]
  have hπ0 : π ^ 5 = 1 := by
    simpa using h_lift 0 (by simpa using ha)
  have hπ1 : (π * shiftFin5⁻¹) ^ 5 = 1 := by
    simpa using h_lift 1 (by simpa using h1)
  have hπ2 : (π * (shiftFin5 ^ 2)⁻¹) ^ 5 = 1 := h_lift 2 h2
  have hπ3 : (π * (shiftFin5 ^ 3)⁻¹) ^ 5 = 1 := h_lift 3 h3
  have hπ4 : (π * (shiftFin5 ^ 4)⁻¹) ^ 5 = 1 := h_lift 4 h4
  obtain ⟨c, hc⟩ := fin5_perm_level1_classification π hπ0 hπ1 hπ2 hπ3 hπ4
  have ha_range : ∀ i : Fin 5, a (f i) = f (i + c) := by
    intro i
    rw [hπ_apply i, hc i]
  have ha_out : ∀ z : α, z ∉ Set.range f → a z ∉ Set.range f := by
    rintro z hz ⟨j, hj⟩
    -- Since π is surjective, pick i with i + c = j; then a (f i) = f j = a z, so z = f i!
    have h_eq : a (f (j - c)) = a z := by
      rw [ha_range (j - c), sub_add_cancel, hj]
    exact hz ⟨j - c, a.injective h_eq⟩
  refine ⟨?_, ⟨c, ha_range⟩⟩
  ext z
  by_cases hz : z ∈ Set.range f
  · rcases hz with ⟨i, rfl⟩
    simp only [Equiv.Perm.mul_apply, ha_range, hu.1]
    congr 1
    abel
  · simp only [Equiv.Perm.mul_apply, hu.2 z hz, hu.2 (a z) (ha_out z hz)]

/-- **Universal Infinite-Permutation Single-5-Cycle Centralizer Theorem:**
For *any* type `α : Type u`, any single 5-cycle `u : Equiv.Perm α`, and *any* `a : Equiv.Perm α`
satisfying `a ^ 5 = 1` and `(a * (u ^ k)⁻¹) ^ 5 = 1` (`k = 1..4`), `Commute u a` holds. -/
theorem commute_of_isSingleFiveCycle_level1 {α : Type u} {u a : Equiv.Perm α}
    (hu : IsSingleFiveCycle u) (ha : a ^ 5 = 1)
    (h1 : (a * u⁻¹) ^ 5 = 1) (h2 : (a * (u ^ 2)⁻¹) ^ 5 = 1)
    (h3 : (a * (u ^ 3)⁻¹) ^ 5 = 1) (h4 : (a * (u ^ 4)⁻¹) ^ 5 = 1) :
    Commute u a := by
  rcases hu with ⟨f, hf⟩
  exact (commute_of_isFiveCycleOn_level1 hf ha h1 h2 h3 h4).1

/-- Under the hypotheses of `commute_of_isSingleFiveCycle_level1`, adjacent row translates
`a` and `u⁻¹ * a * u` automatically commute (`u⁻¹ * a * u = a`). -/
theorem row_commute_of_isSingleFiveCycle_level1 {α : Type u} {u a : Equiv.Perm α}
    (hu : IsSingleFiveCycle u) (ha : a ^ 5 = 1)
    (h1 : (a * u⁻¹) ^ 5 = 1) (h2 : (a * (u ^ 2)⁻¹) ^ 5 = 1)
    (h3 : (a * (u ^ 3)⁻¹) ^ 5 = 1) (h4 : (a * (u ^ 4)⁻¹) ^ 5 = 1) :
    u⁻¹ * a * u = a ∧ Commute a (u⁻¹ * a * u) := by
  have hc : u * a = a * u := commute_of_isSingleFiveCycle_level1 hu ha h1 h2 h3 h4
  have hconj : u⁻¹ * a * u = a := by
    calc
      u⁻¹ * a * u = u⁻¹ * (a * u) := by rw [mul_assoc]
      _ = u⁻¹ * (u * a) := by rw [← hc]
      _ = a := inv_mul_cancel_left u a
  exact ⟨hconj, by rw [hconj]⟩

/-- For *any* group `G` of exponent dividing five, any `v q : G`, and any permutation action
`ρ : G →* Equiv.Perm α` (on a finite or infinite type `α`) sending `v` to a single 5-cycle,
`ρ v` and `ρ q` commute (so `ρ q` and `ρ (cj q v)` are equal and commute). -/
theorem perm_hom_commute_of_isSingleFiveCycle {G : Type v} {α : Type u} [Group G]
    (five : Five G) (ρ : G →* Equiv.Perm α) {v q : G}
    (hv : IsSingleFiveCycle (ρ v)) :
    Commute (ρ v) (ρ q) ∧ ρ (cj q v) = ρ q := by
  have hpow (g : G) : (ρ g) ^ 5 = 1 := by rw [← map_pow, five g, map_one]
  have hshift (k : ℕ) : (ρ q * ((ρ v) ^ k)⁻¹) ^ 5 = 1 := by
    rw [← map_pow, ← map_inv, ← map_mul]
    exact hpow (q * (v ^ k)⁻¹)
  have hc := commute_of_isSingleFiveCycle_level1 hv (hpow q)
    (by simpa using hshift 1) (hshift 2) (hshift 3) (hshift 4)
  refine ⟨hc, ?_⟩
  simp only [cj, map_mul, map_inv]
  exact (row_commute_of_isSingleFiveCycle_level1 hv (hpow q)
    (by simpa using hshift 1) (hshift 2) (hshift 3) (hshift 4)).1

end InfinitePermFiveCycle

/-! ### Section 2: Standard-Axioms Offset-`k` Twist Row Reduction and `3125` Order Bound -/

section OffsetTwistRow

open scoped commutatorElement

/-- `TwistTest a t k` is the offset-`k` row commutation `[a, a^t * a^k * (a^(t^2))⁻¹] = 1`
(`k = 1`: `tw1_plus`, `k = -1`: `tw1_minus`, `k = 2`: `tw2_plus`, `k = -2`: `tw2_minus`). -/
def TwistTest {G : Type u} [Group G] (a t : G) (k : ℤ) : Prop :=
  Commute a (cj a t * a ^ k * (cj a (t ^ 2))⁻¹)

/-- Abelian row subgroup `⟨a, a^t * a^k * (a^(t^2))⁻¹⟩ ≤ Normalizer.N t a`. -/
def twistSub {G : Type u} [Group G] (a t : G) (k : ℤ) : Subgroup G :=
  closure ({a, cj a t * a ^ k * (cj a (t ^ 2))⁻¹} : Set G)

private theorem twistTest_map {G : Type u} {D : Type v} [Group G] [Group D]
    (f : G →* D) {a t : G} {k : ℤ} (H : TwistTest a t k) :
    TwistTest (f a) (f t) k := by
  simpa only [TwistTest, Commute, SemiconjBy, cj, map_mul, map_inv, map_pow, map_zpow]
    using congrArg f H.eq

private theorem exchange_central {G : Type u} [Group G] {x y z : G}
    (e : x * y = z * (y * x)) (w : G) :
    x * (y * w) = z * (y * (x * w)) := by
  rw [← mul_assoc, e, mul_assoc, mul_assoc]

private theorem rotate_central {G : Type u} [Group G] {a b p : G}
    (cp : p ∈ center G) (eq : a * b = p * (b * a)) (x : G) :
    cj a x * cj b x = p * (cj b x * cj a x) := by
  have act (u v : G) : cj (u * v) x = cj u x * cj v x := by unfold cj; group
  have z : cj p x = p := by
    unfold cj
    rw [mem_center_iff.mp cp x⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  rw [← act, eq, act, z, act]

private theorem twist_central_step {G : Type u} [Group G] (h5 : Five G)
    {a b c d p q : G} {k : ℤ}
    (cp : p ∈ center G) (cq : q ∈ center G)
    (ab : a * b = p * (b * a)) (bc : b * c = p * (c * b)) (cd : c * d = p * (d * c))
    (ac : a * c = q * (c * a)) (bd : b * d = q * (d * b)) (da : d * a = q * (a * d))
    (rev : a * b * c * d = d * c * b * a)
    (law : Commute a (b * a ^ k * c⁻¹)) : Commute a b := by
  have P (x y : G) : x * (p * y) = p * (x * y) := by
    rw [← mul_assoc, mem_center_iff.mp cp x, mul_assoc]
  have Q (x y : G) : x * (q * y) = q * (x * y) := by
    rw [← mul_assoc, mem_center_iff.mp cq x, mul_assoc]
  have acd : a * (c * d) = c * (d * a) := by rw [exchange_central ac, da, Q]
  have norm : p * (p * (q * p)) = 1 := by
    simp only [mul_assoc] at rev
    rw [exchange_central ab, acd, exchange_central bc, exchange_central bd, Q c,
        exchange_central cd] at rev
    suffices p * (p * (q * p)) * (d * (c * (b * a))) = 1 * (d * (c * (b * a))) from
      mul_right_cancel this
    simpa only [one_mul, mul_assoc] using rev
  have cqi : q⁻¹ ∈ center G := (center G).inv_mem cq
  have ac_inv : a * c⁻¹ = q⁻¹ * (c⁻¹ * a) := by
    apply mul_left_cancel (a := c)
    have hQi : c * (q⁻¹ * (c⁻¹ * a)) = q⁻¹ * (c * (c⁻¹ * a)) := by
      rw [← mul_assoc, mem_center_iff.mp cqi c, mul_assoc]
    rw [hQi, mul_inv_cancel_left]
    apply mul_left_cancel (a := q)
    rw [mul_inv_cancel_left, ← mul_assoc c a c⁻¹, ← mul_assoc q (c * a) c⁻¹, ← ac]
    group
  have hak : a * a ^ k = a ^ k * a := (Commute.refl a).zpow_right k
  have htwist : a * (b * a ^ k * c⁻¹) = (p * q⁻¹) * ((b * a ^ k * c⁻¹) * a) := by
    calc
      a * (b * a ^ k * c⁻¹) = (a * b) * (a ^ k * c⁻¹) := by group
      _ = p * (b * ((a * a ^ k) * c⁻¹)) := by rw [ab]; group
      _ = p * (b * (a ^ k * (a * c⁻¹))) := by rw [hak]; group
      _ = p * (b * (a ^ k * (q⁻¹ * (c⁻¹ * a)))) := by rw [ac_inv]
      _ = (p * q⁻¹) * ((b * a ^ k * c⁻¹) * a) := by
        have h1 : a ^ k * (q⁻¹ * (c⁻¹ * a)) = q⁻¹ * (a ^ k * (c⁻¹ * a)) := by
          rw [← mul_assoc, mem_center_iff.mp cqi (a ^ k), mul_assoc]
        have h2 : b * (q⁻¹ * (a ^ k * (c⁻¹ * a))) =
            q⁻¹ * (b * (a ^ k * (c⁻¹ * a))) := by
          rw [← mul_assoc, mem_center_iff.mp cqi b, mul_assoc]
        rw [h1, h2]
        group
  have hpq : p * q⁻¹ = 1 := by
    have heq : (p * q⁻¹) * ((b * a ^ k * c⁻¹) * a) = 1 * ((b * a ^ k * c⁻¹) * a) := by
      rw [one_mul, ← htwist, law.eq]
    exact mul_right_cancel heq
  have hqp : q = p := (mul_inv_eq_one.mp hpq).symm
  rw [hqp] at norm
  have hp4 : p ^ 4 = 1 := by
    simpa [pow_succ, pow_zero, mul_assoc] using norm
  have hp1 : p = 1 := by
    calc
      p = 1 * p := (one_mul p).symm
      _ = p ^ 4 * p := by rw [hp4]
      _ = p ^ 5 := (pow_succ p 4).symm
      _ = 1 := h5 p
  rw [hp1, one_mul] at ab
  exact ab

private theorem twist_lift_center {G : Type u} [Group G] (h : Five G) (a t : G) (k : ℤ)
    (law : TwistTest a t k)
    (adj : cm a (cj a t) ∈ center G) (diag : cm a (cj a (t ^ 2)) ∈ center G) :
    Commute a (cj a t) := by
  let b := cj a t
  let c := cj a (t ^ 2)
  let d := cj a (t ^ 3)
  have sw (w : G) (m : cm a w ∈ center G) : a * w = cm a w * (w * a) := by
    rw [← mem_center_iff.mp m (w * a)]
    unfold cm cj
    group
  have B : cj b t = c := by unfold b c cj; rw [pow_two]; group
  have C : cj c t = d := by unfold c d cj; group
  have D : cj c (t ^ 3) = a := by
    have e : cj c (t ^ 3) = cj a (t ^ 2 * t ^ 3) := by unfold c cj; group
    rw [e, ← pow_add, h]
    simp [cj]
  have ab := sw b adj
  have ac := sw c diag
  have bc := rotate_central adj ab t
  change b * cj b t = _ * (cj b t * b) at bc
  rw [B] at bc
  have cd := rotate_central adj bc t
  rw [B, C] at cd
  have bd := rotate_central diag ac t
  rw [C] at bd
  have da := rotate_central diag ac (t ^ 3)
  rw [D] at da
  have norm (u : G) : a * cj a u * cj a (u ^ 2) * cj a (u ^ 3) * cj a (u ^ 4) = 1 := by
    calc
      _ = (a * u⁻¹) ^ 5 * u ^ 5 := by unfold cj; simp only [pow_succ, pow_zero, one_mul]; group
      _ = _ := by rw [h, h, one_mul]
  have rev : a * b * c * d = d * c * b * a := by
    have i : t⁻¹ = t ^ 4 := (eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact h t)).symm
    have j : (t ^ 2)⁻¹ = t ^ 3 :=
      (eq_inv_of_mul_eq_one_left (by rw [← pow_add]; exact h t)).symm
    have kn := norm t⁻¹
    rw [inv_pow, inv_pow, inv_pow, ← i, ← j, inv_inv, inv_inv, j, i] at kn
    have m : a * cj a (t ^ 4) * d * c * b = 1 := kn
    calc
      _ = (cj a (t ^ 4))⁻¹ := eq_inv_of_mul_eq_one_left (norm t)
      _ = (a * cj a (t ^ 4))⁻¹ * a := by group
      _ = _ := by
        have l : a * cj a (t ^ 4) * (d * c * b) = 1 := by simpa only [mul_assoc] using m
        rw [← eq_inv_of_mul_eq_one_right l]
  exact twist_central_step h adj diag ab bc cd ac bd da rev law

private theorem card_quotient_center_lt (G : Type u) [Group G] [Finite G] [Nontrivial G]
    (h : Five G) : Nat.card (G ⧸ center G) < Nat.card G := by
  have p : IsPGroup 5 G := fun z ↦ ⟨1, by simpa only [pow_one] using h z⟩
  have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have _ : Nontrivial (center G) := p.center_nontrivial
  calc
    Nat.card (G ⧸ center G) = 1 * (center G).index := by rw [one_mul, index_eq_card]
    _ < Nat.card (center G) * (center G).index :=
      Nat.mul_lt_mul_of_pos_right Finite.one_lt_card index_pos
    _ = Nat.card G := (center G).card_mul_index

private theorem twist_bounded (n : ℕ) (G : Type u) [Group G] [Finite G] (h : Five G)
    (bound : Nat.card G ≤ n) (a t : G) (k : ℤ) (H : TwistTest a t k) :
    Commute a (cj a t) := by
  induction n generalizing G with
  | zero => exact (Nat.not_lt_of_ge bound Nat.card_pos).elim
  | succ n ih =>
    rcases subsingleton_or_nontrivial G with _ | _
    · exact Subsingleton.elim _ _
    let f := QuotientGroup.mk' (center G)
    have hf := five_of_surjective h f (QuotientGroup.mk'_surjective (center G))
    have fin := ih (G ⧸ center G) hf
      (Nat.le_of_lt_succ (lt_of_lt_of_le (card_quotient_center_lt G h) bound))
      (f a) (f t) (twistTest_map f H)
    have diag : Commute (f a) (cj (f a) (f t ^ 2)) := by
      have q := (Fibonacci.difference_iff hf (f a) (f t) 0 2 (by decide)).mpr fin
      rw [pow_zero, show cj (f a) 1 = f a by simp [cj]] at q
      simpa only [mul_inv_cancel_left] using (Commute.refl (f a)).mul_right q
    apply twist_lift_center h a t k H
    · apply (QuotientGroup.eq_one_iff _).mp
      change f (cm a (cj a t)) = 1
      simpa only [cm, cj, map_mul, map_inv] using Triangle.cm_one_iff.mpr fin
    · apply (QuotientGroup.eq_one_iff _).mp
      change f (cm a (cj a (t ^ 2))) = 1
      simpa only [cm, cj, map_mul, map_inv, map_pow] using Triangle.cm_one_iff.mpr diag

/-- **Finite-Solution Commuting-Row Theorem for Arbitrary Twist Offset `k : ℤ`:**
In *any* finite group `G` of exponent dividing five, `[a, a^t * a^k * (a^(t^2))⁻¹] = 1` forces
`Commute a (cj a t)` (`[a_0, a_1] = 1`), using standard axioms alone. -/
theorem twist_finite_row {G : Type u} [Group G] [Finite G] (h : Five G)
    (a t : G) (k : ℤ) (H : TwistTest a t k) :
    Commute a (cj a t) :=
  twist_bounded (Nat.card G) G h le_rfl a t k H

/-- For any generating pair `⟨a, t⟩ = ⊤` of an exponent-5 group `G` with `TwistTest a t k`,
`[a, a^t]` normally generates `K G` and `K G` has finite index in `G`. -/
theorem twist_normal_generator {G : Type u} [Group G] (h : Five G) {a t : G}
    (gen : closure ({a, t} : Set G) = ⊤) (k : ℤ) (H : TwistTest a t k) :
    normalClosure ({cm a (cj a t)} : Set G) = K G ∧ (K G).FiniteIndex := by
  let L := normalClosure ({cm a (cj a t)} : Set G)
  have fL : Finite (G ⧸ L) := by
    let f := QuotientGroup.mk' L
    have sur := QuotientGroup.mk'_surjective L
    apply Fibonacci.finite_marked (five_of_surjective h f sur) (generated_of_surjective gen f sur)
    apply Triangle.cm_one_iff.mp
    have e : f (cm a (cj a t)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_singleton _))
    simpa only [cm, cj, map_inv, map_mul] using e
  have hfi : L.FiniteIndex := finiteIndex_iff_finite_quotient.mpr fL
  suffices eq : L = K G from ⟨eq, eq ▸ hfi⟩
  refine le_antisymm (normalClosure_le_normal (Set.singleton_subset_iff.mpr ?_)) (K_le L)
  apply mem_K_iff_normal.mpr
  intro N _ _
  let f := QuotientGroup.mk' N
  have hf := five_of_surjective h f (QuotientGroup.mk'_surjective N)
  have e := twist_finite_row hf (f a) (f t) k (twistTest_map f H)
  apply (QuotientGroup.eq_one_iff _).mp
  change f (cm a (cj a t)) = 1
  simpa only [cm, cj, map_mul, map_inv] using Triangle.cm_one_iff.mpr e

/-- For any generating pair `⟨a, t⟩ = ⊤` of an exponent-5 group `G` with `TwistTest a t k`
(including `G_{tw2}^+` at `k = 2` and `G_{tw2}^-` at `k = -2`), the finite residual `K G` is
perfect and equals the derived subgroup `⁅Normalizer.N t a, Normalizer.N t a⁆` of the row. -/
theorem twist_row_derived {G : Type u} [Group G] (h : Five G) {a t : G}
    (gen : closure ({a, t} : Set G) = ⊤) (k : ℤ) (H : TwistTest a t k) :
    ⁅Normalizer.N t a, Normalizer.N t a⁆ = K G ∧ Group.IsPerfect (K G) := by
  obtain ⟨_, _⟩ := twist_normal_generator h gen k H
  have _ : Group.FG G := Group.fg_iff.mpr ⟨_, gen, by simp⟩
  have kperf := perfect (B := G) h
  have _ : (Normalizer.N t a).FiniteIndex := Normalizer.finiteN h t a (by rwa [Set.pair_comm])
  refine ⟨le_antisymm ?_ ?_, kperf⟩
  · let f := QuotientGroup.mk' (K G)
    have hf := five_of_surjective h f (QuotientGroup.mk'_surjective (K G))
    have z := Fibonacci.commuting_row hf (twist_finite_row hf (f a) (f t) k (twistTest_map f H))
    have eq : (Normalizer.N t a).map f = Normalizer.N (f t) (f a) := by
      simp only [Normalizer.N, MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton,
        Normalizer.b, Normalizer.c, Normalizer.f, Normalizer.e, cj, map_inv, map_mul, map_pow]
    have r : f.ker = K G := QuotientGroup.ker_mk' _
    rw [← r, ← Subgroup.map_eq_bot_iff, Subgroup.map_commutator, eq,
      Subgroup.commutator_eq_bot_iff_le_centralizer]
    intro x hx y hy
    exact congrArg Subtype.val (z.is_comm.comm (⟨y, hy⟩ : Normalizer.N (f t) (f a)) ⟨x, hx⟩)
  · rw [← Subgroup.commutator_eq_self (H := K G)]
    exact commutator_mono (K_le _) (K_le _)

/-- Under `TwistTest a t k` in any group `G` of exponent dividing five, `twistSub a t k` is
finite (abelian 2-generated of exponent dividing five). -/
theorem twistSub_finite_of_test {G : Type u} [Group G] (five : Five G) {a t : G} {k : ℤ}
    (hT : TwistTest a t k) :
    Finite (twistSub a t k) := by
  let w0 : G := cj a t * a ^ k * (cj a (t ^ 2))⁻¹
  let S : Set G := {a, w0}
  have hcomm_S : ∀ x ∈ S, ∀ y ∈ S, Commute x y := by
    intro x hx y hy
    rcases Set.mem_insert_iff.mp hx with hxa | hxw <;>
      rcases Set.mem_insert_iff.mp hy with hya | hyw
    · rw [hxa, hya]
    · rw [hxa, Set.mem_singleton_iff.mp hyw]
      exact hT
    · rw [Set.mem_singleton_iff.mp hxw, hya]
      exact hT.symm
    · rw [Set.mem_singleton_iff.mp hxw, Set.mem_singleton_iff.mp hyw]
  have hcomm_left : ∀ x ∈ S, ∀ y ∈ twistSub a t k, Commute x y := by
    intro x hx y hy
    induction hy using Subgroup.closure_induction with
    | mem z hz => exact hcomm_S x hx z hz
    | one => exact Commute.one_right x
    | mul u v _ _ hu hv => exact hu.mul_right hv
    | inv u _ hu => exact hu.inv_right
  have hcomm_all : ∀ x ∈ twistSub a t k, ∀ y ∈ twistSub a t k, Commute x y := by
    intro x hx y hy
    induction hx using Subgroup.closure_induction with
    | mem z hz => exact hcomm_left z hz y hy
    | one => exact Commute.one_left y
    | mul u v _ _ hu hv => exact hu.mul_left hv
    | inv u _ hu => exact hu.inv_left
  have ab : IsMulCommutative (twistSub a t k) :=
    isMulCommutative_iff.mpr fun x y ↦ Subtype.ext (hcomm_all x.val x.property y.val y.property)
  let _ : CommGroup (twistSub a t k) :=
    Group.commGroupOfCenterEqTop (center_eq_top_iff.mpr ab)
  have _ : Group.FG (twistSub a t k) := by
    rw [Group.fg_iff]
    have hmem_sub : ∀ (z : G) (hz : z ∈ twistSub a t k),
        (⟨z, hz⟩ : twistSub a t k) ∈ closure (Subtype.val ⁻¹' S) := by
      intro z hz
      induction hz using Subgroup.closure_induction with
      | mem x hx => exact subset_closure hx
      | one => exact one_mem _
      | mul x y _ _ hx hy => exact mul_mem hx hy
      | inv x _ hx => exact inv_mem hx
    refine ⟨Subtype.val ⁻¹' S, top_unique fun ⟨z, hz⟩ _ ↦ hmem_sub z hz, ?_⟩
    exact Set.Finite.preimage Subtype.val_injective.injOn (by simp [S])
  exact CommGroup.finite_of_fg_isMulTorsion _
    ((torsion_of_five five).subgroup _)

/-- **Exact `5^5 = 3125` Order Bound for Commuting Adjacent Exponent-Five Rows:**
In any group `G` of exponent dividing five, `Commute a (cj a t)` implies `Finite (closure {a, t})`
and `Nat.card (closure {a, t}) ≤ 3125`. -/
theorem commuting_row_card_le_3125 {G : Type u} [Group G] (five : Five G) {a t : G}
    (hcomm : Commute a (cj a t)) :
    Finite (closure ({a, t} : Set G)) ∧ Nat.card (closure ({a, t} : Set G)) ≤ 3125 := by
  let a0 := a
  let a1 := cj a t
  let a2 := cj a (t ^ 2)
  let a3 := cj a (t ^ 3)
  let a4 := cj a (t ^ 4)
  have hrow := Fibonacci.commuting_row five hcomm
  have hmem0 : a0 ∈ Normalizer.N t a := subset_closure (by simp [a0])
  have hmem1 : a1 ∈ Normalizer.N t a := subset_closure (by simp [Normalizer.b, a1])
  have hmem2 : a2 ∈ Normalizer.N t a := subset_closure (by simp [Normalizer.c, a2])
  have hmem3 : a3 ∈ Normalizer.N t a := subset_closure (by simp [Normalizer.f, a3])
  have hN_comm : ∀ x ∈ Normalizer.N t a, ∀ y ∈ Normalizer.N t a, x * y = y * x := by
    intro x hx y hy
    exact congrArg Subtype.val (hrow.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
  have hc01 : Commute a0 a1 := hN_comm a0 hmem0 a1 hmem1
  have hc02 : Commute a0 a2 := hN_comm a0 hmem0 a2 hmem2
  have hc03 : Commute a0 a3 := hN_comm a0 hmem0 a3 hmem3
  have hc12 : Commute a1 a2 := hN_comm a1 hmem1 a2 hmem2
  have hc13 : Commute a1 a3 := hN_comm a1 hmem1 a3 hmem3
  have hc23 : Commute a2 a3 := hN_comm a2 hmem2 a3 hmem3
  have hnorm : a0 * a1 * a2 * a3 * a4 = 1 := by
    calc
      a0 * a1 * a2 * a3 * a4 = (a * t⁻¹) ^ 5 * t ^ 5 := by
        unfold a0 a1 a2 a3 a4 cj
        simp only [pow_succ, pow_zero, one_mul]
        group
      _ = 1 := by rw [five, five, one_mul]
  have ha4_eq : a4 = a0 ^ 4 * a1 ^ 4 * a2 ^ 4 * a3 ^ 4 := by
    have hinv_g (g : G) : g⁻¹ = g ^ 4 := by
      apply (eq_inv_of_mul_eq_one_right _).symm
      rw [← pow_succ']
      exact five g
    have h1 : a4 = (a0 * a1 * a2 * a3)⁻¹ := eq_inv_of_mul_eq_one_right hnorm
    rw [h1, hinv_g]
    -- Since a0, a1, a2, a3 commute pairwise, (a0 * a1 * a2 * a3)^4 = a0^4 * a1^4 * a2^4 * a3^4
    have hc_01_2 : Commute (a0 * a1) a2 := hc02.mul_left hc12
    have hc_012_3 : Commute (a0 * a1 * a2) a3 := (hc03.mul_left hc13).mul_left hc23
    rw [hc_012_3.mul_pow, hc_01_2.mul_pow, hc01.mul_pow]
  have hres (g : G) (n : ℕ) : ∃ i : Fin 5, g ^ n = g ^ i.val := by
    refine ⟨⟨n % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
    change g ^ n = g ^ (n % 5)
    calc
      g ^ n = g ^ (n % 5 + 5 * (n / 5)) := by rw [Nat.mod_add_div]
      _ = g ^ (n % 5) := by rw [pow_add, pow_mul, five, one_pow, mul_one]
  let Slots5 := Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5
  let eval : Slots5 → G := fun (i0, i1, i2, i3, l) ↦
    a0 ^ i0.val * a1 ^ i1.val * a2 ^ i2.val * a3 ^ i3.val * t ^ l.val
  let P (x : G) : Prop := ∃ s : Slots5, x = eval s
  have hP_mul_a0 : ∀ x, P x → P (a0 * x) := by
    rintro _ ⟨⟨i0, i1, i2, i3, l⟩, rfl⟩
    obtain ⟨j0, hj0⟩ := hres a0 (1 + i0.val)
    refine ⟨(j0, i1, i2, i3, l), ?_⟩
    dsimp [eval]
    rw [← hj0, pow_add, pow_one]
    simp only [mul_assoc]
  have hP_mul_row : ∀ i0 i1 i2 i3 j0 j1 j2 j3 l : Fin 5,
      ∃ k0 k1 k2 k3 : Fin 5,
        (a0 ^ i0.val * a1 ^ i1.val * a2 ^ i2.val * a3 ^ i3.val) *
        (a0 ^ j0.val * a1 ^ j1.val * a2 ^ j2.val * a3 ^ j3.val * t ^ l.val) =
        eval (k0, k1, k2, k3, l) := by
    intro i0 i1 i2 i3 j0 j1 j2 j3 l
    obtain ⟨k0, hk0⟩ := hres a0 (i0.val + j0.val)
    obtain ⟨k1, hk1⟩ := hres a1 (i1.val + j1.val)
    obtain ⟨k2, hk2⟩ := hres a2 (i2.val + j2.val)
    obtain ⟨k3, hk3⟩ := hres a3 (i3.val + j3.val)
    refine ⟨k0, k1, k2, k3, ?_⟩
    dsimp [eval]
    rw [← hk0, ← hk1, ← hk2, ← hk3, pow_add, pow_add, pow_add, pow_add]
    have hswap1 : a3 ^ i3.val * a0 ^ j0.val = a0 ^ j0.val * a3 ^ i3.val :=
      (hc03.pow_pow j0.val i3.val).symm
    have hswap2 : a2 ^ i2.val * a0 ^ j0.val = a0 ^ j0.val * a2 ^ i2.val :=
      (hc02.pow_pow j0.val i2.val).symm
    have hswap3 : a1 ^ i1.val * a0 ^ j0.val = a0 ^ j0.val * a1 ^ i1.val :=
      (hc01.pow_pow j0.val i1.val).symm
    have hswap4 : a3 ^ i3.val * a1 ^ j1.val = a1 ^ j1.val * a3 ^ i3.val :=
      (hc13.pow_pow j1.val i3.val).symm
    have hswap5 : a2 ^ i2.val * a1 ^ j1.val = a1 ^ j1.val * a2 ^ i2.val :=
      (hc12.pow_pow j1.val i2.val).symm
    have hswap6 : a3 ^ i3.val * a2 ^ j2.val = a2 ^ j2.val * a3 ^ i3.val :=
      (hc23.pow_pow j2.val i3.val).symm
    -- Commute j0 past (i1, i2, i3), j1 past (i2, i3), j2 past i3
    calc
      (a0 ^ i0.val * a1 ^ i1.val * a2 ^ i2.val * a3 ^ i3.val) *
        (a0 ^ j0.val * a1 ^ j1.val * a2 ^ j2.val * a3 ^ j3.val * t ^ l.val)
        = a0 ^ i0.val * a1 ^ i1.val * a2 ^ i2.val * (a3 ^ i3.val * a0 ^ j0.val) *
          (a1 ^ j1.val * a2 ^ j2.val * a3 ^ j3.val * t ^ l.val) := by group
      _ = a0 ^ i0.val * a1 ^ i1.val * (a2 ^ i2.val * a0 ^ j0.val) * a3 ^ i3.val *
          (a1 ^ j1.val * a2 ^ j2.val * a3 ^ j3.val * t ^ l.val) := by rw [hswap1]; group
      _ = a0 ^ i0.val * (a1 ^ i1.val * a0 ^ j0.val) * a2 ^ i2.val * a3 ^ i3.val *
          (a1 ^ j1.val * a2 ^ j2.val * a3 ^ j3.val * t ^ l.val) := by rw [hswap2]; group
      _ = a0 ^ i0.val * a0 ^ j0.val * a1 ^ i1.val * a2 ^ i2.val * (a3 ^ i3.val * a1 ^ j1.val) *
          (a2 ^ j2.val * a3 ^ j3.val * t ^ l.val) := by rw [hswap3]; group
      _ = a0 ^ i0.val * a0 ^ j0.val * a1 ^ i1.val * (a2 ^ i2.val * a1 ^ j1.val) * a3 ^ i3.val *
          (a2 ^ j2.val * a3 ^ j3.val * t ^ l.val) := by rw [hswap4]; group
      _ = a0 ^ i0.val * a0 ^ j0.val * a1 ^ i1.val * a1 ^ j1.val * a2 ^ i2.val *
          (a3 ^ i3.val * a2 ^ j2.val) * (a3 ^ j3.val * t ^ l.val) := by rw [hswap5]; group
      _ = (a0 ^ i0.val * a0 ^ j0.val) * (a1 ^ i1.val * a1 ^ j1.val) *
          (a2 ^ i2.val * a2 ^ j2.val) * (a3 ^ i3.val * a3 ^ j3.val) * t ^ l.val := by
            rw [hswap6]; group
  -- Show t⁻¹ * (a0^i0 * a1^i1 * a2^i2 * a3^i3) * t ∈ row span of (a0..a3)
  have ht_conj_row : ∀ i0 i1 i2 i3 : Fin 5, ∃ r0 r1 r2 r3 : Fin 5,
      cj (a0 ^ i0.val * a1 ^ i1.val * a2 ^ i2.val * a3 ^ i3.val) t =
      a0 ^ r0.val * a1 ^ r1.val * a2 ^ r2.val * a3 ^ r3.val := by
    intro i0 i1 i2 i3
    have hcj_mul (u v : G) : cj (u * v) t = cj u t * cj v t := by unfold cj; group
    have hcj_pow (u : G) (n : ℕ) : cj (u ^ n) t = (cj u t) ^ n := by
      induction n with
      | zero => simp [cj]
      | succ n ih => rw [pow_succ, hcj_mul, ih, pow_succ]
    have hs0 : cj a0 t = a1 := rfl
    have hs1 : cj a1 t = a2 := by unfold a1 a2 cj; rw [pow_two]; group
    have hs2 : cj a2 t = a3 := by unfold a2 a3 cj; simp only [pow_succ, pow_zero, one_mul]; group
    have hs3 : cj a3 t = a4 := by unfold a3 a4 cj; simp only [pow_succ, pow_zero, one_mul]; group
    have hexp : cj (a0 ^ i0.val * a1 ^ i1.val * a2 ^ i2.val * a3 ^ i3.val) t =
        (a0 ^ (0 : Fin 5).val * a1 ^ i0.val * a2 ^ i1.val * a3 ^ i2.val) *
        (a4 ^ i3.val * t ^ (0 : Fin 5).val) := by
      rw [hcj_mul, hcj_mul, hcj_mul, hcj_pow, hcj_pow, hcj_pow, hcj_pow, hs0, hs1, hs2, hs3]
      simp [pow_zero]
    have ha4_pow : ∃ q0 q1 q2 q3 : Fin 5,
        a4 ^ i3.val * t ^ (0 : Fin 5).val = eval (q0, q1, q2, q3, 0) := by
      obtain ⟨q0, hq0⟩ := hres a0 (4 * i3.val)
      obtain ⟨q1, hq1⟩ := hres a1 (4 * i3.val)
      obtain ⟨q2, hq2⟩ := hres a2 (4 * i3.val)
      obtain ⟨q3, hq3⟩ := hres a3 (4 * i3.val)
      refine ⟨q0, q1, q2, q3, ?_⟩
      dsimp [eval]
      rw [ha4_eq, ← hq0, ← hq1, ← hq2, ← hq3]
      have hc_01_2 : Commute (a0 ^ 4 * a1 ^ 4) (a2 ^ 4) :=
        (hc02.pow_pow 4 4).mul_left (hc12.pow_pow 4 4)
      have hc_012_3 : Commute (a0 ^ 4 * a1 ^ 4 * a2 ^ 4) (a3 ^ 4) :=
        ((hc03.pow_pow 4 4).mul_left (hc13.pow_pow 4 4)).mul_left (hc23.pow_pow 4 4)
      rw [hc_012_3.mul_pow, hc_01_2.mul_pow, (hc01.pow_pow 4 4).mul_pow,
        ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    obtain ⟨q0, q1, q2, q3, hq⟩ := ha4_pow
    rw [hexp, hq]
    dsimp [eval]
    obtain ⟨r0, r1, r2, r3, hr⟩ := hP_mul_row 0 i0 i1 i2 q0 q1 q2 q3 0
    refine ⟨r0, r1, r2, r3, ?_⟩
    have hr' := hr
    dsimp [eval] at hr'
    simpa [pow_zero] using hr'
  have hP_mul_t_right : ∀ x, P x → P (x * t) := by
    rintro _ ⟨⟨i0, i1, i2, i3, l⟩, rfl⟩
    obtain ⟨l', hl'⟩ := hres t (l.val + 1)
    refine ⟨(i0, i1, i2, i3, l'), ?_⟩
    dsimp [eval]
    rw [mul_assoc _ (t ^ l.val) t, ← pow_succ, hl']
  have hP_mul_a_right : ∀ x, P x → P (x * a0) := by
    rintro _ ⟨⟨i0, i1, i2, i3, l⟩, rfl⟩
    -- Move a0 across t^l using t^l * a0 = cj a0 (t^(5 - l)) * t^l
    have hshift : ∀ m : ℕ, ∃ j0 j1 j2 j3 : Fin 5,
        t ^ m * a0 = (a0 ^ j0.val * a1 ^ j1.val * a2 ^ j2.val * a3 ^ j3.val) * t ^ m := by
      intro m
      induction m with
      | zero =>
        refine ⟨1, 0, 0, 0, ?_⟩
        simp
      | succ m ih =>
        obtain ⟨j0, j1, j2, j3, hj⟩ := ih
        -- Need t^(m+1) * a0 = t * (t^m * a0) = t * row * t^m
        -- Better: conjugate by t⁴ = t⁻¹! t * u = cj u (t^4) * t!
        have hinv_t : t = (t ^ 4)⁻¹ := by
          apply eq_inv_of_mul_eq_one_left
          rw [← pow_succ']
          exact five t
        -- Wait: 4 steps of ht_conj_row gives conjugation by t^4!
        obtain ⟨c0, c1, c2, c3, hc1⟩ := ht_conj_row j0 j1 j2 j3
        obtain ⟨d0, d1, d2, d3, hc2⟩ := ht_conj_row c0 c1 c2 c3
        obtain ⟨e0, e1, e2, e3, hc3⟩ := ht_conj_row d0 d1 d2 d3
        obtain ⟨f0, f1, f2, f3, hc4⟩ := ht_conj_row e0 e1 e2 e3
        refine ⟨f0, f1, f2, f3, ?_⟩
        have hstep4 : t * (a0 ^ j0.val * a1 ^ j1.val * a2 ^ j2.val * a3 ^ j3.val) =
            (a0 ^ f0.val * a1 ^ f1.val * a2 ^ f2.val * a3 ^ f3.val) * t := by
          have h4 :
              cj (cj (cj (cj (a0 ^ j0.val * a1 ^ j1.val * a2 ^ j2.val * a3 ^ j3.val) t) t) t) t =
              a0 ^ f0.val * a1 ^ f1.val * a2 ^ f2.val * a3 ^ f3.val := by
            rw [hc1, hc2, hc3, hc4]
          have h5t : t ^ 5 = 1 := five t
          calc
            t * (a0 ^ j0.val * a1 ^ j1.val * a2 ^ j2.val * a3 ^ j3.val)
              = (t ^ 5)⁻¹ * t *
                  (a0 ^ j0.val * a1 ^ j1.val * a2 ^ j2.val * a3 ^ j3.val) *
                  t ^ 4 * (t ^ 4)⁻¹ := by
                  rw [h5t]; group
            _ = cj (cj (cj (cj (a0 ^ j0.val * a1 ^ j1.val * a2 ^ j2.val * a3 ^ j3.val) t) t) t) t *
                ((t ^ 4)⁻¹) := by
                  unfold cj
                  simp only [pow_succ, pow_zero, one_mul]
                  group
            _ = (a0 ^ f0.val * a1 ^ f1.val * a2 ^ f2.val * a3 ^ f3.val) * t := by
                  rw [h4, ← hinv_t]
        calc
          t ^ (m + 1) * a0 = t * (t ^ m * a0) := by rw [pow_succ']; group
          _ = t * (a0 ^ j0.val * a1 ^ j1.val * a2 ^ j2.val * a3 ^ j3.val) * t ^ m := by
                rw [hj]; group
          _ = (a0 ^ f0.val * a1 ^ f1.val * a2 ^ f2.val * a3 ^ f3.val) * t ^ (m + 1) := by
                rw [hstep4, pow_succ']; group
    obtain ⟨j0, j1, j2, j3, hj⟩ := hshift l.val
    obtain ⟨k0, k1, k2, k3, hk⟩ := hP_mul_row i0 i1 i2 i3 j0 j1 j2 j3 l
    refine ⟨(k0, k1, k2, k3, l), ?_⟩
    calc
      eval (i0, i1, i2, i3, l) * a0
        = (a0 ^ i0.val * a1 ^ i1.val * a2 ^ i2.val * a3 ^ i3.val) * (t ^ l.val * a0) := by
            dsimp [eval]; group
      _ = (a0 ^ i0.val * a1 ^ i1.val * a2 ^ i2.val * a3 ^ i3.val) *
          (a0 ^ j0.val * a1 ^ j1.val * a2 ^ j2.val * a3 ^ j3.val * t ^ l.val) := by
            rw [hj]
      _ = eval (k0, k1, k2, k3, l) := hk
  -- Closure under multiplication on the right by all elements in closure {a, t}
  let Q (y : G) : Prop := ∀ x, P x → P (x * y)
  have hQ_all : ∀ y ∈ closure ({a, t} : Set G), Q y := by
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem z hz =>
      rcases Set.mem_insert_iff.mp hz with rfl | hzt
      · exact hP_mul_a_right
      · rcases Set.mem_singleton_iff.mp hzt with rfl
        exact hP_mul_t_right
    | one =>
      intro x hx
      simpa using hx
    | mul u v _ _ hu hv =>
      intro x hx
      rw [← mul_assoc]
      exact hv (x * u) (hu x hx)
    | inv u _ hu =>
      intro x hx
      have hu_inv : u⁻¹ = u * u * u * u := by
        apply (eq_inv_of_mul_eq_one_left _).symm
        simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using five u
      rw [hu_inv, ← mul_assoc, ← mul_assoc, ← mul_assoc]
      exact hu _ (hu _ (hu _ (hu x hx)))
  have hP1 : P 1 := ⟨(0, 0, 0, 0, 0), by simp [eval]⟩
  let C := closure ({a, t} : Set G)
  have hex : ∀ z : C, ∃ s : Slots5, eval s = z.val := by
    intro z
    obtain ⟨s, hs⟩ := hQ_all z.val z.property 1 hP1
    exact ⟨s, (one_mul z.val).symm.trans hs |>.symm⟩
  choose idx hidx using hex
  have hinj : Function.Injective idx := by
    intro x y hxy
    apply Subtype.ext
    rw [← hidx x, ← hidx y, hxy]
  refine ⟨Finite.of_injective idx hinj, ?_⟩
  calc
    Nat.card C ≤ Nat.card Slots5 := Nat.card_le_card_of_injective idx hinj
    _ = Fintype.card Slots5 := Nat.card_eq_fintype_card
    _ = 3125 := by simp [Slots5, Fintype.card_prod, Fintype.card_fin]

/-- **Relative-Index Finiteness and `3125` Order Reduction for Arbitrary Twist Offset `k : ℤ`:**
In any group `G` of exponent dividing five satisfying `TwistTest a t k`, if `twistSub a t k` has
finite relative index in `Normalizer.N t a`, then `Commute a (cj a t)`, `Finite (closure {a, t})`,
and `Nat.card (closure {a, t}) ≤ 3125`. -/
theorem twist_commute_and_finite_of_relIndex {G : Type u} [Group G] (five : Five G)
    {a t : G} {k : ℤ} (hT : TwistTest a t k)
    (hrel : (twistSub a t k).IsFiniteRelIndex (Normalizer.N t a)) :
    Commute a (cj a t) ∧
      Finite (closure ({a, t} : Set G)) ∧
      Nat.card (closure ({a, t} : Set G)) ≤ 3125 := by
  let K0 := closure ({a, t} : Set G)
  let aK : K0 := ⟨a, subset_closure (by simp)⟩
  let tK : K0 := ⟨t, subset_closure (by simp)⟩
  have hfiveK : Five K0 := fun g ↦ Subtype.ext (five g.val)
  have hgenK : closure ({aK, tK} : Set K0) = ⊤ := by
    have hmem_K : ∀ (z : G) (hz : z ∈ K0),
        (⟨z, hz⟩ : K0) ∈ closure ({aK, tK} : Set K0) := by
      intro z hz
      induction hz using Subgroup.closure_induction with
      | mem x hx =>
        rcases Set.mem_insert_iff.mp hx with hxa | hxt
        · have heq : (⟨x, subset_closure hx⟩ : K0) = aK := Subtype.ext hxa
          rw [heq]
          exact subset_closure (by simp)
        · have heq : (⟨x, subset_closure hx⟩ : K0) = tK :=
            Subtype.ext (Set.mem_singleton_iff.mp hxt)
          rw [heq]
          exact subset_closure (by simp)
      | one => exact one_mem _
      | mul u v _ _ hu hv => exact mul_mem hu hv
      | inv u _ hu => exact inv_mem hu
    exact top_unique fun ⟨z, hz⟩ _ ↦ hmem_K z hz
  have htestK : TwistTest aK tK k := by
    apply Subtype.ext
    exact hT
  have hN_map : (Normalizer.N tK aK).map K0.subtype = Normalizer.N t a := by
    simp only [Normalizer.N, MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton,
      Normalizer.b, Normalizer.c, Normalizer.f, Normalizer.e, cj, map_mul, map_inv, map_pow]
    rfl
  have hH_map : (twistSub aK tK k).map K0.subtype = twistSub a t k := by
    simp only [twistSub, MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton,
      cj, map_mul, map_inv, map_pow, map_zpow]
    rfl
  have hcomap_H : (twistSub a t k).comap K0.subtype = twistSub aK tK k := by
    rw [← hH_map]
    exact Subgroup.comap_map_eq_self_of_injective K0.subtype_injective _
  have hcomap_N : (Normalizer.N t a).comap K0.subtype = Normalizer.N tK aK := by
    rw [← hN_map]
    exact Subgroup.comap_map_eq_self_of_injective K0.subtype_injective _
  have hrelK : (twistSub aK tK k).IsFiniteRelIndex (Normalizer.N tK aK) := by
    rw [← hcomap_H, ← hcomap_N]
    refine ⟨fun h0 ↦ ?_⟩
    rw [Subgroup.relIndex_comap, hcomap_N, hN_map] at h0
    exact hrel.relIndex_ne_zero h0
  have hN_fi : (Normalizer.N tK aK).FiniteIndex :=
    Normalizer.finiteN hfiveK tK aK (by rwa [Set.pair_comm])
  have hH_fi : (twistSub aK tK k).FiniteIndex :=
    isFiniteRelIndex_top_iff.mp (hrelK.trans (isFiniteRelIndex_top_iff.mpr hN_fi))
  have _ : Finite (twistSub aK tK k) := twistSub_finite_of_test hfiveK htestK
  have _ : Finite K0 :=
    (finite_iff_finite_and_finiteIndex (twistSub aK tK k)).mpr ⟨inferInstance, hH_fi⟩
  have hcommK : Commute aK (cj aK tK) := twist_finite_row hfiveK aK tK k htestK
  have hcomm : Commute a (cj a t) := congrArg Subtype.val hcommK
  obtain ⟨hfin, hcard⟩ := commuting_row_card_le_3125 five hcomm
  exact ⟨hcomm, hfin, hcard⟩

/-- For *any* generating pair `⟨a, t⟩ = ⊤` of an exponent-five group `G` satisfying
`TwistTest a t k` (including `G_{tw2}^+` and `G_{tw2}^-`), the largest finite quotient `G ⧸ K G`
has cardinality dividing / at most `3125 = 5^5`. -/
theorem twist_quotient_K_card_le_3125 {G : Type u} [Group G] (five : Five G) {a t : G}
    (gen : closure ({a, t} : Set G) = ⊤) (k : ℤ) (hT : TwistTest a t k) :
    Finite (G ⧸ K G) ∧ Nat.card (G ⧸ K G) ≤ 3125 := by
  obtain ⟨_, hfi⟩ := twist_normal_generator five gen k hT
  have _ : Finite (G ⧸ K G) := finiteIndex_iff_finite_quotient.mp hfi
  let f := QuotientGroup.mk' (K G)
  have sur := QuotientGroup.mk'_surjective (K G)
  have hf := five_of_surjective five f sur
  have hgenQ : closure ({f a, f t} : Set (G ⧸ K G)) = ⊤ := generated_of_surjective gen f sur
  have hcommQ : Commute (f a) (cj (f a) (f t)) :=
    twist_finite_row hf (f a) (f t) k (twistTest_map f hT)
  obtain ⟨_, hcard⟩ := commuting_row_card_le_3125 hf hcommQ
  have htop_card : Nat.card (⊤ : Subgroup (G ⧸ K G)) = Nat.card (G ⧸ K G) :=
    Nat.card_congr Subgroup.topEquiv.toEquiv
  rw [hgenQ, htop_card] at hcard
  exact ⟨inferInstance, hcard⟩

end OffsetTwistRow

#print axioms shiftFin5_apply
#print axioms shiftFin5_symm_apply
#print axioms shiftFin5_inv_pow_apply
#print axioms fin5_perm_level1_classification
#print axioms isFiveCycleOn_pow_five
#print axioms maps_range_of_isFiveCycleOn_level1
#print axioms commute_of_isFiveCycleOn_level1
#print axioms commute_of_isSingleFiveCycle_level1
#print axioms row_commute_of_isSingleFiveCycle_level1
#print axioms perm_hom_commute_of_isSingleFiveCycle
#print axioms twist_finite_row
#print axioms twist_normal_generator
#print axioms twist_row_derived
#print axioms twistSub_finite_of_test
#print axioms commuting_row_card_le_3125
#print axioms twist_commute_and_finite_of_relIndex
#print axioms twist_quotient_K_card_le_3125

end Burnside5.Burnside.InfinitePermAndTwistRow
