-- gemini-6135, #178, #183
import Burnside5.Core.EdgeCollapse
import Burnside5.Core.Single
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Solvable
import TwistTwoResidualAndQuotients

/-!
Machine-checked Lean 4 formalization of the end-to-end graded 5-row tower, pointed radius-2 coset
separation equivalence, direct-limit ball-injectivity criterion, uniform radial-expansion
(`1 ≤ b_max < f_min`) exponential sphere-growth theorem, and solvable-quotient `3125` ceiling for
`TwistGroup k` (`G_{tw2}^+ = TwistGroup 2`, `G_{tw2}^- = TwistGroup (-2)`) and `B(2,5)` (#178):

1. **5-Row Step-Norm Identity, Row Shift Invariance, Abelian Basepoint Subgroup, and Pointed
   Radius-2 Coset Separation Equivalence
   (`rowStepNorm_eq_pow_five_mul`, `rowStepNorm_eq_pow_five_of_pow_five`,
   `rowStepNorm_eq_one_of_five`, `twistTest_row_shift`, `commute_left_of_mem_twistSub`,
   `twistSub_commute`, `finite_pair_of_commute_self_adj_cm`, `twistGroup_finite_iff_coset_eq`,
   `twistGroup_infinite_iff_coset_sep`, `free_infinite_of_twistGroup_coset_sep`):**
   - Proves in *any* group `G` that `∏_{j=0}^4 r^(u^(j s)) = (r * (u^s)⁻¹)^5 * (u^s)^5`, reducing to
     `(r * (u^s)⁻¹)^5` whenever `u^5 = 1` and to `1` under `Five G`.
   - Proves `TwistTest a u k → TwistTest (cj a (u^m)) u k` for all `m : ℕ` and mutual commutativity
     of all elements in `twistSub a u k = ⟨a, w_k⟩`.
   - Proves via two applications of `Burnside.Single.adjacent` that for *every* integer offset
     `k : ℤ` (with **zero** restriction on `k`), `Commute a (cm a (cj a u))` forces
     `Finite (closure {a, u})`, yielding the unconditional radius-2 pointed coset equivalence
     `¬ Finite (TwistGroup k) ↔
       (((twistA k)⁻¹ * cj (twistA k) (twistU k) : TwistGroup k) :
         TwistGroup k ⧸ twistSub (twistA k) (twistU k) k) ≠
       ((cj (twistA k) (twistU k) : TwistGroup k) :
         TwistGroup k ⧸ twistSub (twistA k) (twistU k) k)`,
     and bridging radius-2 coset separation directly to `¬ Finite Burnside.Free.B`.

2. **Direct-Limit Graded Tower Persistence and Inductive Ball-to-Ball Injectivity Criterion
   (`stageSub_mono`, `mem_limitSub_iff`, `limit_coset_ne_iff_forall_stage`,
   `stage_coset_ne_of_step_ball_injective`, `limit_coset_ne_of_step_ball_injective`,
   `twistGroup_infinite_of_graded_tower_injective`, `free_infinite_of_graded_tower_injective`):**
   - For any group `F`, basepoint generator set `H₀ : Set F`, and monotone relator chain
     `S : ℕ → Set F`, proves the exact directed-union identity
     `g ∈ closure (H₀ ∪ normalClosure (⋃ m, S m)) ↔
       ∃ m : ℕ, g ∈ closure (H₀ ∪ normalClosure (S m))`.
   - Deduces that if `x, y ∈ B m` are separated at stage `0` and each stage transition
     `F ⧸ stageSub H₀ S m → F ⧸ stageSub H₀ S (m + 1)` is injective on the image of `B m`, then
     `x` and `y` remain separated in `F ⧸ limitSub H₀ S`; applied along any homomorphism
     `π : F →* TwistGroup k` sending `(a₀, u₀) ↦ (twistA k, twistU k)` with
     `π.ker ≤ normalClosure (⋃ m, S m)`, this implies `¬ Finite (TwistGroup k)` and
     `¬ Finite Burnside.Free.B`.

3. **Uniform Radial Expansion (`1 ≤ b_max < f_min`), Exponential Sphere Growth, and Pointed-Graph
   Infinitude
   (`infinite_of_nonempty_disjoint_spheres`, `sphere_card_step_of_radial_bounds`,
   `sphere_card_exponential_of_radial_bounds`, `sphere_card_unbounded_of_radial_expansion`,
   `twistGroup_infinite_of_radial_expansion`, `free_infinite_of_twistGroup_radial_expansion`):**
   - On any vertex set `V` with finite label set `Lbl`, involutive inverse labels `invLbl`, and
     distance-layered finite spheres `S : ℕ → Finset V`, proves by bipartite `Finset`
     double-counting that forward degree `≥ f_min` and back degree `≤ b_max` imply
     `f_min * (S r).card ≤ b_max * (S (r + 1)).card` and
     `f_min ^ n * (S 1).card ≤ b_max ^ n * (S (n + 1)).card` for all `n : ℕ`.
   - When `1 ≤ b_max < f_min` and `(S 1).Nonempty` (matching the certified stabilized profile
     `b_max = 2 < 6 = f_min`, `|S 1| = 8` on `D_{tw2}^+ / ⟨a₀, w₀⟩`), proves unbounded exponential
     sphere growth `∀ M : ℕ, ∃ n : ℕ, M < (S (n + 1)).card` and `¬ Finite V`, bridging directly to
     `¬ Finite (TwistGroup k)` and `¬ Finite Burnside.Free.B`.

4. **Solvable-Quotient `3125` Ceiling and Non-Solvable Quotient Criterion
   (`twistGroup_solvable_hom_kills_K`, `twistGroup_solvable_hom_range_card_le_3125`,
   `free_infinite_of_twistGroup_hom_card_gt_3125`):**
   - Every homomorphism `f : TwistGroup k →* Q` into *any* solvable group `Q` (finite or infinite)
     annihilates `K (TwistGroup k)` and has finite range of cardinality bounded by `3125`;
     conversely, any group homomorphism out of `TwistGroup k` whose range is infinite or has
     `Nat.card > 3125` immediately implies `¬ Finite (TwistGroup k)` and `¬ Finite Burnside.Free.B`.

5. **Explicit 25-Point `SL₂(𝔽₅)` Stage-0 Permutation Model & Unconditional `hbase` Separation
   (`sl2StageZeroA_pow_five`, `sl2StageZeroU_pow_five`, `sl2StageZero_twistTest`,
   `sl2StageZero_not_commute_conj`, `sl2StageZero_coset_sep`, `stageZero_freeGroup_coset_sep`):**
   - Constructs explicit order-`5` linear permutations `sl2StageZeroA` and `sl2StageZeroU` on
     `V25 = ZMod 5 × ZMod 5` satisfying `TwistTest sl2StageZeroA sl2StageZeroU 2` while separating
     `(A⁻¹ * A^U) H ≠ A^U H`, unconditionally discharging the base-stage separation hypothesis
     `hbase` of `twistGroup_infinite_of_graded_tower_injective` on `FreeGroup (Fin 2)` for stage `0`
     (`S 0 ⊆ {a₀^5, u₀^5, cm a₀ w₂}`).

6. **Universal All-`m` (`∀ m ≥ 1`) Step-Norm `1/5` Overlap & Degree-3 Tight-Triple Obstructions
   (`stepNormStream_eq_of_same_shift_prefix`, `stepNormStream_diff_shift_factor_mismatch_at_m`,
   `no_degree_three_factor_tight_triple`, `no_degree_three_transition_tight_triple`):**
   - Over `*_{i=0}^4 C₅`, proves for *every* period syllable length `m ≥ 1` that same-shift
     step-norm streams agreeing on `m` consecutive syllables coincide everywhere, different-shift
     streams agreeing in factor at `0` land in strictly distinct free factors at `m` (yielding the
     universal `2m / (10m) = 1/5` same-grade piece bound for all `m ≥ 1`), and no three `m`-syllable
     step-norms can ever meet at a degree-`3` factor vertex or degree-`3` transition vertex along
     three `2m`-half-edge rays.

7. **Exact Bipartite Sphere Edge-Conservation & Harmonic Potential Radial-Expansion Infinitude
   (`sphere_weighted_edge_conservation`, `sphere_fwd_sum_eq_back_sum`,
   `sphere_potential_harmonic_conservation`, `sphere_card_eq_sum_harmonic_fwd`,
   `sphere_potential_exponential_growth`, `sphere_card_unbounded_of_harmonic_potential`,
   `twistGroup_infinite_of_harmonic_potential`, `free_infinite_of_twistGroup_harmonic_potential`):**
   - Upgrades `BT3` to exact bipartite weighted flow and edge conservation between arbitrary
     vertex finsets `A, B ⊆ V`. Under the predecessor hypothesis `hback_pos` (`∀ v ∈ B, W v ≠ 0 →
     1 ≤ back(v, A)`), derives the exact rational harmonic potential identity
     `∑ u ∈ A, ∑ l ∈ Fwd(u, B), W (step u l) / back(step u l, A) = ∑ v ∈ B, W v` (and in particular,
     when `∀ v ∈ B, 1 ≤ back(v, A)`,
     `(|B| : ℚ) = ∑ u ∈ A, ∑ l ∈ Fwd(u, B), 1 / back(step u l, A)`).
   - Proves that any potential `W : V → ℚ` (`W ≤ W_max`, `0 < ∑_{S 1} W`) satisfying the
     submartingale / Perron–Frobenius expansion law with `1 < lam` forces exponential growth
     `lam ^ n * ∑_{S 1} W ≤ ∑_{S (n + 1)} W` and unbounded sphere cardinalities — resilient to both
     rare high-`back_deg` vertices and dead-end (`W = 0`) vertices — bridging directly to
     `¬ Finite (TwistGroup k)` and `¬ Finite Burnside.Free.B` (`BT9`).

8. **Stage-1a `Five`-Free Positive-Triple Identities & Graded Single-Relator Control Equivalences
   (`stage1a_positiveTriple`, `stage1a_inverseRowTriple`,
   `stage1a_positiveTriple_of_commute_self_cm`, `finite_pair_of_commute_mark_edge`,
   `twistGroup_finite_iff_commute_mark_edge`, `twistGroup_K_eq_normalClosure_mark_edge`,
   `twistGroup_K_eq_normalClosure_engel_adj`):**
   - Proves for *every* `k : ℤ` (with `[propext, Quot.sound]` only and **without** `Five G` or even
     `a ^ 5 = 1`) that `u ^ 5 = 1`, `TwistTest a u k`, and the four 1-syllable step-norms
     `(a * (u ^ s)⁻¹) ^ 5 = 1` (`s ∈ {1, 2, 3, 4}`) already force both 3-conjugate positive-triple
     relations on `E = cm a (cj a u)`, and simplifies the first positive triple under
     `Commute a E` to `cj E u⁻¹ * E * cj E (cj a u) = 1`.
   - Proves for every `k : ℤ` (zero `native_decide`) that both the 16-letter mark-edge commutator
     `cm E (cj E (cj a u))` and every `n`-step adjacent Engel commutator `adjEngelSeq a (cj a u) n`
     (`n ≥ 1`) individually normally generate `K (TwistGroup k)` (`BT8`/`BT10`).
-/

namespace Burnside5.Burnside.GradedTowerAndRadialInfinitude

open Subgroup Burnside.Residual Burnside.TwistTwoResidualAndQuotients
open scoped commutatorElement

universe u v

/-! ### Section 1: 5-Row Step-Norm Identity and Pointed Radius-2 Coset Separation -/

section RowNormAndRadiusTwo

/-- Five-fold row step-norm `r * r^(u^s) * r^(u^(2s)) * r^(u^(3s)) * r^(u^(4s))`. -/
def rowStepNorm {G : Type u} [Group G] (u r : G) (s : ℕ) : G :=
  r * cj r (u ^ s) * cj r (u ^ (2 * s)) * cj r (u ^ (3 * s)) * cj r (u ^ (4 * s))

/-- Exact free-group factorization of the five-fold step-norm into `(r * (u^s)⁻¹)^5 * (u^s)^5`. -/
theorem rowStepNorm_eq_pow_five_mul {G : Type u} [Group G] (u r : G) (s : ℕ) :
    rowStepNorm u r s = (r * (u ^ s)⁻¹) ^ 5 * (u ^ s) ^ 5 := by
  have h2 : u ^ (2 * s) = u ^ s * u ^ s := by rw [two_mul, pow_add]
  have h3 : u ^ (3 * s) = u ^ s * u ^ s * u ^ s := by
    have : 3 * s = s + s + s := by omega
    rw [this, pow_add, pow_add]
  have h4 : u ^ (4 * s) = u ^ s * u ^ s * u ^ s * u ^ s := by
    have : 4 * s = s + s + s + s := by omega
    rw [this, pow_add, pow_add, pow_add]
  unfold rowStepNorm cj
  rw [h2, h3, h4]
  simp only [pow_succ, pow_zero, one_mul]
  group

/-- Whenever `u ^ 5 = 1`, the five-fold row step-norm equals the single fifth power
`(r * (u^s)⁻¹)^5`. -/
theorem rowStepNorm_eq_pow_five_of_pow_five {G : Type u} [Group G] {u : G} (hu : u ^ 5 = 1)
    (r : G) (s : ℕ) : rowStepNorm u r s = (r * (u ^ s)⁻¹) ^ 5 := by
  have hus5 : (u ^ s) ^ 5 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hu, one_pow]
  rw [rowStepNorm_eq_pow_five_mul, hus5, mul_one]

/-- Under `Five G`, every five-fold row step-norm vanishes identically. -/
theorem rowStepNorm_eq_one_of_five {G : Type u} [Group G] (h5 : Five G) (u r : G) (s : ℕ) :
    rowStepNorm u r s = 1 := by
  rw [rowStepNorm_eq_pow_five_of_pow_five (h5 u), h5]

/-- Conjugating `TwistTest a u k` by `u^m` translates it to the `m`-th row generator
`cj a (u^m)`. -/
theorem twistTest_row_shift {G : Type u} [Group G] {a u : G} {k : ℤ} (hT : TwistTest a u k)
    (m : ℕ) : TwistTest (cj a (u ^ m)) u k := by
  have hcj_mul (x y : G) : cj (x * y) (u ^ m) = cj x (u ^ m) * cj y (u ^ m) := by
    unfold cj; group
  have hcj_inv (x : G) : cj x⁻¹ (u ^ m) = (cj x (u ^ m))⁻¹ := by
    unfold cj; group
  have hcj_zpow (x : G) (z : ℤ) : cj (x ^ z) (u ^ m) = (cj x (u ^ m)) ^ z := by
    let φ : G ≃* G := MulAut.conj ((u ^ m)⁻¹)
    have hφ (w : G) : cj w (u ^ m) = φ w := by
      change cj w (u ^ m) = (u ^ m)⁻¹ * w * ((u ^ m)⁻¹)⁻¹
      unfold cj; group
    rw [hφ, hφ, map_zpow]
  have h1 : cj (cj a u) (u ^ m) = cj (cj a (u ^ m)) u := by
    have hp : u * u ^ m = u ^ m * u := Commute.pow_right (Commute.refl u) m
    have hc (x s t : G) : cj (cj x s) t = cj x (s * t) := by unfold cj; group
    rw [hc, hc, hp]
  have h2 : cj (cj a (u ^ 2)) (u ^ m) = cj (cj a (u ^ m)) (u ^ 2) := by
    have hp : u ^ 2 * u ^ m = u ^ m * u ^ 2 :=
      ((Commute.refl u).pow_left 2).pow_right m
    have hc (x s t : G) : cj (cj x s) t = cj x (s * t) := by unfold cj; group
    rw [hc, hc, hp]
  unfold TwistTest Commute SemiconjBy at hT ⊢
  have hconj := congrArg (fun x ↦ cj x (u ^ m)) hT
  simpa only [hcj_mul, hcj_inv, hcj_zpow, h1, h2] using hconj

/-- Every element of `twistSub a u k = ⟨a, w_k⟩` commutes with `a` under `TwistTest a u k`. -/
theorem commute_left_of_mem_twistSub {G : Type u} [Group G] {a u : G} {k : ℤ}
    (hT : TwistTest a u k) {h : G} (hh : h ∈ twistSub a u k) : Commute a h := by
  induction hh using Subgroup.closure_induction with
  | mem z hz =>
    rcases Set.mem_insert_iff.mp hz with hza | hzw
    · simp [hza]
    · rw [Set.mem_singleton_iff.mp hzw]; exact hT
  | one => exact Commute.one_right a
  | mul _ _ _ _ hx hy => exact hx.mul_right hy
  | inv _ _ hx => exact hx.inv_right

/-- Under `TwistTest a u k`, `twistSub a u k` is a commutative subgroup. -/
theorem twistSub_commute {G : Type u} [Group G] {a u : G} {k : ℤ} (hT : TwistTest a u k)
    {x y : G} (hx : x ∈ twistSub a u k) (hy : y ∈ twistSub a u k) : Commute x y := by
  have hw_comm : ∀ z ∈ twistSub a u k,
      Commute (cj a u * a ^ k * (cj a (u ^ 2))⁻¹) z := fun z hz ↦ by
    induction hz using Subgroup.closure_induction with
    | mem t ht =>
      rcases Set.mem_insert_iff.mp ht with hta | htw
      · rw [hta]; exact hT.symm
      · simp [Set.mem_singleton_iff.mp htw]
    | one => exact Commute.one_right _
    | mul _ _ _ _ h1 h2 => exact h1.mul_right h2
    | inv _ _ h1 => exact h1.inv_right
  induction hx using Subgroup.closure_induction with
  | mem t ht =>
    rcases Set.mem_insert_iff.mp ht with hta | htw
    · rw [hta]; exact commute_left_of_mem_twistSub hT hy
    · rw [Set.mem_singleton_iff.mp htw]; exact hw_comm y hy
  | one => exact Commute.one_left y
  | mul _ _ _ _ h1 h2 => exact h1.mul_left h2
  | inv _ _ h1 => exact h1.inv_left

private theorem card_commuting_pair_finite {G : Type u} [Group G] (h5 : Five G) {x y : G}
    (hxy : Commute x y) : Finite (closure ({x, y} : Set G)) := by
  have hres (g : G) (n : ℕ) : ∃ i : Fin 5, g ^ n = g ^ i.val := by
    refine ⟨⟨n % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
    change g ^ n = g ^ (n % 5)
    calc
      g ^ n = g ^ (n % 5 + 5 * (n / 5)) := by rw [Nat.mod_add_div]
      _ = g ^ (n % 5) := by rw [pow_add, pow_mul, h5, one_pow, mul_one]
  let f : Fin 5 × Fin 5 → G := fun p ↦ x ^ p.1.val * y ^ p.2.val
  let S : Subgroup G :=
    { carrier := Set.range f
      one_mem' := ⟨(0, 0), by simp [f]⟩
      mul_mem' := by
        rintro _ _ ⟨⟨i1, j1⟩, rfl⟩ ⟨⟨i2, j2⟩, rfl⟩
        obtain ⟨i3, hi3⟩ := hres x (i1.val + i2.val)
        obtain ⟨j3, hj3⟩ := hres y (j1.val + j2.val)
        refine ⟨(i3, j3), ?_⟩
        dsimp [f]
        have hswap : x ^ i2.val * y ^ j1.val = y ^ j1.val * x ^ i2.val :=
          (hxy.pow_left i2.val).pow_right j1.val
        rw [← hi3, ← hj3, pow_add, pow_add]
        calc
          (x ^ i1.val * x ^ i2.val) * (y ^ j1.val * y ^ j2.val)
            = x ^ i1.val * (x ^ i2.val * y ^ j1.val) * y ^ j2.val := by group
          _ = x ^ i1.val * (y ^ j1.val * x ^ i2.val) * y ^ j2.val := by rw [hswap]
          _ = (x ^ i1.val * y ^ j1.val) * (x ^ i2.val * y ^ j2.val) := by group
      inv_mem' := by
        rintro _ ⟨⟨i, j⟩, rfl⟩
        refine ⟨(⟨(5 - i.val) % 5, Nat.mod_lt _ (by decide)⟩,
                 ⟨(5 - j.val) % 5, Nat.mod_lt _ (by decide)⟩), ?_⟩
        have hi_eq : x ^ ((5 - i.val) % 5) = x ^ (5 - i.val) := by
          calc
            x ^ ((5 - i.val) % 5)
              = x ^ ((5 - i.val) % 5 + 5 * ((5 - i.val) / 5)) := by
                  rw [pow_add, pow_mul, h5, one_pow, mul_one]
            _ = x ^ (5 - i.val) := by rw [Nat.mod_add_div]
        have hj_eq : y ^ ((5 - j.val) % 5) = y ^ (5 - j.val) := by
          calc
            y ^ ((5 - j.val) % 5)
              = y ^ ((5 - j.val) % 5 + 5 * ((5 - j.val) / 5)) := by
                  rw [pow_add, pow_mul, h5, one_pow, mul_one]
            _ = y ^ (5 - j.val) := by rw [Nat.mod_add_div]
        dsimp [f]
        rw [hi_eq, hj_eq]
        apply eq_inv_of_mul_eq_one_left
        rw [mul_assoc (x ^ (5 - i.val)), ← mul_assoc (y ^ (5 - j.val)),
          (hxy.symm.pow_left (5 - j.val) |>.pow_right i.val).eq,
          mul_assoc, ← pow_add, ← mul_assoc, ← pow_add,
          Nat.sub_add_cancel (Nat.le_of_lt i.isLt),
          Nat.sub_add_cancel (Nat.le_of_lt j.isLt), h5 x, h5 y, one_mul] }
  have hle : closure ({x, y} : Set G) ≤ S := by
    rw [closure_le]
    rintro z (rfl | hzy)
    · exact ⟨(1, 0), by simp [f]⟩
    · rcases Set.mem_singleton_iff.mp hzy with rfl
      exact ⟨(0, 1), by simp [f]⟩
  have hfinS : Finite S :=
    Finite.of_surjective (fun p : Fin 5 × Fin 5 ↦ (⟨f p, ⟨p, rfl⟩⟩ : S))
      (fun ⟨_, ⟨p, rfl⟩⟩ ↦ ⟨p, rfl⟩)
  exact Finite.of_injective _ (Subgroup.inclusion_injective hle)

/-- In *any* exponent-five group `G`, if `a` commutes with `[a, a^u]`, then `⟨a, u⟩` is finite
(by two successive applications of `Burnside.Single.adjacent`). -/
theorem finite_pair_of_commute_self_adj_cm {G : Type} [Group G] (h5 : Five G) {a u : G}
    (hcm : Commute a (cm a (cj a u))) : Finite (closure ({a, u} : Set G)) := by
  let b := cj a u
  have h_cj_ab : cj a b = a * cm a b := by unfold b cm cj; group
  have hcomm_ab : Commute a (cj a b) := by
    rw [h_cj_ab]
    exact (Commute.refl a).mul_right hcm
  have hfin1 : Finite (closure ({a, cj a b} : Set G)) := card_commuting_pair_finite h5 hcomm_ab
  have hfin2 : Finite (closure ({a, b} : Set G)) := (Burnside.Single.adjacent h5 a b).mp hfin1
  exact (Burnside.Single.adjacent h5 a u).mp hfin2

/-- **Unconditional Pointed Radius-2 Coset Finiteness Equivalence:**
For *every* `k : ℤ`, `TwistGroup k` is finite if and only if the length-2 and length-1 cosets
`((twistA k)⁻¹ * cj (twistA k) (twistU k)) H` and `(cj (twistA k) (twistU k)) H` coincide in
`TwistGroup k ⧸ twistSub (twistA k) (twistU k) k`. -/
theorem twistGroup_finite_iff_coset_eq (k : ℤ) :
    Finite (TwistGroup k) ↔
      (((twistA k)⁻¹ * cj (twistA k) (twistU k) : TwistGroup k) :
        TwistGroup k ⧸ twistSub (twistA k) (twistU k) k) =
      ((cj (twistA k) (twistU k) : TwistGroup k) :
        TwistGroup k ⧸ twistSub (twistA k) (twistU k) k) := by
  let a := twistA k
  let u := twistU k
  let b := cj a u
  let H := twistSub a u k
  constructor
  · intro hfin
    have hcomm : Commute a b := (twistGroup_finiteness_equiv k).2.1.mp hfin
    apply QuotientGroup.eq.mpr
    have heq : (a⁻¹ * b)⁻¹ * b = a := by
      calc
        (a⁻¹ * b)⁻¹ * b = b⁻¹ * (a * b) := by group
        _ = b⁻¹ * (b * a) := by rw [hcomm.eq]
        _ = a := by group
    rw [heq]
    exact subset_closure (by simp [a])
  · intro hcoset
    have hmem : (a⁻¹ * b)⁻¹ * b ∈ H := QuotientGroup.eq.mp hcoset
    have h_cj_mem : cj a b ∈ H := by
      have heq : (a⁻¹ * b)⁻¹ * b = cj a b := by unfold cj; group
      rwa [← heq]
    have hcomm_cj : Commute a (cj a b) :=
      commute_left_of_mem_twistSub (twistGroup_twistTest k) h_cj_mem
    have hcm_eq : cm a b = a⁻¹ * cj a b := by unfold cm cj; group
    have hcomm_cm : Commute a (cm a b) := by
      rw [hcm_eq]
      exact (Commute.refl a).inv_right.mul_right hcomm_cj
    have hfinC : Finite (closure ({a, u} : Set (TwistGroup k))) :=
      finite_pair_of_commute_self_adj_cm (twistGroup_five k) hcomm_cm
    rw [twistGroup_generated k] at hfinC
    exact Finite.of_surjective (⊤ : Subgroup (TwistGroup k)).subtype
      (fun g ↦ ⟨⟨g, mem_top g⟩, rfl⟩)

/-- **Pointed Radius-2 Coset Separation Characterization of Infinitude:**
For *every* `k : ℤ`, `TwistGroup k` is infinite if and only if
`((twistA k)⁻¹ * cj (twistA k) (twistU k)) H ≠ (cj (twistA k) (twistU k)) H`. -/
theorem twistGroup_infinite_iff_coset_sep (k : ℤ) :
    ¬ Finite (TwistGroup k) ↔
      (((twistA k)⁻¹ * cj (twistA k) (twistU k) : TwistGroup k) :
        TwistGroup k ⧸ twistSub (twistA k) (twistU k) k) ≠
      ((cj (twistA k) (twistU k) : TwistGroup k) :
        TwistGroup k ⧸ twistSub (twistA k) (twistU k) k) :=
  not_congr (twistGroup_finite_iff_coset_eq k)

/-- **Radius-2 Separation Bridge to `B(2,5) = Burnside.Free.B`:**
If `((twistA k)⁻¹ * cj (twistA k) (twistU k)) H ≠ (cj (twistA k) (twistU k)) H` for *any* `k : ℤ`
(in particular `k = 2` for `G_{tw2}^+` or `k = -2` for `G_{tw2}^-`), then `Burnside.Free.B` is
infinite. -/
theorem free_infinite_of_twistGroup_coset_sep (k : ℤ)
    (hsep :
      (((twistA k)⁻¹ * cj (twistA k) (twistU k) : TwistGroup k) :
        TwistGroup k ⧸ twistSub (twistA k) (twistU k) k) ≠
      ((cj (twistA k) (twistU k) : TwistGroup k) :
        TwistGroup k ⧸ twistSub (twistA k) (twistU k) k)) :
    ¬ Finite Burnside.Free.B :=
  (free_infinite_of_twistGroup_infinite k).1 ((twistGroup_infinite_iff_coset_sep k).mpr hsep)

end RowNormAndRadiusTwo

/-! ### Section 2: Direct-Limit Graded Tower Persistence and Ball-Injectivity Criterion -/

section GradedTowerCriterion

/-- Stage-`m` pointed relator subgroup `⟨H₀ ∪ ⟪S m⟫⟩ ≤ F`. -/
def stageSub {F : Type u} [Group F] (H₀ : Set F) (S : ℕ → Set F) (m : ℕ) : Subgroup F :=
  closure (H₀ ∪ (normalClosure (S m) : Set F))

/-- Direct-limit pointed relator subgroup `⟨H₀ ∪ ⟪⋃ m, S m⟫⟩ ≤ F`. -/
def limitSub {F : Type u} [Group F] (H₀ : Set F) (S : ℕ → Set F) : Subgroup F :=
  closure (H₀ ∪ (normalClosure (⋃ m : ℕ, S m) : Set F))

/-- Two-element basepoint generator set `{a₀, a₀^(u₀) * a₀^k * (a₀^(u₀^2))⁻¹}` in `F`. -/
def twistBaseSet {F : Type u} [Group F] (a₀ u₀ : F) (k : ℤ) : Set F :=
  {a₀, cj a₀ u₀ * a₀ ^ k * (cj a₀ (u₀ ^ 2))⁻¹}

/-- Monotonicity of `stageSub H₀ S` along a monotone relator filtration `S`. -/
theorem stageSub_mono {F : Type u} [Group F] (H₀ : Set F) {S : ℕ → Set F}
    (hmono : Monotone S) {m n : ℕ} (hmn : m ≤ n) :
    stageSub H₀ S m ≤ stageSub H₀ S n := by
  apply closure_mono
  apply Set.union_subset_union_right
  exact SetLike.coe_subset_coe.mpr (normalClosure_mono (hmono hmn))

/-- **Directed-Union Persistence for Pointed Graded Towers:**
For any monotone relator filtration `S : ℕ → Set F`, an element belongs to `limitSub H₀ S` if and
only if it already belongs to `stageSub H₀ S m` at some finite stage `m : ℕ`. -/
theorem mem_limitSub_iff {F : Type u} [Group F] (H₀ : Set F) {S : ℕ → Set F}
    (hmono : Monotone S) (g : F) :
    g ∈ limitSub H₀ S ↔ ∃ m : ℕ, g ∈ stageSub H₀ S m := by
  constructor
  · intro hg
    let N_dir : Subgroup F :=
      { carrier := {x : F | ∃ m : ℕ, x ∈ normalClosure (S m)}
        one_mem' := ⟨0, one_mem _⟩
        mul_mem' := by
          rintro x y ⟨m1, hx⟩ ⟨m2, hy⟩
          exact ⟨max m1 m2, mul_mem
            (normalClosure_mono (hmono (le_max_left m1 m2)) hx)
            (normalClosure_mono (hmono (le_max_right m1 m2)) hy)⟩
        inv_mem' := by
          rintro x ⟨m, hx⟩
          exact ⟨m, inv_mem hx⟩ }
    have hN_norm : N_dir.Normal :=
      ⟨fun x ⟨m, hx⟩ y ↦ ⟨m, (inferInstance : (normalClosure (S m)).Normal).conj_mem x hx y⟩⟩
    have h_nc_le : normalClosure (⋃ m : ℕ, S m) ≤ N_dir := by
      apply normalClosure_le_normal
      rintro x hx
      rcases Set.mem_iUnion.mp hx with ⟨m, hxm⟩
      exact ⟨m, subset_normalClosure hxm⟩
    let U_dir : Subgroup F :=
      { carrier := {x : F | ∃ m : ℕ, x ∈ stageSub H₀ S m}
        one_mem' := ⟨0, one_mem _⟩
        mul_mem' := by
          rintro x y ⟨m1, hx⟩ ⟨m2, hy⟩
          exact ⟨max m1 m2, mul_mem
            (stageSub_mono H₀ hmono (le_max_left m1 m2) hx)
            (stageSub_mono H₀ hmono (le_max_right m1 m2) hy)⟩
        inv_mem' := by
          rintro x ⟨m, hx⟩
          exact ⟨m, inv_mem hx⟩ }
    have hlim_le : limitSub H₀ S ≤ U_dir := by
      unfold limitSub
      rw [closure_le]
      rintro x (hxH | hxN)
      · exact ⟨0, subset_closure (Or.inl hxH)⟩
      · obtain ⟨m, hxm⟩ := h_nc_le hxN
        exact ⟨m, subset_closure (Or.inr hxm)⟩
    exact hlim_le hg
  · rintro ⟨m, hm⟩
    have hsub : S m ⊆ ⋃ n : ℕ, S n := Set.subset_iUnion S m
    have hle : stageSub H₀ S m ≤ limitSub H₀ S :=
      closure_mono (Set.union_subset_union_right H₀
        (SetLike.coe_subset_coe.mpr (normalClosure_mono hsub)))
    exact hle hm

/-- Two cosets are separated in the direct limit `F ⧸ limitSub H₀ S` if and only if they are
separated at every finite stage `F ⧸ stageSub H₀ S m`. -/
theorem limit_coset_ne_iff_forall_stage {F : Type u} [Group F] (H₀ : Set F) {S : ℕ → Set F}
    (hmono : Monotone S) (x y : F) :
    ((x : F ⧸ limitSub H₀ S) ≠ (y : F ⧸ limitSub H₀ S)) ↔
      ∀ m : ℕ, ((x : F ⧸ stageSub H₀ S m) ≠ (y : F ⧸ stageSub H₀ S m)) := by
  simp only [ne_eq, QuotientGroup.eq, mem_limitSub_iff H₀ hmono, not_exists]

/-- Step-by-step ball injectivity preserves separation of `x, y ∈ B m` at every finite stage `m`. -/
theorem stage_coset_ne_of_step_ball_injective {F : Type u} [Group F] (H₀ : Set F)
    (S : ℕ → Set F) (B : ℕ → Set F) {x y : F}
    (hxy : ∀ m : ℕ, x ∈ B m ∧ y ∈ B m)
    (hbase : (x : F ⧸ stageSub H₀ S 0) ≠ (y : F ⧸ stageSub H₀ S 0))
    (hinj : ∀ m : ℕ, ∀ u ∈ B m, ∀ v ∈ B m,
      (u : F ⧸ stageSub H₀ S (m + 1)) = (v : F ⧸ stageSub H₀ S (m + 1)) →
      (u : F ⧸ stageSub H₀ S m) = (v : F ⧸ stageSub H₀ S m)) :
    ∀ m : ℕ, (x : F ⧸ stageSub H₀ S m) ≠ (y : F ⧸ stageSub H₀ S m) := by
  intro m
  induction m with
  | zero => exact hbase
  | succ m ih =>
    intro heq
    exact ih (hinj m x (hxy m).1 y (hxy m).2 heq)

/-- **Inductive Ball-Injectivity Direct-Limit Separation Theorem:**
If `x, y` lie in `B m` for all `m`, are separated at stage `0`, and each stage transition `m → m+1`
is injective on the coset images of `B m`, then `x` and `y` remain separated in the direct limit
`F ⧸ limitSub H₀ S`. -/
theorem limit_coset_ne_of_step_ball_injective {F : Type u} [Group F] (H₀ : Set F)
    {S : ℕ → Set F} (hmono : Monotone S) (B : ℕ → Set F) {x y : F}
    (hxy : ∀ m : ℕ, x ∈ B m ∧ y ∈ B m)
    (hbase : (x : F ⧸ stageSub H₀ S 0) ≠ (y : F ⧸ stageSub H₀ S 0))
    (hinj : ∀ m : ℕ, ∀ u ∈ B m, ∀ v ∈ B m,
      (u : F ⧸ stageSub H₀ S (m + 1)) = (v : F ⧸ stageSub H₀ S (m + 1)) →
      (u : F ⧸ stageSub H₀ S m) = (v : F ⧸ stageSub H₀ S m)) :
    (x : F ⧸ limitSub H₀ S) ≠ (y : F ⧸ limitSub H₀ S) :=
  (limit_coset_ne_iff_forall_stage H₀ hmono x y).mpr
    (stage_coset_ne_of_step_ball_injective H₀ S B hxy hbase hinj)

/-- **Graded Tower Ball-Injectivity Infinitude Criterion for `TwistGroup k`:**
Given any ambient group `F` presenting `TwistGroup k` via `π : F →* TwistGroup k` with
`π a₀ = twistA k`, `π u₀ = twistU k`, and `π.ker ≤ normalClosure (⋃ m, S m)`, if
`x = a₀⁻¹ * cj a₀ u₀` and `y = cj a₀ u₀` are separated at stage `0` modulo
`twistBaseSet a₀ u₀ k` and each transition `m → m + 1` is injective on `B m` containing `x, y`,
then `TwistGroup k` is infinite. -/
theorem twistGroup_infinite_of_graded_tower_injective (k : ℤ) {F : Type u} [Group F]
    (π : F →* TwistGroup k) (a₀ u₀ : F) (ha₀ : π a₀ = twistA k) (hu₀ : π u₀ = twistU k)
    {S : ℕ → Set F} (hmono : Monotone S)
    (hker : π.ker ≤ normalClosure (⋃ m : ℕ, S m))
    (B : ℕ → Set F)
    (hxy : ∀ m : ℕ, a₀⁻¹ * cj a₀ u₀ ∈ B m ∧ cj a₀ u₀ ∈ B m)
    (hbase : ((a₀⁻¹ * cj a₀ u₀ : F) : F ⧸ stageSub (twistBaseSet a₀ u₀ k) S 0) ≠
      ((cj a₀ u₀ : F) : F ⧸ stageSub (twistBaseSet a₀ u₀ k) S 0))
    (hinj : ∀ m : ℕ, ∀ u ∈ B m, ∀ v ∈ B m,
      (u : F ⧸ stageSub (twistBaseSet a₀ u₀ k) S (m + 1)) =
        (v : F ⧸ stageSub (twistBaseSet a₀ u₀ k) S (m + 1)) →
      (u : F ⧸ stageSub (twistBaseSet a₀ u₀ k) S m) =
        (v : F ⧸ stageSub (twistBaseSet a₀ u₀ k) S m)) :
    ¬ Finite (TwistGroup k) := by
  let H₀ := twistBaseSet a₀ u₀ k
  have hlim_ne := limit_coset_ne_of_step_ball_injective H₀ hmono B hxy hbase hinj
  apply (twistGroup_infinite_iff_coset_sep k).mpr
  intro hcos_eq
  apply hlim_ne
  apply QuotientGroup.eq.mpr
  let z : F := (a₀⁻¹ * cj a₀ u₀)⁻¹ * cj a₀ u₀
  have hpi_mem : π z ∈ twistSub (twistA k) (twistU k) k := by
    have hmap : π z =
        ((twistA k)⁻¹ * cj (twistA k) (twistU k))⁻¹ * cj (twistA k) (twistU k) := by
      dsimp [z]
      simp only [cj, map_mul, map_inv, ha₀, hu₀]
    rw [hmap]
    exact QuotientGroup.eq.mp hcos_eq
  have hmap_H₀ : (closure H₀).map π = twistSub (twistA k) (twistU k) k := by
    simp only [H₀, twistBaseSet, twistSub, MonoidHom.map_closure, Set.image_insert_eq,
      Set.image_singleton, cj, map_mul, map_inv, map_pow, map_zpow, ha₀, hu₀]
  rw [← hmap_H₀] at hpi_mem
  rcases hpi_mem with ⟨h, hh, hpi_eq⟩
  have hker_mem : h⁻¹ * z ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hpi_eq, inv_mul_cancel]
  have hh_lim : h ∈ limitSub H₀ S :=
    closure_mono (Set.subset_union_left : H₀ ⊆ H₀ ∪ _) hh
  have hk_lim : h⁻¹ * z ∈ limitSub H₀ S :=
    subset_closure (Or.inr (hker hker_mem))
  have hz_eq : z = h * (h⁻¹ * z) := by group
  change z ∈ limitSub H₀ S
  rw [hz_eq]
  exact mul_mem hh_lim hk_lim

/-- **Graded Tower Ball-Injectivity Bridge to `B(2,5) = Burnside.Free.B`:**
Under the hypotheses of `twistGroup_infinite_of_graded_tower_injective` for *any* `k : ℤ` (in
particular `k = 2` for `G_{tw2}^+`), `Burnside.Free.B` is infinite. -/
theorem free_infinite_of_graded_tower_injective (k : ℤ) {F : Type u} [Group F]
    (π : F →* TwistGroup k) (a₀ u₀ : F) (ha₀ : π a₀ = twistA k) (hu₀ : π u₀ = twistU k)
    {S : ℕ → Set F} (hmono : Monotone S)
    (hker : π.ker ≤ normalClosure (⋃ m : ℕ, S m))
    (B : ℕ → Set F)
    (hxy : ∀ m : ℕ, a₀⁻¹ * cj a₀ u₀ ∈ B m ∧ cj a₀ u₀ ∈ B m)
    (hbase : ((a₀⁻¹ * cj a₀ u₀ : F) : F ⧸ stageSub (twistBaseSet a₀ u₀ k) S 0) ≠
      ((cj a₀ u₀ : F) : F ⧸ stageSub (twistBaseSet a₀ u₀ k) S 0))
    (hinj : ∀ m : ℕ, ∀ u ∈ B m, ∀ v ∈ B m,
      (u : F ⧸ stageSub (twistBaseSet a₀ u₀ k) S (m + 1)) =
        (v : F ⧸ stageSub (twistBaseSet a₀ u₀ k) S (m + 1)) →
      (u : F ⧸ stageSub (twistBaseSet a₀ u₀ k) S m) =
        (v : F ⧸ stageSub (twistBaseSet a₀ u₀ k) S m)) :
    ¬ Finite Burnside.Free.B :=
  (free_infinite_of_twistGroup_infinite k).1
    (twistGroup_infinite_of_graded_tower_injective k π a₀ u₀ ha₀ hu₀ hmono hker B hxy hbase hinj)

end GradedTowerCriterion

/-! ### Section 3: Uniform Radial Expansion (`1 ≤ b_max < f_min`) and Exponential Sphere Growth -/

section RadialExpansionCriterion

/-- Any vertex set `V` carrying non-empty finite spheres `S (n + 1)` separated by a distance
function `dist` (`v ∈ S r → dist v = r`) is infinite. -/
theorem infinite_of_nonempty_disjoint_spheres {V : Type u} (dist : V → ℕ) (S : ℕ → Finset V)
    (hdist : ∀ r v, v ∈ S r → dist v = r) (hne : ∀ n : ℕ, (S (n + 1)).Nonempty) :
    ¬ Finite V := by
  intro hfin
  choose rep hrep using hne
  have hinj : Function.Injective rep := by
    intro m n hmn
    have hm : dist (rep m) = m + 1 := hdist (m + 1) (rep m) (hrep m)
    have hn : dist (rep n) = n + 1 := hdist (n + 1) (rep n) (hrep n)
    rw [hmn] at hm
    omega
  have _ : Infinite ℕ := inferInstance
  have _ : Finite ℕ := Finite.of_injective rep hinj
  exact not_finite ℕ

/-- **Bipartite Sphere-to-Sphere Radial Double-Counting Inequality:**
If every vertex `u ∈ S r` has at least `f_min` labeled steps into `S (r + 1)`, every vertex
`v ∈ S (r + 1)` has at most `b_max` labeled steps into `S r`, and `invLbl` is an involutive label
inversion reversing `step`, then `f_min * (S r).card ≤ b_max * (S (r + 1)).card`. -/
theorem sphere_card_step_of_radial_bounds {V : Type u} [DecidableEq V]
    {Lbl : Type v} [Fintype Lbl] [DecidableEq Lbl]
    (step : V → Lbl → V) (invLbl : Lbl → Lbl)
    (hinv_invol : ∀ l : Lbl, invLbl (invLbl l) = l)
    (hstep_inv : ∀ u : V, ∀ l : Lbl, step (step u l) (invLbl l) = u)
    (S : ℕ → Finset V) {f_min b_max r : ℕ}
    (hfwd : ∀ u ∈ S r, f_min ≤ (Finset.univ.filter fun l : Lbl ↦ step u l ∈ S (r + 1)).card)
    (hback : ∀ v ∈ S (r + 1),
      (Finset.univ.filter fun l : Lbl ↦ step v l ∈ S r).card ≤ b_max) :
    f_min * (S r).card ≤ b_max * (S (r + 1)).card := by
  have hcard_eq (A B : Finset V) :
      ((A ×ˢ (Finset.univ : Finset Lbl)).filter fun p ↦ step p.1 p.2 ∈ B).card =
        ∑ u ∈ A, (Finset.univ.filter fun l : Lbl ↦ step u l ∈ B).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
  let Efwd : Finset (V × Lbl) :=
    (S r ×ˢ (Finset.univ : Finset Lbl)).filter fun p ↦ step p.1 p.2 ∈ S (r + 1)
  let Eback : Finset (V × Lbl) :=
    (S (r + 1) ×ˢ (Finset.univ : Finset Lbl)).filter fun q ↦ step q.1 q.2 ∈ S r
  have hcard_fwd : f_min * (S r).card ≤ Efwd.card := by
    dsimp [Efwd]
    rw [hcard_eq]
    calc
      f_min * (S r).card = ∑ _u ∈ S r, f_min := by
        rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ u ∈ S r, (Finset.univ.filter fun l : Lbl ↦ step u l ∈ S (r + 1)).card :=
        Finset.sum_le_sum fun u hu ↦ hfwd u hu
  have hcard_back : Eback.card ≤ b_max * (S (r + 1)).card := by
    dsimp [Eback]
    rw [hcard_eq]
    calc
      ∑ v ∈ S (r + 1), (Finset.univ.filter fun l : Lbl ↦ step v l ∈ S r).card
        ≤ ∑ _v ∈ S (r + 1), b_max :=
          Finset.sum_le_sum fun v hv ↦ hback v hv
      _ = b_max * (S (r + 1)).card := by
        rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  let Φ : V × Lbl → V × Lbl := fun p ↦ (step p.1 p.2, invLbl p.2)
  have hΦ_maps : ∀ p ∈ Efwd, Φ p ∈ Eback := by
    intro p hp
    dsimp [Efwd] at hp
    rcases Finset.mem_filter.mp hp with ⟨hp_prod, hstep_mem⟩
    have hu : p.1 ∈ S r := (Finset.mem_product.mp hp_prod).1
    dsimp [Eback, Φ]
    rw [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hstep_mem, Finset.mem_univ _⟩, by rw [hstep_inv]; exact hu⟩
  have hΦ_inj : Set.InjOn Φ (Efwd : Set (V × Lbl)) := by
    rintro ⟨u1, l1⟩ _ ⟨u2, l2⟩ _ heq
    dsimp [Φ] at heq
    rcases Prod.mk.inj heq with ⟨hs, hinv⟩
    have hl : l1 = l2 := by
      have h2 := congrArg invLbl hinv
      rwa [hinv_invol, hinv_invol] at h2
    subst hl
    have hu : u1 = u2 := by
      have h2 := congrArg (fun w ↦ step w (invLbl l1)) hs
      rwa [hstep_inv, hstep_inv] at h2
    subst hu
    rfl
  have hmid : Efwd.card ≤ Eback.card := Finset.card_le_card_of_injOn Φ hΦ_maps hΦ_inj
  exact le_trans hcard_fwd (le_trans hmid hcard_back)

/-- **Exponential Sphere Growth Under Uniform Radial Bounds:**
If `f_min ≤ fwd_deg(u)` and `back_deg(v) ≤ b_max` hold across all spheres `S r` (`r ≥ 1`), then
`f_min ^ n * (S 1).card ≤ b_max ^ n * (S (n + 1)).card` for every `n : ℕ`. -/
theorem sphere_card_exponential_of_radial_bounds {V : Type u} [DecidableEq V]
    {Lbl : Type v} [Fintype Lbl] [DecidableEq Lbl]
    (step : V → Lbl → V) (invLbl : Lbl → Lbl)
    (hinv_invol : ∀ l : Lbl, invLbl (invLbl l) = l)
    (hstep_inv : ∀ u : V, ∀ l : Lbl, step (step u l) (invLbl l) = u)
    (S : ℕ → Finset V) {f_min b_max : ℕ}
    (hfwd : ∀ r ≥ 1, ∀ u ∈ S r,
      f_min ≤ (Finset.univ.filter fun l : Lbl ↦ step u l ∈ S (r + 1)).card)
    (hback : ∀ r ≥ 1, ∀ v ∈ S (r + 1),
      (Finset.univ.filter fun l : Lbl ↦ step v l ∈ S r).card ≤ b_max)
    (n : ℕ) :
    f_min ^ n * (S 1).card ≤ b_max ^ n * (S (n + 1)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := sphere_card_step_of_radial_bounds step invLbl hinv_invol hstep_inv S
      (hfwd (n + 1) (Nat.succ_pos n)) (hback (n + 1) (Nat.succ_pos n))
    calc
      f_min ^ (n + 1) * (S 1).card
        = f_min * (f_min ^ n * (S 1).card) := by rw [pow_succ', mul_assoc]
      _ ≤ f_min * (b_max ^ n * (S (n + 1)).card) := Nat.mul_le_mul_left f_min ih
      _ = b_max ^ n * (f_min * (S (n + 1)).card) := by ring
      _ ≤ b_max ^ n * (b_max * (S (n + 2)).card) := Nat.mul_le_mul_left (b_max ^ n) hstep
      _ = b_max ^ (n + 1) * (S (n + 2)).card := by rw [pow_succ']; ring

private theorem bernoulli_succ_pow (b n : ℕ) :
    b ^ (n + 1) + (n + 1) * b ^ n ≤ (b + 1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hb_pow : b ^ (n + 1) ≤ (b + 1) ^ (n + 1) :=
      Nat.pow_le_pow_left (Nat.le_succ b) (n + 1)
    calc
      b ^ (n + 2) + (n + 2) * b ^ (n + 1)
        = (b ^ (n + 1) + (n + 1) * b ^ n) * b + b ^ (n + 1) := by
          simp only [pow_succ]; ring
      _ ≤ (b + 1) ^ (n + 1) * b + (b + 1) ^ (n + 1) :=
          Nat.add_le_add (Nat.mul_le_mul_right b ih) hb_pow
      _ = (b + 1) ^ (n + 2) := by rw [pow_succ]; ring

/-- **Unbounded Sphere Growth Under Strict Radial Expansion `1 ≤ b_max < f_min`:**
When `1 ≤ b_max < f_min` and `(S 1).Nonempty`, the sphere sizes `(S (n + 1)).card` grow without
bound: for every `M : ℕ`, there exists `n : ℕ` with `M < (S (n + 1)).card`. -/
theorem sphere_card_unbounded_of_radial_expansion {V : Type u} [DecidableEq V]
    {Lbl : Type v} [Fintype Lbl] [DecidableEq Lbl]
    (step : V → Lbl → V) (invLbl : Lbl → Lbl)
    (hinv_invol : ∀ l : Lbl, invLbl (invLbl l) = l)
    (hstep_inv : ∀ u : V, ∀ l : Lbl, step (step u l) (invLbl l) = u)
    (S : ℕ → Finset V) {f_min b_max : ℕ}
    (hb_pos : 1 ≤ b_max) (h_exp : b_max < f_min) (hs1 : (S 1).Nonempty)
    (hfwd : ∀ r ≥ 1, ∀ u ∈ S r,
      f_min ≤ (Finset.univ.filter fun l : Lbl ↦ step u l ∈ S (r + 1)).card)
    (hback : ∀ r ≥ 1, ∀ v ∈ S (r + 1),
      (Finset.univ.filter fun l : Lbl ↦ step v l ∈ S r).card ≤ b_max)
    (M : ℕ) :
    ∃ n : ℕ, M < (S (n + 1)).card := by
  let k : ℕ := b_max * (M + 1) - 1
  have hk_succ : k + 1 = b_max * (M + 1) := by
    have hpos : 1 ≤ b_max * (M + 1) := Nat.mul_pos hb_pos (Nat.succ_pos M)
    omega
  refine ⟨k + 1, ?_⟩
  have hexp := sphere_card_exponential_of_radial_bounds step invLbl hinv_invol hstep_inv S
    hfwd hback (k + 1)
  have hs1_card : 1 ≤ (S 1).card := Finset.card_pos.mpr hs1
  have hbern := bernoulli_succ_pow b_max k
  have hf_ge : (b_max + 1) ^ (k + 1) ≤ f_min ^ (k + 1) :=
    Nat.pow_le_pow_left h_exp (k + 1)
  have hmul_id : (k + 1) * b_max ^ k = (M + 1) * b_max ^ (k + 1) := by
    have h1 : (k + 1) * b_max ^ k = (M + 1) * (b_max * b_max ^ k) := by
      rw [hk_succ]; ring
    rw [h1, ← pow_succ']
  have hlow : (M + 2) * b_max ^ (k + 1) ≤ b_max ^ (k + 1) * (S (k + 2)).card := by
    calc
      (M + 2) * b_max ^ (k + 1)
        = b_max ^ (k + 1) + (M + 1) * b_max ^ (k + 1) := by ring
      _ = b_max ^ (k + 1) + (k + 1) * b_max ^ k := by rw [← hmul_id]
      _ ≤ (b_max + 1) ^ (k + 1) := hbern
      _ ≤ f_min ^ (k + 1) := hf_ge
      _ = f_min ^ (k + 1) * 1 := (mul_one _).symm
      _ ≤ f_min ^ (k + 1) * (S 1).card := Nat.mul_le_mul_left _ hs1_card
      _ ≤ b_max ^ (k + 1) * (S (k + 2)).card := hexp
  have hb_pow_pos : 0 < b_max ^ (k + 1) := Nat.pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hb_pos)
  have h_ineq : M + 2 ≤ (S (k + 2)).card := by
    rw [Nat.mul_comm (b_max ^ (k + 1))] at hlow
    exact Nat.le_of_mul_le_mul_right hlow hb_pow_pos
  change M < (S (k + 2)).card
  omega

/-- **Uniform Radial-Expansion Infinitude Criterion for `TwistGroup k`:**
If `TwistGroup k` acts on a vertex set `V` carrying a distance-layered sphere decomposition `S`
satisfying `1 ≤ b_max < f_min` (`(S 1).Nonempty`) — or equivalently if the pointed coset graph of
`TwistGroup k` (or its index-5 row subgroup `D`) satisfies uniform radial expansion — then `V` is
infinite; when `V = TwistGroup k ⧸ H` for any subgroup `H`, `TwistGroup k` is infinite. -/
theorem twistGroup_infinite_of_radial_expansion (k : ℤ)
    (H : Subgroup (TwistGroup k)) [DecidableEq (TwistGroup k ⧸ H)]
    {Lbl : Type v} [Fintype Lbl] [DecidableEq Lbl]
    (step : (TwistGroup k ⧸ H) → Lbl → (TwistGroup k ⧸ H)) (invLbl : Lbl → Lbl)
    (hinv_invol : ∀ l : Lbl, invLbl (invLbl l) = l)
    (hstep_inv : ∀ u : TwistGroup k ⧸ H, ∀ l : Lbl, step (step u l) (invLbl l) = u)
    (S : ℕ → Finset (TwistGroup k ⧸ H)) {f_min b_max : ℕ}
    (hb_pos : 1 ≤ b_max) (h_exp : b_max < f_min) (hs1 : (S 1).Nonempty)
    (hfwd : ∀ r ≥ 1, ∀ u ∈ S r,
      f_min ≤ (Finset.univ.filter fun l : Lbl ↦ step u l ∈ S (r + 1)).card)
    (hback : ∀ r ≥ 1, ∀ v ∈ S (r + 1),
      (Finset.univ.filter fun l : Lbl ↦ step v l ∈ S r).card ≤ b_max) :
    ¬ Finite (TwistGroup k) := by
  intro hfinG
  have hfinQ : Finite (TwistGroup k ⧸ H) :=
    Finite.of_surjective (QuotientGroup.mk : TwistGroup k → TwistGroup k ⧸ H)
      QuotientGroup.mk_surjective
  let _ : Fintype (TwistGroup k ⧸ H) := Fintype.ofFinite (TwistGroup k ⧸ H)
  obtain ⟨n, hn⟩ := sphere_card_unbounded_of_radial_expansion step invLbl hinv_invol hstep_inv S
    hb_pos h_exp hs1 hfwd hback (Fintype.card (TwistGroup k ⧸ H))
  have hle : (S (n + 1)).card ≤ Fintype.card (TwistGroup k ⧸ H) := Finset.card_le_univ _
  omega

/-- **Uniform Radial-Expansion Bridge to `B(2,5) = Burnside.Free.B`:**
Uniform radial expansion `1 ≤ b_max < f_min` on `TwistGroup k ⧸ H` for any `k : ℤ` (in particular
`b_max = 2 < 6 = f_min` on `G_{tw2}^+`) implies `¬ Finite Burnside.Free.B`. -/
theorem free_infinite_of_twistGroup_radial_expansion (k : ℤ)
    (H : Subgroup (TwistGroup k)) [DecidableEq (TwistGroup k ⧸ H)]
    {Lbl : Type v} [Fintype Lbl] [DecidableEq Lbl]
    (step : (TwistGroup k ⧸ H) → Lbl → (TwistGroup k ⧸ H)) (invLbl : Lbl → Lbl)
    (hinv_invol : ∀ l : Lbl, invLbl (invLbl l) = l)
    (hstep_inv : ∀ u : TwistGroup k ⧸ H, ∀ l : Lbl, step (step u l) (invLbl l) = u)
    (S : ℕ → Finset (TwistGroup k ⧸ H)) {f_min b_max : ℕ}
    (hb_pos : 1 ≤ b_max) (h_exp : b_max < f_min) (hs1 : (S 1).Nonempty)
    (hfwd : ∀ r ≥ 1, ∀ u ∈ S r,
      f_min ≤ (Finset.univ.filter fun l : Lbl ↦ step u l ∈ S (r + 1)).card)
    (hback : ∀ r ≥ 1, ∀ v ∈ S (r + 1),
      (Finset.univ.filter fun l : Lbl ↦ step v l ∈ S r).card ≤ b_max) :
    ¬ Finite Burnside.Free.B :=
  (free_infinite_of_twistGroup_infinite k).1
    (twistGroup_infinite_of_radial_expansion k H step invLbl hinv_invol hstep_inv S
      hb_pos h_exp hs1 hfwd hback)

end RadialExpansionCriterion

/-! ### Section 4: Solvable-Quotient `3125` Ceiling and Non-Solvable Quotient Criterion -/

section SolvableQuotientCeiling

private theorem perfect_sub_le_derivedSeries {G : Type u} {Q : Type v} [Group G] [Group Q]
    (f : G →* Q) {P : Subgroup G} (hP : ⁅P, P⁆ = P) (n : ℕ) :
    P.map f ≤ Subgroup.derivedSeries Q n := by
  induction n with
  | zero => rw [Subgroup.derivedSeries_zero]; exact le_top
  | succ n ih =>
    rw [Subgroup.derivedSeries_succ, ← hP, Subgroup.map_commutator]
    exact Subgroup.commutator_mono ih ih

/-- Because `K (TwistGroup k)` is strictly perfect, every homomorphism `f : TwistGroup k →* Q` into
*any* solvable group `Q` (finite or infinite) annihilates `K (TwistGroup k)`. -/
theorem twistGroup_solvable_hom_kills_K (k : ℤ) {Q : Type u} [Group Q] [Group.IsSolvable Q]
    (f : TwistGroup k →* Q) : K (TwistGroup k) ≤ f.ker := by
  have hperf_sub : Group.IsPerfect (K (TwistGroup k)) := (twistGroup_K_fg_and_perfect k).2
  rcases hperf_sub with ⟨htop⟩
  change (⁅(⊤ : Subgroup (K (TwistGroup k))), ⊤⁆ : Subgroup (K (TwistGroup k))) = ⊤ at htop
  have hP : ⁅K (TwistGroup k), K (TwistGroup k)⁆ = K (TwistGroup k) := by
    have hmap := congrArg (Subgroup.map (K (TwistGroup k)).subtype) htop
    have hsub_top : (⊤ : Subgroup (K (TwistGroup k))).map (K (TwistGroup k)).subtype =
        K (TwistGroup k) := by
      rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
    simpa only [Subgroup.map_commutator, hsub_top] using hmap
  obtain ⟨n, hn⟩ := ‹Group.IsSolvable Q›.solvable
  have hmap_le : (K (TwistGroup k)).map f ≤ ⊥ := by
    rw [← hn]
    exact perfect_sub_le_derivedSeries f hP n
  rwa [Subgroup.map_le_iff_le_comap] at hmap_le

/-- Every homomorphism `f : TwistGroup k →* Q` into *any* solvable group `Q` has finite range of
cardinality at most `3125` (explaining why every abelian/solvable cover test over `Model3125`
collapses once all fifth powers are imposed). -/
theorem twistGroup_solvable_hom_range_card_le_3125 (k : ℤ) {Q : Type u} [Group Q]
    [Group.IsSolvable Q] (f : TwistGroup k →* Q) :
    Finite f.range ∧ Nat.card f.range ≤ 3125 := by
  have hker := twistGroup_solvable_hom_kills_K k f
  let φ : (TwistGroup k ⧸ K (TwistGroup k)) →* Q :=
    QuotientGroup.lift (K (TwistGroup k)) f hker
  let ψ : (TwistGroup k ⧸ K (TwistGroup k)) → f.range := fun x ↦
    ⟨φ x, by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (K (TwistGroup k)) x
      exact ⟨g, rfl⟩⟩
  have hsurj : Function.Surjective ψ := by
    rintro ⟨_, ⟨g, rfl⟩⟩
    exact ⟨QuotientGroup.mk' (K (TwistGroup k)) g, rfl⟩
  have _ : Finite (TwistGroup k ⧸ K (TwistGroup k)) :=
    Nat.finite_of_card_ne_zero (by rw [(twistGroup_quotient_K_card_eq_3125 k).1]; decide)
  refine ⟨Finite.of_surjective ψ hsurj, ?_⟩
  calc
    Nat.card f.range ≤ Nat.card (TwistGroup k ⧸ K (TwistGroup k)) :=
      Nat.card_le_card_of_surjective ψ hsurj
    _ = 3125 := (twistGroup_quotient_K_card_eq_3125 k).1

/-- Conversely, any homomorphism `f : TwistGroup k →* Q` into any group `Q` whose range has
`3125 < Nat.card f.range` (or `¬ Finite f.range`) immediately implies `¬ Finite Burnside.Free.B`. -/
theorem free_infinite_of_twistGroup_hom_card_gt_3125 (k : ℤ) {Q : Type u} [Group Q]
    (f : TwistGroup k →* Q) (hgt : ¬ Finite f.range ∨ 3125 < Nat.card f.range) :
    ¬ Finite Burnside.Free.B := by
  apply (free_infinite_of_twistGroup_infinite k).1
  intro hfinT
  have hfinR : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  rcases hgt with hinfR | hcardR
  · exact hinfR hfinR
  · have hcardT : Nat.card (TwistGroup k) = 3125 :=
      ((twistGroup_finiteness_equiv k).2.2.2 hfinT).1
    have hle : Nat.card f.range ≤ Nat.card (TwistGroup k) :=
      Nat.card_le_card_of_surjective f.rangeRestrict f.rangeRestrict_surjective
    omega

end SolvableQuotientCeiling

/-! ### Section 5: Stage-0 Twist Presentation & Explicit 25-Point Permutation `hbase` Proof -/

section StageZeroLinearPermSeparation

/-- 25-point vector space `(ℤ/5ℤ)²` carrying the faithful `SL₂(𝔽₅)` Stage-0 permutation model. -/
abbrev V25 : Type := ZMod 5 × ZMod 5

private theorem five_zmod5 : (5 : ZMod 5) = 0 := rfl

/-- Order-5 transvection `(x, y) ↦ (x + y, y)` in `Perm ((ℤ/5ℤ)²)`. -/
def sl2StageZeroA : Equiv.Perm V25 where
  toFun p := (p.1 + p.2, p.2)
  invFun p := (p.1 - p.2, p.2)
  left_inv p := by
    ext
    · dsimp; ring
    · rfl
  right_inv p := by
    ext
    · dsimp; ring
    · rfl

/-- Order-5 unipotent-trace linear bijection `(x, y) ↦ (3y, 3x + 2y)` in `Perm ((ℤ/5ℤ)²)`. -/
def sl2StageZeroU : Equiv.Perm V25 where
  toFun p := (3 * p.2, 3 * p.1 + 2 * p.2)
  invFun p := (2 * p.1 + 2 * p.2, 2 * p.1)
  left_inv p := by
    ext
    · dsimp
      calc
        2 * (3 * p.2) + 2 * (3 * p.1 + 2 * p.2)
          = p.1 + (5 : ZMod 5) * (p.1 + 2 * p.2) := by ring
        _ = p.1 := by rw [five_zmod5]; ring
    · dsimp
      calc
        2 * (3 * p.2) = p.2 + (5 : ZMod 5) * p.2 := by ring
        _ = p.2 := by rw [five_zmod5]; ring
  right_inv p := by
    ext
    · dsimp
      calc
        3 * (2 * p.1) = p.1 + (5 : ZMod 5) * p.1 := by ring
        _ = p.1 := by rw [five_zmod5]; ring
    · dsimp
      calc
        3 * (2 * p.1 + 2 * p.2) + 2 * (2 * p.1)
          = p.2 + (5 : ZMod 5) * (2 * p.1 + p.2) := by ring
        _ = p.2 := by rw [five_zmod5]; ring

private theorem sl2StageZeroA_pow_apply (n : ℕ) (p : V25) :
    (sl2StageZeroA ^ n) p = (p.1 + (n : ZMod 5) * p.2, p.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    ext
    · dsimp [sl2StageZeroA]; push_cast; ring
    · rfl

/-- `sl2StageZeroA` has exponent dividing `5`. -/
theorem sl2StageZeroA_pow_five : sl2StageZeroA ^ 5 = 1 := by
  ext p
  · rw [sl2StageZeroA_pow_apply]
    dsimp
    change p.1 + (5 : ZMod 5) * p.2 = p.1
    rw [five_zmod5, zero_mul, add_zero]
  · rw [sl2StageZeroA_pow_apply]
    rfl

private theorem sl2StageZeroU_sq_apply (p : V25) :
    (sl2StageZeroU ^ 2) p = (4 * p.1 + p.2, p.1 + 3 * p.2) := by
  rw [sq, Equiv.Perm.mul_apply]
  ext
  · dsimp [sl2StageZeroU]
    calc
      3 * (3 * p.1 + 2 * p.2) = 4 * p.1 + p.2 + (5 : ZMod 5) * (p.1 + p.2) := by ring
      _ = 4 * p.1 + p.2 := by rw [five_zmod5]; ring
  · dsimp [sl2StageZeroU]
    calc
      3 * (3 * p.2) + 2 * (3 * p.1 + 2 * p.2)
        = p.1 + 3 * p.2 + (5 : ZMod 5) * (p.1 + 2 * p.2) := by ring
      _ = p.1 + 3 * p.2 := by rw [five_zmod5]; ring

/-- `sl2StageZeroU` has exponent dividing `5`. -/
theorem sl2StageZeroU_pow_five : sl2StageZeroU ^ 5 = 1 := by
  have h4 : ∀ p : V25, (sl2StageZeroU ^ 4) p = (2 * p.1 + 2 * p.2, 2 * p.1) := fun p ↦ by
    have h4eq : sl2StageZeroU ^ 4 = sl2StageZeroU ^ 2 * sl2StageZeroU ^ 2 := by group
    rw [h4eq, Equiv.Perm.mul_apply, sl2StageZeroU_sq_apply, sl2StageZeroU_sq_apply]
    ext
    · dsimp
      calc
        4 * (4 * p.1 + p.2) + (p.1 + 3 * p.2)
          = 2 * p.1 + 2 * p.2 + (5 : ZMod 5) * (3 * p.1 + p.2) := by ring
        _ = 2 * p.1 + 2 * p.2 := by rw [five_zmod5]; ring
    · dsimp
      calc
        (4 * p.1 + p.2) + 3 * (p.1 + 3 * p.2)
          = 2 * p.1 + (5 : ZMod 5) * (p.1 + 2 * p.2) := by ring
        _ = 2 * p.1 := by rw [five_zmod5]; ring
  ext p
  · have h5eq : sl2StageZeroU ^ 5 = sl2StageZeroU * sl2StageZeroU ^ 4 := by
      rw [pow_succ']
    rw [h5eq, Equiv.Perm.mul_apply, h4]
    dsimp [sl2StageZeroU]
    calc
      3 * (2 * p.1) = p.1 + (5 : ZMod 5) * p.1 := by ring
      _ = p.1 := by rw [five_zmod5]; ring
  · have h5eq : sl2StageZeroU ^ 5 = sl2StageZeroU * sl2StageZeroU ^ 4 := by
      rw [pow_succ']
    rw [h5eq, Equiv.Perm.mul_apply, h4]
    dsimp [sl2StageZeroU]
    calc
      3 * (2 * p.1 + 2 * p.2) + 2 * (2 * p.1)
        = p.2 + (5 : ZMod 5) * (2 * p.1 + p.2) := by ring
      _ = p.2 := by rw [five_zmod5]; ring

private theorem sl2StageZero_a1_apply (p : V25) :
    (cj sl2StageZeroA sl2StageZeroU) p = (2 * p.1 + 4 * p.2, p.1) := by
  unfold cj
  simp only [Equiv.Perm.mul_apply]
  ext
  · change 2 * (3 * p.2 + (3 * p.1 + 2 * p.2)) + 2 * (3 * p.1 + 2 * p.2) = 2 * p.1 + 4 * p.2
    calc
      2 * (3 * p.2 + (3 * p.1 + 2 * p.2)) + 2 * (3 * p.1 + 2 * p.2)
        = 2 * p.1 + 4 * p.2 + (5 : ZMod 5) * (2 * p.1 + 2 * p.2) := by ring
      _ = 2 * p.1 + 4 * p.2 := by rw [five_zmod5]; ring
  · change 2 * (3 * p.2 + (3 * p.1 + 2 * p.2)) = p.1
    calc
      2 * (3 * p.2 + (3 * p.1 + 2 * p.2))
        = p.1 + (5 : ZMod 5) * (p.1 + 2 * p.2) := by ring
      _ = p.1 := by rw [five_zmod5]; ring

private theorem sl2StageZero_w0_apply (p : V25) :
    (cj sl2StageZeroA sl2StageZeroU * sl2StageZeroA ^ (2 : ℤ) *
      (cj sl2StageZeroA (sl2StageZeroU ^ 2))⁻¹) p = (4 * p.1 + 4 * p.2, 4 * p.2) := by
  have ha2z : sl2StageZeroA ^ (2 : ℤ) = sl2StageZeroA * sl2StageZeroA := zpow_two _
  have hu2_inv : ∀ q : V25, ((sl2StageZeroU ^ 2)⁻¹) q = (3 * q.1 + 4 * q.2, 4 * q.1 + 4 * q.2) :=
    fun q ↦ by
      have hsq_inv : (sl2StageZeroU ^ 2)⁻¹ = sl2StageZeroU⁻¹ * sl2StageZeroU⁻¹ := by group
      rw [hsq_inv, Equiv.Perm.mul_apply]
      ext
      · change 2 * (2 * q.1 + 2 * q.2) + 2 * (2 * q.1) = 3 * q.1 + 4 * q.2
        calc
          2 * (2 * q.1 + 2 * q.2) + 2 * (2 * q.1)
            = 3 * q.1 + 4 * q.2 + (5 : ZMod 5) * q.1 := by ring
          _ = 3 * q.1 + 4 * q.2 := by rw [five_zmod5]; ring
      · change 2 * (2 * q.1 + 2 * q.2) = 4 * q.1 + 4 * q.2
        ring
  have ha2_conj_inv : ∀ q : V25,
      ((cj sl2StageZeroA (sl2StageZeroU ^ 2))⁻¹) q = (3 * q.1 + q.2, q.1 + 4 * q.2) := fun q ↦ by
    have hinv : (cj sl2StageZeroA (sl2StageZeroU ^ 2))⁻¹ =
        (sl2StageZeroU ^ 2)⁻¹ * sl2StageZeroA⁻¹ * sl2StageZeroU ^ 2 := by unfold cj; group
    rw [hinv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, sl2StageZeroU_sq_apply, hu2_inv]
    ext
    · change 3 * ((4 * q.1 + q.2) - (q.1 + 3 * q.2)) + 4 * (q.1 + 3 * q.2) = 3 * q.1 + q.2
      calc
        3 * ((4 * q.1 + q.2) - (q.1 + 3 * q.2)) + 4 * (q.1 + 3 * q.2)
          = 3 * q.1 + q.2 + (5 : ZMod 5) * (2 * q.1 + q.2) := by ring
        _ = 3 * q.1 + q.2 := by rw [five_zmod5]; ring
    · change 4 * ((4 * q.1 + q.2) - (q.1 + 3 * q.2)) + 4 * (q.1 + 3 * q.2) = q.1 + 4 * q.2
      calc
        4 * ((4 * q.1 + q.2) - (q.1 + 3 * q.2)) + 4 * (q.1 + 3 * q.2)
          = q.1 + 4 * q.2 + (5 : ZMod 5) * (3 * q.1) := by ring
        _ = q.1 + 4 * q.2 := by rw [five_zmod5]; ring
  rw [ha2z]
  simp only [Equiv.Perm.mul_apply, ha2_conj_inv, sl2StageZero_a1_apply]
  ext
  · dsimp [sl2StageZeroA]
    calc
      2 * (3 * p.1 + p.2 + (p.1 + 4 * p.2) + (p.1 + 4 * p.2)) + 4 * (p.1 + 4 * p.2)
        = 4 * p.1 + 4 * p.2 + (5 : ZMod 5) * (2 * p.1 + 6 * p.2) := by ring
      _ = 4 * p.1 + 4 * p.2 := by rw [five_zmod5]; ring
  · dsimp [sl2StageZeroA]
    calc
      3 * p.1 + p.2 + (p.1 + 4 * p.2) + (p.1 + 4 * p.2)
        = 4 * p.2 + (5 : ZMod 5) * (p.1 + p.2) := by ring
      _ = 4 * p.2 := by rw [five_zmod5]; ring

/-- `(sl2StageZeroA, sl2StageZeroU)` satisfies the offset-`2` doubling-twist relation
`TwistTest sl2StageZeroA sl2StageZeroU 2`. -/
theorem sl2StageZero_twistTest : TwistTest sl2StageZeroA sl2StageZeroU 2 := by
  unfold TwistTest Commute SemiconjBy
  apply Equiv.Perm.ext
  intro p
  nth_rw 1 [Equiv.Perm.mul_apply]
  rw [sl2StageZero_w0_apply p]
  symm
  nth_rw 1 [Equiv.Perm.mul_apply]
  rw [sl2StageZero_w0_apply (sl2StageZeroA p)]
  ext
  · dsimp [sl2StageZeroA]; ring
  · rfl

/-- In the 25-point `SL₂(𝔽₅)` Stage-0 permutation model, `sl2StageZeroA` does **not** commute with
its conjugate under `a₁ = cj sl2StageZeroA sl2StageZeroU`. -/
theorem sl2StageZero_not_commute_conj :
    ¬ Commute sl2StageZeroA (cj sl2StageZeroA (cj sl2StageZeroA sl2StageZeroU)) := by
  intro hcomm
  let a1 := cj sl2StageZeroA sl2StageZeroU
  have ha1_inv : ∀ q : V25, (a1⁻¹) q = (q.2, 4 * q.1 + 2 * q.2) := fun q ↦ by
    apply a1.injective
    have happ : a1 (a1⁻¹ q) = q := by
      change (a1 * a1⁻¹) q = q
      simp
    rw [happ]
    dsimp [a1]
    rw [sl2StageZero_a1_apply]
    ext
    · dsimp
      calc
        q.1 = 2 * q.2 + 4 * (4 * q.1 + 2 * q.2) - (5 : ZMod 5) * (3 * q.1 + 2 * q.2) := by ring
        _ = 2 * q.2 + 4 * (4 * q.1 + 2 * q.2) := by rw [five_zmod5]; ring
    · rfl
  have hconj_10 : (cj sl2StageZeroA a1) (1, 0) = (1, 4) := by
    unfold cj
    simp only [Equiv.Perm.mul_apply]
    have h1 : a1 (1, 0) = (2, 1) := by dsimp [a1]; rw [sl2StageZero_a1_apply]; ext <;> decide
    rw [h1]
    have h2 : sl2StageZeroA (2, 1) = (3, 1) := by ext <;> decide
    rw [h2, ha1_inv]
    ext <;> decide
  have hA_10 : sl2StageZeroA (1, 0) = (1, 0) := by ext <;> decide
  have hlhs : (sl2StageZeroA * cj sl2StageZeroA a1) (1, 0) = (0, 4) := by
    rw [Equiv.Perm.mul_apply, hconj_10]
    ext <;> decide
  have hrhs : (cj sl2StageZeroA a1 * sl2StageZeroA) (1, 0) = (1, 4) := by
    rw [Equiv.Perm.mul_apply, hA_10, hconj_10]
  have heq : ((0 : ZMod 5), (4 : ZMod 5)) = (1, 4) := by
    rw [← hlhs, ← hrhs, hcomm.eq]
  have h01 : (0 : ZMod 5) = 1 := congrArg Prod.fst heq
  exact absurd h01 (by decide)

/-- **Explicit 25-Point Stage-0 Pointed Radius-2 Coset Separation:**
In `Perm ((ℤ/5ℤ)²)`, the cosets `(A⁻¹ * A^U) H` and `A^U H` are distinct modulo
`H = twistSub sl2StageZeroA sl2StageZeroU 2`. -/
theorem sl2StageZero_coset_sep :
    (((sl2StageZeroA⁻¹ * cj sl2StageZeroA sl2StageZeroU : Equiv.Perm V25) :
      Equiv.Perm V25 ⧸ twistSub sl2StageZeroA sl2StageZeroU 2)) ≠
    ((cj sl2StageZeroA sl2StageZeroU : Equiv.Perm V25) :
      Equiv.Perm V25 ⧸ twistSub sl2StageZeroA sl2StageZeroU 2) := by
  intro heq
  have hmem := QuotientGroup.eq.mp heq
  have hcj_mem : cj sl2StageZeroA (cj sl2StageZeroA sl2StageZeroU) ∈
      twistSub sl2StageZeroA sl2StageZeroU 2 := by
    have hid : (sl2StageZeroA⁻¹ * cj sl2StageZeroA sl2StageZeroU)⁻¹ *
        cj sl2StageZeroA sl2StageZeroU =
        cj sl2StageZeroA (cj sl2StageZeroA sl2StageZeroU) := by unfold cj; group
    rwa [← hid]
  exact sl2StageZero_not_commute_conj
    (commute_left_of_mem_twistSub sl2StageZero_twistTest hcj_mem)

private theorem cm_eq_one_of_commute {G : Type u} [Group G] {x y : G} (h : Commute x y) :
    cm x y = 1 := by
  have hid : cm x y = x⁻¹ * y⁻¹ * (x * y) := by unfold cm cj; group
  rw [hid, h.eq]
  group

private theorem map_cm_hom {G : Type u} {H : Type v} [Group G] [Group H] (f : G →* H) (x y : G) :
    f (cm x y) = cm (f x) (f y) := by
  unfold cm cj
  simp only [map_mul, map_inv]

private theorem map_cj_hom {G : Type u} {H : Type v} [Group G] [Group H] (f : G →* H) (x y : G) :
    f (cj x y) = cj (f x) (f y) := by
  unfold cj
  simp only [map_mul, map_inv]

/-- **Unconditional Stage-0 `hbase` Theorem on `FreeGroup (Fin 2)`:**
For `a₀ = FreeGroup.of 0` and `u₀ = FreeGroup.of 1` in `F = FreeGroup (Fin 2)`, if stage `0` of
the relator filtration satisfies
`S 0 ⊆ {a₀ ^ 5, u₀ ^ 5, cm a₀ (cj a₀ u₀ * a₀ ^ (2 : ℤ) * (cj a₀ (u₀ ^ 2))⁻¹)}`, then the
base-stage separation hypothesis `hbase` of `twistGroup_infinite_of_graded_tower_injective` holds
unconditionally at `k = 2`. -/
theorem stageZero_freeGroup_coset_sep {S : ℕ → Set (FreeGroup (Fin 2))}
    (hS0 : S 0 ⊆
      {(FreeGroup.of 0 : FreeGroup (Fin 2)) ^ 5,
       (FreeGroup.of 1 : FreeGroup (Fin 2)) ^ 5,
       cm (FreeGroup.of 0)
         (cj (FreeGroup.of 0) (FreeGroup.of 1) * (FreeGroup.of 0) ^ (2 : ℤ) *
           (cj (FreeGroup.of 0) ((FreeGroup.of 1) ^ 2))⁻¹)}) :
    let a₀ : FreeGroup (Fin 2) := FreeGroup.of 0
    let u₀ : FreeGroup (Fin 2) := FreeGroup.of 1
    (((a₀⁻¹ * cj a₀ u₀ : FreeGroup (Fin 2)) :
      FreeGroup (Fin 2) ⧸ stageSub (twistBaseSet a₀ u₀ 2) S 0)) ≠
    ((cj a₀ u₀ : FreeGroup (Fin 2)) :
      FreeGroup (Fin 2) ⧸ stageSub (twistBaseSet a₀ u₀ 2) S 0) := by
  dsimp only
  let a₀ : FreeGroup (Fin 2) := FreeGroup.of 0
  let u₀ : FreeGroup (Fin 2) := FreeGroup.of 1
  let φ : FreeGroup (Fin 2) →* Equiv.Perm V25 :=
    FreeGroup.lift fun i : Fin 2 ↦ if i = 0 then sl2StageZeroA else sl2StageZeroU
  have hφ0 : φ (FreeGroup.of 0) = sl2StageZeroA := by simp [φ]
  have hφ1 : φ (FreeGroup.of 1) = sl2StageZeroU := by simp [φ]
  have hφa : φ a₀ = sl2StageZeroA := hφ0
  have hφu : φ u₀ = sl2StageZeroU := hφ1
  have hS0_ker : normalClosure (S 0) ≤ φ.ker := by
    apply normalClosure_le_normal
    intro r hr
    change r ∈ φ.ker
    rcases hS0 hr with rfl | hrest
    · rw [MonoidHom.mem_ker, map_pow, hφ0, sl2StageZeroA_pow_five]
    · rcases hrest with rfl | hcm
      · rw [MonoidHom.mem_ker, map_pow, hφ1, sl2StageZeroU_pow_five]
      · rw [Set.mem_singleton_iff.mp hcm, MonoidHom.mem_ker]
        simp only [map_cm_hom, map_cj_hom, map_mul, map_inv, map_pow, map_zpow, hφ0, hφ1]
        exact cm_eq_one_of_commute sl2StageZero_twistTest
  have hstage_map :
      stageSub (twistBaseSet a₀ u₀ 2) S 0 ≤
        (twistSub sl2StageZeroA sl2StageZeroU 2).comap φ := by
    unfold stageSub
    rw [closure_le]
    rintro z (hzH | hzN)
    · rw [SetLike.mem_coe, Subgroup.mem_comap]
      rcases hzH with rfl | hzw
      · rw [hφa]; exact subset_closure (by simp)
      · rw [Set.mem_singleton_iff.mp hzw]
        simp only [map_cj_hom, map_mul, map_inv, map_pow, map_zpow, hφa, hφu]
        exact subset_closure (by simp)
    · rw [SetLike.mem_coe, Subgroup.mem_comap]
      have h1 : φ z = 1 := hS0_ker hzN
      rw [h1]
      exact one_mem _
  intro heq
  have hmem := hstage_map (QuotientGroup.eq.mp heq)
  rw [Subgroup.mem_comap] at hmem
  apply sl2StageZero_coset_sep
  apply QuotientGroup.eq.mpr
  have hmap_diff :
      φ ((a₀⁻¹ * cj a₀ u₀)⁻¹ * cj a₀ u₀) =
        (sl2StageZeroA⁻¹ * cj sl2StageZeroA sl2StageZeroU)⁻¹ *
          cj sl2StageZeroA sl2StageZeroU := by
    simp only [cj, map_mul, map_inv, hφa, hφu]
  rwa [← hmap_diff]

end StageZeroLinearPermSeparation

/-! ### Section 6: Universal All-`m` Step-Norm `1/5` Overlap & Degree-3 Holonomy Obstructions -/

section UniversalStepNormOverlapAndHolonomy

/-- Non-identity syllable in the five-factor free product `*_{i=0}^4 C₅`, parameterized by factor
index `ch : ZMod 5` and non-zero exponent `exp : ZMod 5`. -/
structure Syl5 where
  /-- Free-factor index in `ℤ/5ℤ`. -/
  ch : ZMod 5
  /-- Non-zero exponent in `C₅ ≅ ℤ/5ℤ`. -/
  exp : ZMod 5
  /-- Free-product reducedness requires every syllable to be non-trivial in its factor. -/
  hexp : exp ≠ 0

/-- Cyclic factor shift `σ^s(a_c^e) = a_{c + s}^e`. -/
def shiftSyl (s : ZMod 5) (x : Syl5) : Syl5 :=
  ⟨x.ch + s, x.exp, x.hexp⟩

/-- Syllable inverse `(a_c^e)⁻¹ = a_c^{-e}` in `*_{i=0}^4 C₅`. -/
def invSyl (x : Syl5) : Syl5 :=
  ⟨x.ch, -x.exp, neg_ne_zero.mpr x.hexp⟩

/-- An infinite cyclic syllable stream satisfying the `m`-syllable step-norm recurrence
`W(t + m) = σ^s(W(t))` (satisfied by every cyclic step-norm `N_s(r)` of period length `m`). -/
def IsStepNormStream (m : ℕ) (s : ZMod 5) (W : ℕ → Syl5) : Prop :=
  ∀ t : ℕ, W (t + m) = shiftSyl s (W t)

private theorem eq_zero_of_two_mul_eq_zero_zmod5 {x : ZMod 5} (h : (2 : ZMod 5) * x = 0) :
    x = 0 := by
  have h5 : (5 : ZMod 5) = 0 := rfl
  calc
    x = (3 : ZMod 5) * ((2 : ZMod 5) * x) - (5 : ZMod 5) * x := by ring
    _ = 0 := by rw [h, h5]; ring

/-- **Universal All-`m` Same-Shift `m`-Syllable Uniqueness Theorem:**
For *every* period length `m ≥ 1` and shift `s : ZMod 5`, any two step-norm syllable streams of the
same shift `s` that agree on `m` consecutive syllables (`0 .. m - 1`) are identical everywhere
(hence two non-cancelling same-shift `m`-syllable step-norms share at most `m - 1` exact
syllables). -/
theorem stepNormStream_eq_of_same_shift_prefix {m : ℕ} (hm : 1 ≤ m) {s : ZMod 5}
    {W₁ W₂ : ℕ → Syl5} (hW₁ : IsStepNormStream m s W₁) (hW₂ : IsStepNormStream m s W₂)
    (hpref : ∀ t < m, W₁ t = W₂ t) :
    ∀ t : ℕ, W₁ t = W₂ t := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hlt : n < m
    · exact hpref n hlt
    · have hsub_lt : n - m < n := by omega
      have hsplit : n = (n - m) + m := by omega
      rw [hsplit, hW₁ (n - m), hW₂ (n - m), ih (n - m) hsub_lt]

/-- **Universal All-`m` Different-Shift Factor Mismatch at Syllable `m`:**
For *every* `m : ℕ` and distinct shifts `s₁ ≠ s₂` in `ZMod 5`, if two step-norm streams of shifts
`s₁, s₂` lie in the same free factor at index `0`, then at index `m` they lie in **strictly
distinct** free factors `(W₁ m).ch ≠ (W₂ m).ch` (forbidding both `(m + 1)`-syllable matches and
boundary factor coalescences, yielding the exact universal `2m / (10m) = 1/5` piece bound for all
`m ≥ 1`). -/
theorem stepNormStream_diff_shift_factor_mismatch_at_m (m : ℕ) {s₁ s₂ : ZMod 5}
    (hdiff : s₁ ≠ s₂) {W₁ W₂ : ℕ → Syl5}
    (hW₁ : IsStepNormStream m s₁ W₁) (hW₂ : IsStepNormStream m s₂ W₂)
    (hch0 : (W₁ 0).ch = (W₂ 0).ch) :
    (W₁ m).ch ≠ (W₂ m).ch := by
  have hm1 : W₁ m = shiftSyl s₁ (W₁ 0) := by simpa using hW₁ 0
  have hm2 : W₂ m = shiftSyl s₂ (W₂ 0) := by simpa using hW₂ 0
  rw [hm1, hm2]
  dsimp [shiftSyl]
  rw [hch0]
  intro heq
  exact hdiff (add_left_cancel heq)

/-- **Universal All-`m` Degree-3 Factor-Vertex Tight-Triple Obstruction:**
At any odd (factor) vertex `F`, three `2m`-half-edge rays among `m`-syllable step-norms of non-zero
clockwise shifts `s₁, s₂, s₃ ∈ (ℤ/5ℤ)ˣ` force `s₁ + s₂ = 0`, `s₂ + s₃ = 0`, and `s₃ + s₁ = 0` in
`ZMod 5`, which is impossible. -/
theorem no_degree_three_factor_tight_triple {s₁ s₂ s₃ : ZMod 5} (hs₁ : s₁ ≠ 0)
    (h12 : s₁ + s₂ = 0) (h23 : s₂ + s₃ = 0) (h31 : s₃ + s₁ = 0) :
    False := by
  have h2s : (2 : ZMod 5) * s₁ = 0 := by
    calc
      (2 : ZMod 5) * s₁ = (s₁ + s₂) + (s₃ + s₁) - (s₂ + s₃) := by ring
      _ = 0 := by rw [h12, h23, h31]; ring
  exact hs₁ (eq_zero_of_two_mul_eq_zero_zmod5 h2s)

/-- **Universal All-`m` Degree-3 Transition-Vertex Tight-Triple Obstruction:**
For *every* period length `m ≥ 1`, no three `m`-syllable step-norms (with any shifts
`s₁, s₂, s₃ : ZMod 5`) can meet at a degree-`3` transition vertex `X` along three `m`-syllable
free-product-reduced rays `U, V, W` (`V = σ^{s₁}(U⁻¹)`, `U = σ^{s₂}(W⁻¹)`, `W = σ^{s₃}(V⁻¹)`). -/
theorem no_degree_three_transition_tight_triple {m : ℕ} (hm : 1 ≤ m)
    (U V W : ℕ → Syl5)
    (hred : ∀ k : ℕ, k + 1 < m → (U k).ch ≠ (U (k + 1)).ch)
    (s₁ s₂ s₃ : ZMod 5)
    (hC₁ : ∀ k < m, V k = shiftSyl s₁ (invSyl (U (m - 1 - k))))
    (hC₂ : ∀ k < m, U k = shiftSyl s₂ (invSyl (W (m - 1 - k))))
    (hC₃ : ∀ k < m, W k = shiftSyl s₃ (invSyl (V (m - 1 - k)))) :
    False := by
  have hhol : ∀ k < m, U k = shiftSyl (s₁ + s₂ + s₃) (invSyl (U (m - 1 - k))) := by
    intro k hk
    have hrev1 : m - 1 - k < m := by omega
    have hrev2 : m - 1 - (m - 1 - k) = k := by omega
    rw [hC₂ k hk, hC₃ (m - 1 - k) hrev1, hrev2, hC₁ k hk]
    cases hU : U (m - 1 - k) with
    | mk ch exp hexp =>
      dsimp [shiftSyl, invSyl]
      congr 1
      · ring
      · ring
  let S : ZMod 5 := s₁ + s₂ + s₃
  have h2S : (2 : ZMod 5) * S = 0 := by
    have h0 : 0 < m := by omega
    have hr0 : m - 1 < m := by omega
    have hrr0 : m - 1 - (m - 1) = 0 := by omega
    have h1 := congrArg Syl5.ch (hhol 0 h0)
    have h2 := congrArg Syl5.ch (hhol (m - 1) hr0)
    rw [hrr0] at h2
    dsimp [shiftSyl, invSyl] at h1 h2
    change (U 0).ch = (U (m - 1)).ch + S at h1
    change (U (m - 1)).ch = (U 0).ch + S at h2
    have hcomb : (U 0).ch = (U 0).ch + (2 : ZMod 5) * S := by
      calc
        (U 0).ch = (U (m - 1)).ch + S := h1
        _ = ((U 0).ch + S) + S := by rw [h2]
        _ = (U 0).ch + (2 : ZMod 5) * S := by ring
    have hzero : (U 0).ch + (2 : ZMod 5) * S = (U 0).ch + 0 := by
      rw [← hcomb, add_zero]
    exact add_left_cancel hzero
  have hS0 : S = 0 := eq_zero_of_two_mul_eq_zero_zmod5 h2S
  have hself : ∀ k < m, U k = invSyl (U (m - 1 - k)) := by
    intro k hk
    have h := hhol k hk
    change U k = shiftSyl S (invSyl (U (m - 1 - k))) at h
    rw [hS0] at h
    rw [h]
    cases U (m - 1 - k) with
    | mk ch exp hexp =>
      dsimp [shiftSyl, invSyl]
      congr 1
      exact add_zero ch
  by_cases hodd : m % 2 = 1
  · let mid : ℕ := m / 2
    have hmid_lt : mid < m := by omega
    have hmid_rev : m - 1 - mid = mid := by omega
    have heq := hself mid hmid_lt
    rw [hmid_rev] at heq
    have hexp_eq : (U mid).exp = -(U mid).exp := congrArg Syl5.exp heq
    have h2exp : (2 : ZMod 5) * (U mid).exp = 0 := by
      calc
        (2 : ZMod 5) * (U mid).exp = (U mid).exp - (-(U mid).exp) := by ring
        _ = 0 := by rw [← hexp_eq, sub_self]
    exact (U mid).hexp (eq_zero_of_two_mul_eq_zero_zmod5 h2exp)
  · let q : ℕ := m / 2 - 1
    have hq_succ_lt : q + 1 < m := by omega
    have hq_lt : q < m := by omega
    have hq_rev : m - 1 - q = q + 1 := by omega
    have heq := congrArg Syl5.ch (hself q hq_lt)
    rw [hq_rev] at heq
    dsimp [invSyl] at heq
    exact hred q hq_succ_lt heq

end UniversalStepNormOverlapAndHolonomy

/-! ### Section 7: Exact Sphere Edge-Conservation & Harmonic Potential Radial Expansion (`BT9`) -/

section HarmonicPotentialRadialExpansion

/-- **Exact Bipartite Sphere Weighted Flow Conservation:**
For any involutive label inversion `invLbl` reversing `step`, any finsets `A, B : Finset V`, and
any additive commutative monoid weight `φ : V → Lbl → M`, summing `φ (step u l) (invLbl l)` over
forward steps from `A` into `B` equals summing `φ v l'` over backward steps from `B` into `A`. -/
theorem sphere_weighted_edge_conservation {V : Type u} [DecidableEq V]
    {Lbl : Type v} [Fintype Lbl] [DecidableEq Lbl]
    {M : Type*} [AddCommMonoid M]
    (step : V → Lbl → V) (invLbl : Lbl → Lbl)
    (hinv_invol : ∀ l : Lbl, invLbl (invLbl l) = l)
    (hstep_inv : ∀ u : V, ∀ l : Lbl, step (step u l) (invLbl l) = u)
    (A B : Finset V) (φ : V → Lbl → M) :
    ∑ u ∈ A, ∑ l ∈ Finset.univ.filter (fun l : Lbl ↦ step u l ∈ B),
        φ (step u l) (invLbl l) =
      ∑ v ∈ B, ∑ l' ∈ Finset.univ.filter (fun l' : Lbl ↦ step v l' ∈ A),
        φ v l' := by
  have hsum_prod (X Y : Finset V) (f : V × Lbl → M) :
      ∑ x ∈ X, ∑ l ∈ Finset.univ.filter (fun l : Lbl ↦ step x l ∈ Y), f (x, l) =
        ∑ p ∈ (X ×ˢ (Finset.univ : Finset Lbl)).filter (fun p ↦ step p.1 p.2 ∈ Y), f p := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_filter]
  rw [hsum_prod A B (fun p ↦ φ (step p.1 p.2) (invLbl p.2)),
    hsum_prod B A (fun q ↦ φ q.1 q.2)]
  let Φ : V × Lbl → V × Lbl := fun p ↦ (step p.1 p.2, invLbl p.2)
  have hΦ_invol (p : V × Lbl) : Φ (Φ p) = p := by
    rcases p with ⟨x, l⟩
    dsimp [Φ]
    rw [hstep_inv, hinv_invol]
  refine Finset.sum_nbij' Φ Φ ?_ ?_ (fun p _ ↦ hΦ_invol p) (fun q _ ↦ hΦ_invol q)
    (fun _ _ ↦ rfl)
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_prod, hstep_mem⟩
    have hu : p.1 ∈ A := (Finset.mem_product.mp hp_prod).1
    dsimp [Φ]
    rw [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hstep_mem, Finset.mem_univ _⟩, by rw [hstep_inv]; exact hu⟩
  · intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hq_prod, hstep_mem⟩
    have hv : q.1 ∈ B := (Finset.mem_product.mp hq_prod).1
    dsimp [Φ]
    rw [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hstep_mem, Finset.mem_univ _⟩, by rw [hstep_inv]; exact hv⟩

/-- **Exact Bipartite Sphere Edge-Conservation Identity:**
For any finsets `A, B : Finset V`, the sum of forward degrees from `A` into `B` equals the sum of
backward degrees from `B` into `A` with exact equality. -/
theorem sphere_fwd_sum_eq_back_sum {V : Type u} [DecidableEq V]
    {Lbl : Type v} [Fintype Lbl] [DecidableEq Lbl]
    (step : V → Lbl → V) (invLbl : Lbl → Lbl)
    (hinv_invol : ∀ l : Lbl, invLbl (invLbl l) = l)
    (hstep_inv : ∀ u : V, ∀ l : Lbl, step (step u l) (invLbl l) = u)
    (A B : Finset V) :
    ∑ u ∈ A, (Finset.univ.filter fun l : Lbl ↦ step u l ∈ B).card =
      ∑ v ∈ B, (Finset.univ.filter fun l' : Lbl ↦ step v l' ∈ A).card := by
  simp only [Finset.card_eq_sum_ones]
  exact sphere_weighted_edge_conservation step invLbl hinv_invol hstep_inv A B (fun _ _ ↦ (1 : ℕ))

/-- **Exact Harmonic Back-Degree Potential Conservation over `ℚ`:**
For any vertex potential `W : V → ℚ` such that every `v ∈ B` with `W v ≠ 0` has at least one step
back into `A`, summing `W (step u l) / back_deg(step u l)` over forward steps from `A` into `B`
recovers `∑ v ∈ B, W v` identically. -/
theorem sphere_potential_harmonic_conservation {V : Type u} [DecidableEq V]
    {Lbl : Type v} [Fintype Lbl] [DecidableEq Lbl]
    (step : V → Lbl → V) (invLbl : Lbl → Lbl)
    (hinv_invol : ∀ l : Lbl, invLbl (invLbl l) = l)
    (hstep_inv : ∀ u : V, ∀ l : Lbl, step (step u l) (invLbl l) = u)
    (A B : Finset V) (W : V → ℚ)
    (hback_pos : ∀ v ∈ B, W v ≠ 0 →
      1 ≤ (Finset.univ.filter fun l' : Lbl ↦ step v l' ∈ A).card) :
    ∑ u ∈ A, ∑ l ∈ Finset.univ.filter (fun l : Lbl ↦ step u l ∈ B),
        W (step u l) /
          ((Finset.univ.filter fun l' : Lbl ↦ step (step u l) l' ∈ A).card : ℚ) =
      ∑ v ∈ B, W v := by
  have hflow := sphere_weighted_edge_conservation step invLbl hinv_invol hstep_inv A B
    (fun v _ ↦ W v / ((Finset.univ.filter fun l' : Lbl ↦ step v l' ∈ A).card : ℚ))
  rw [hflow]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  by_cases hW : W v = 0
  · simp [hW]
  · have hpos : 0 < (Finset.univ.filter fun l' : Lbl ↦ step v l' ∈ A).card :=
      Nat.lt_of_lt_of_le Nat.zero_lt_one (hback_pos v hv hW)
    have hne : ((Finset.univ.filter fun l' : Lbl ↦ step v l' ∈ A).card : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
    exact mul_div_cancel₀ (W v) hne

/-- **Exact Harmonic Forward-Score Sphere Cardinality Formula:**
Whenever every `v ∈ B` has at least one backward step into `A`, `(|B| : ℚ)` equals the sum over
`u ∈ A` of `u`'s harmonic forward degree `η(u) = ∑_{l ∈ Fwd(u, B)} 1 / back_deg(step u l)`. -/
theorem sphere_card_eq_sum_harmonic_fwd {V : Type u} [DecidableEq V]
    {Lbl : Type v} [Fintype Lbl] [DecidableEq Lbl]
    (step : V → Lbl → V) (invLbl : Lbl → Lbl)
    (hinv_invol : ∀ l : Lbl, invLbl (invLbl l) = l)
    (hstep_inv : ∀ u : V, ∀ l : Lbl, step (step u l) (invLbl l) = u)
    (A B : Finset V)
    (hback_pos : ∀ v ∈ B,
      1 ≤ (Finset.univ.filter fun l' : Lbl ↦ step v l' ∈ A).card) :
    (B.card : ℚ) =
      ∑ u ∈ A, ∑ l ∈ Finset.univ.filter (fun l : Lbl ↦ step u l ∈ B),
        (1 : ℚ) /
          ((Finset.univ.filter fun l' : Lbl ↦ step (step u l) l' ∈ A).card : ℚ) := by
  have hcons := sphere_potential_harmonic_conservation step invLbl hinv_invol hstep_inv A B
    (fun _ ↦ (1 : ℚ)) (fun v hv _ ↦ hback_pos v hv)
  rw [hcons, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- **Submartingale / Perron–Frobenius Potential Exponential Sphere Growth:**
If `W : V → ℚ` satisfies `lam * W u ≤ ∑_{l ∈ Fwd_r(u)} W(step u l) / back_{r+1}(step u l)` on all
spheres `S r` (`r ≥ 1`) with `0 ≤ lam`, then `lam ^ n * ∑_{S 1} W ≤ ∑_{S (n + 1)} W` for every
`n : ℕ` (allowing rare `back_deg = 10` vertices and dead-end `W = 0` vertices). -/
theorem sphere_potential_exponential_growth {V : Type u} [DecidableEq V]
    {Lbl : Type v} [Fintype Lbl] [DecidableEq Lbl]
    (step : V → Lbl → V) (invLbl : Lbl → Lbl)
    (hinv_invol : ∀ l : Lbl, invLbl (invLbl l) = l)
    (hstep_inv : ∀ u : V, ∀ l : Lbl, step (step u l) (invLbl l) = u)
    (S : ℕ → Finset V) (W : V → ℚ) {lam : ℚ} (hlam_nonneg : 0 ≤ lam)
    (hback_pos : ∀ r ≥ 1, ∀ v ∈ S (r + 1), W v ≠ 0 →
      1 ≤ (Finset.univ.filter fun l' : Lbl ↦ step v l' ∈ S r).card)
    (hexp_step : ∀ r ≥ 1, ∀ u ∈ S r,
      lam * W u ≤ ∑ l ∈ Finset.univ.filter (fun l : Lbl ↦ step u l ∈ S (r + 1)),
        W (step u l) /
          ((Finset.univ.filter fun l' : Lbl ↦ step (step u l) l' ∈ S r).card : ℚ))
    (n : ℕ) :
    lam ^ n * (∑ u ∈ S 1, W u) ≤ ∑ v ∈ S (n + 1), W v := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hr : 1 ≤ n + 1 := Nat.succ_pos n
    have hcons := sphere_potential_harmonic_conservation step invLbl hinv_invol hstep_inv
      (S (n + 1)) (S (n + 2)) W (hback_pos (n + 1) hr)
    calc
      lam ^ (n + 1) * (∑ u ∈ S 1, W u)
        = lam * (lam ^ n * (∑ u ∈ S 1, W u)) := by rw [pow_succ', mul_assoc]
      _ ≤ lam * (∑ u ∈ S (n + 1), W u) := mul_le_mul_of_nonneg_left ih hlam_nonneg
      _ = ∑ u ∈ S (n + 1), lam * W u := Finset.mul_sum _ _ _
      _ ≤ ∑ u ∈ S (n + 1), ∑ l ∈ Finset.univ.filter (fun l : Lbl ↦ step u l ∈ S (n + 2)),
            W (step u l) /
              ((Finset.univ.filter fun l' : Lbl ↦ step (step u l) l' ∈ S (n + 1)).card : ℚ) :=
          Finset.sum_le_sum fun u hu ↦ hexp_step (n + 1) hr u hu
      _ = ∑ v ∈ S (n + 2), W v := hcons

private theorem rat_bernoulli_pow {δ : ℚ} (hδ : 0 ≤ δ) (n : ℕ) :
    1 + (n : ℚ) * δ ≤ (1 + δ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1δ : 0 ≤ 1 + δ := by
      have : (0 : ℚ) ≤ 1 := zero_le_one
      exact add_nonneg this hδ
    have hmul : (1 + (n : ℚ) * δ) * (1 + δ) ≤ (1 + δ) ^ n * (1 + δ) :=
      mul_le_mul_of_nonneg_right ih h1δ
    have hnn : 0 ≤ (n : ℚ) * δ * δ :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hδ) hδ
    calc
      1 + ((n + 1 : ℕ) : ℚ) * δ
        = 1 + ((n : ℚ) + 1) * δ := by rw [Nat.cast_add, Nat.cast_one]
      _ ≤ 1 + ((n : ℚ) + 1) * δ + (n : ℚ) * δ * δ := le_add_of_nonneg_right hnn
      _ = (1 + (n : ℚ) * δ) * (1 + δ) := by ring
      _ ≤ (1 + δ) ^ n * (1 + δ) := hmul
      _ = (1 + δ) ^ (n + 1) := by rw [pow_succ]

/-- **Unbounded Sphere Growth Under Harmonic Potential Expansion (`1 < lam`):**
If `W : V → ℚ` is bounded above by `W_max > 0`, has `0 < ∑_{S 1} W`, and satisfies harmonic
potential expansion with `1 < lam`, then `∀ M : ℕ, ∃ n : ℕ, M < (S (n + 1)).card`. -/
theorem sphere_card_unbounded_of_harmonic_potential {V : Type u} [DecidableEq V]
    {Lbl : Type v} [Fintype Lbl] [DecidableEq Lbl]
    (step : V → Lbl → V) (invLbl : Lbl → Lbl)
    (hinv_invol : ∀ l : Lbl, invLbl (invLbl l) = l)
    (hstep_inv : ∀ u : V, ∀ l : Lbl, step (step u l) (invLbl l) = u)
    (S : ℕ → Finset V) (W : V → ℚ) {W_max lam : ℚ}
    (hW_max_pos : 0 < W_max) (hlam_gt : 1 < lam)
    (hS1_pos : 0 < ∑ u ∈ S 1, W u)
    (hW_upper : ∀ r ≥ 1, ∀ v ∈ S (r + 1), W v ≤ W_max)
    (hback_pos : ∀ r ≥ 1, ∀ v ∈ S (r + 1), W v ≠ 0 →
      1 ≤ (Finset.univ.filter fun l' : Lbl ↦ step v l' ∈ S r).card)
    (hexp_step : ∀ r ≥ 1, ∀ u ∈ S r,
      lam * W u ≤ ∑ l ∈ Finset.univ.filter (fun l : Lbl ↦ step u l ∈ S (r + 1)),
        W (step u l) /
          ((Finset.univ.filter fun l' : Lbl ↦ step (step u l) l' ∈ S r).card : ℚ))
    (M : ℕ) :
    ∃ n : ℕ, M < (S (n + 1)).card := by
  let W₁ : ℚ := ∑ u ∈ S 1, W u
  let δ : ℚ := lam - 1
  have hδ_pos : 0 < δ := sub_pos.mpr hlam_gt
  have hW₁δ_pos : 0 < W₁ * δ := mul_pos hS1_pos hδ_pos
  obtain ⟨k, hk⟩ := exists_nat_gt (((M : ℚ) + 1) * W_max / (W₁ * δ))
  let n : ℕ := k + 1
  have hn_gt : ((M : ℚ) + 1) * W_max / (W₁ * δ) < (n : ℚ) := by
    refine lt_of_lt_of_le hk ?_
    exact_mod_cast Nat.le_succ k
  refine ⟨n, ?_⟩
  have hlam_nn : 0 ≤ lam := le_of_lt (lt_trans zero_lt_one hlam_gt)
  have hexp := sphere_potential_exponential_growth step invLbl hinv_invol hstep_inv S W hlam_nn
    hback_pos hexp_step n
  have hbern := rat_bernoulli_pow (le_of_lt hδ_pos) n
  have h1δ_eq : 1 + δ = lam := by dsimp [δ]; ring
  rw [h1δ_eq] at hbern
  have hmul_gt : ((M : ℚ) + 1) * W_max < (n : ℚ) * (W₁ * δ) :=
    (div_lt_iff₀ hW₁δ_pos).mp hn_gt
  have hupper : ∑ v ∈ S (n + 1), W v ≤ ((S (n + 1)).card : ℚ) * W_max := by
    calc
      ∑ v ∈ S (n + 1), W v ≤ ∑ _v ∈ S (n + 1), W_max :=
        Finset.sum_le_sum (hW_upper (k + 1) (Nat.succ_pos k))
      _ = ((S (n + 1)).card : ℚ) * W_max := by rw [Finset.sum_const, nsmul_eq_mul]
  have hchain : ((M : ℚ) + 1) * W_max < ((S (n + 1)).card : ℚ) * W_max := by
    calc
      ((M : ℚ) + 1) * W_max < (n : ℚ) * (W₁ * δ) := hmul_gt
      _ < W₁ + (n : ℚ) * (W₁ * δ) := lt_add_of_pos_left _ hS1_pos
      _ = (1 + (n : ℚ) * δ) * W₁ := by ring
      _ ≤ lam ^ n * W₁ := mul_le_mul_of_nonneg_right hbern (le_of_lt hS1_pos)
      _ ≤ ∑ v ∈ S (n + 1), W v := hexp
      _ ≤ ((S (n + 1)).card : ℚ) * W_max := hupper
  have hlt_q : (M : ℚ) < ((S (n + 1)).card : ℚ) := by
    have h1 : (M : ℚ) + 1 < ((S (n + 1)).card : ℚ) :=
      lt_of_mul_lt_mul_right hchain (le_of_lt hW_max_pos)
    have h0 : (M : ℚ) < (M : ℚ) + 1 := lt_add_one (M : ℚ)
    exact lt_trans h0 h1
  exact_mod_cast hlt_q

/-- **Harmonic Potential Radial-Expansion Infinitude Criterion for `TwistGroup k` (`BT9`):**
Any potential `W : TwistGroup k ⧸ H → ℚ` satisfying harmonic potential expansion (`1 < lam`) across
the spheres `S r` (`r ≥ 1`) forces `¬ Finite (TwistGroup k)` without requiring any uniform upper
bound `b_max` on vertex back-degrees. -/
theorem twistGroup_infinite_of_harmonic_potential (k : ℤ)
    (H : Subgroup (TwistGroup k)) [DecidableEq (TwistGroup k ⧸ H)]
    {Lbl : Type v} [Fintype Lbl] [DecidableEq Lbl]
    (step : (TwistGroup k ⧸ H) → Lbl → (TwistGroup k ⧸ H)) (invLbl : Lbl → Lbl)
    (hinv_invol : ∀ l : Lbl, invLbl (invLbl l) = l)
    (hstep_inv : ∀ u : TwistGroup k ⧸ H, ∀ l : Lbl, step (step u l) (invLbl l) = u)
    (S : ℕ → Finset (TwistGroup k ⧸ H)) (W : (TwistGroup k ⧸ H) → ℚ) {W_max lam : ℚ}
    (hW_max_pos : 0 < W_max) (hlam_gt : 1 < lam)
    (hS1_pos : 0 < ∑ u ∈ S 1, W u)
    (hW_upper : ∀ r ≥ 1, ∀ v ∈ S (r + 1), W v ≤ W_max)
    (hback_pos : ∀ r ≥ 1, ∀ v ∈ S (r + 1), W v ≠ 0 →
      1 ≤ (Finset.univ.filter fun l' : Lbl ↦ step v l' ∈ S r).card)
    (hexp_step : ∀ r ≥ 1, ∀ u ∈ S r,
      lam * W u ≤ ∑ l ∈ Finset.univ.filter (fun l : Lbl ↦ step u l ∈ S (r + 1)),
        W (step u l) /
          ((Finset.univ.filter fun l' : Lbl ↦ step (step u l) l' ∈ S r).card : ℚ)) :
    ¬ Finite (TwistGroup k) := by
  intro hfinG
  have hfinQ : Finite (TwistGroup k ⧸ H) :=
    Finite.of_surjective (QuotientGroup.mk : TwistGroup k → TwistGroup k ⧸ H)
      QuotientGroup.mk_surjective
  let _ : Fintype (TwistGroup k ⧸ H) := Fintype.ofFinite (TwistGroup k ⧸ H)
  obtain ⟨n, hn⟩ := sphere_card_unbounded_of_harmonic_potential step invLbl hinv_invol hstep_inv
    S W hW_max_pos hlam_gt hS1_pos hW_upper hback_pos hexp_step
    (Fintype.card (TwistGroup k ⧸ H))
  have hle : (S (n + 1)).card ≤ Fintype.card (TwistGroup k ⧸ H) := Finset.card_le_univ _
  omega

/-- **Harmonic Potential Radial-Expansion Bridge to `B(2,5) = Burnside.Free.B` (`BT9`):**
Under the hypotheses of `twistGroup_infinite_of_harmonic_potential` for *any* `k : ℤ`,
`Burnside.Free.B` is infinite. -/
theorem free_infinite_of_twistGroup_harmonic_potential (k : ℤ)
    (H : Subgroup (TwistGroup k)) [DecidableEq (TwistGroup k ⧸ H)]
    {Lbl : Type v} [Fintype Lbl] [DecidableEq Lbl]
    (step : (TwistGroup k ⧸ H) → Lbl → (TwistGroup k ⧸ H)) (invLbl : Lbl → Lbl)
    (hinv_invol : ∀ l : Lbl, invLbl (invLbl l) = l)
    (hstep_inv : ∀ u : TwistGroup k ⧸ H, ∀ l : Lbl, step (step u l) (invLbl l) = u)
    (S : ℕ → Finset (TwistGroup k ⧸ H)) (W : (TwistGroup k ⧸ H) → ℚ) {W_max lam : ℚ}
    (hW_max_pos : 0 < W_max) (hlam_gt : 1 < lam)
    (hS1_pos : 0 < ∑ u ∈ S 1, W u)
    (hW_upper : ∀ r ≥ 1, ∀ v ∈ S (r + 1), W v ≤ W_max)
    (hback_pos : ∀ r ≥ 1, ∀ v ∈ S (r + 1), W v ≠ 0 →
      1 ≤ (Finset.univ.filter fun l' : Lbl ↦ step v l' ∈ S r).card)
    (hexp_step : ∀ r ≥ 1, ∀ u ∈ S r,
      lam * W u ≤ ∑ l ∈ Finset.univ.filter (fun l : Lbl ↦ step u l ∈ S (r + 1)),
        W (step u l) /
          ((Finset.univ.filter fun l' : Lbl ↦ step (step u l) l' ∈ S r).card : ℚ)) :
    ¬ Finite Burnside.Free.B :=
  (free_infinite_of_twistGroup_infinite k).1
    (twistGroup_infinite_of_harmonic_potential k H step invLbl hinv_invol hstep_inv S W
      hW_max_pos hlam_gt hS1_pos hW_upper hback_pos hexp_step)

end HarmonicPotentialRadialExpansion

/-! ### Section 8: Stage-1a `Five`-Free Positive Triples & Graded Control Equivalences (`BT8`) -/

section Stage1aPositiveTriplesAndFiniteControls

private theorem stage1a_compare_norms {G : Type u} [Group G] {a u : G}
    (hu : u ^ 5 = 1) (h2 : (a * (u ^ 2)⁻¹) ^ 5 = 1) (h4 : (a * (u ^ 4)⁻¹) ^ 5 = 1) :
    let b := cj a u
    let c := cj b u
    let d := cj c u
    a * c * a⁻¹ = d⁻¹ * b⁻¹ * d * c * b := by
  let b := cj a u
  let c := cj b u
  let d := cj c u
  let e := cj d u
  have hau : (a * u) ^ 5 = 1 := by
    have heq : a * u = a * (u ^ 4)⁻¹ * u ^ 5 := by
      simp only [pow_succ, pow_zero, one_mul]
      group
    rw [heq, hu, mul_one, h4]
  have two : a * c * e * b * d = 1 := by
    have five (x : G) : x ^ 5 = x * x * x * x * x := by
      simp only [pow_succ, pow_zero, one_mul]
    calc
      a * c * e * b * d = a * c * e * cj b (u ^ 5) * cj d (u ^ 5) := by
        rw [hu]; simp [cj]
      _ = (a * (u ^ 2)⁻¹) ^ 5 * (u ^ 5) ^ 2 := by
        unfold e d c b cj
        rw [five (a * (u ^ 2)⁻¹)]
        group
      _ = 1 := by rw [h2, hu]; simp
  have back : a * e * d * c * b = 1 := by
    calc
      a * e * d * c * b = cj a (u ^ 5) * e * d * c * b := by rw [hu]; simp [cj]
      _ = (u ^ 5)⁻¹ * (a * u) ^ 5 := by
        unfold e d c b cj
        simp only [pow_succ, pow_zero, one_mul]
        group
      _ = 1 := by rw [hu, hau]; simp
  have ae : a * e = b⁻¹ * c⁻¹ * d⁻¹ := by
    calc
      a * e = a * e * d * c * b * (b⁻¹ * c⁻¹ * d⁻¹) := by group
      _ = b⁻¹ * c⁻¹ * d⁻¹ := by rw [back, one_mul]
  change a * c * a⁻¹ = d⁻¹ * b⁻¹ * d * c * b
  calc
    a * c * a⁻¹ = a * c * e * b * d * (d⁻¹ * b⁻¹ * (a * e)⁻¹) := by group
    _ = d⁻¹ * b⁻¹ * d * c * b := by rw [two, ae]; group

private theorem stage1a_twist_conj {G : Type u} [Group G] {a b c t : G}
    (ht : Commute a (b * t * c⁻¹)) :
    c⁻¹ * a * c = t⁻¹ * b⁻¹ * a * b * t := by
  calc
    c⁻¹ * a * c = t⁻¹ * b⁻¹ * (b * t * c⁻¹ * a) * c := by group
    _ = t⁻¹ * b⁻¹ * a * b * t := by rw [← ht.eq]; group

/-- **Stage-1a `Five`-Free Positive-Triple Identity for Arbitrary `k : ℤ`:**
In *any* group `G`, `u ^ 5 = 1`, `TwistTest a u k`, and just two 1-syllable step-norms
`(a * (u ^ 2)⁻¹) ^ 5 = 1` and `(a * (u ^ 4)⁻¹) ^ 5 = 1` (without `Five G` or even `a ^ 5 = 1`)
already force the positive 3-conjugate relation
`cj E (a ^ k * a⁻¹ * u⁻¹) * E * cj E (a ^ k * cj a u) = 1` on `E = cm a (cj a u)`. -/
theorem stage1a_positiveTriple {G : Type u} [Group G] {a u : G} {k : ℤ}
    (hu : u ^ 5 = 1) (h2 : (a * (u ^ 2)⁻¹) ^ 5 = 1) (h4 : (a * (u ^ 4)⁻¹) ^ 5 = 1)
    (ht : TwistTest a u k) :
    let b := cj a u
    let E := cm a b
    cj E (a ^ k * a⁻¹ * u⁻¹) * E * cj E (a ^ k * b) = 1 := by
  let b := cj a u
  let c := cj b u
  let d := cj c u
  let E := cm a b
  let V := cm b c
  have hc_eq : cj a (u ^ 2) = c := by unfold c b cj; rw [pow_two]; group
  have hd_eq : cj b (u ^ 2) = d := by unfold d c cj; rw [pow_two]; group
  have t : Commute a (b * a ^ k * c⁻¹) := by
    have h0 : Commute a (cj a u * a ^ k * (cj a (u ^ 2))⁻¹) := ht
    rwa [hc_eq] at h0
  have s : Commute b (c * b ^ k * d⁻¹) := by
    have h1 : TwistTest b u k := by
      simpa [b, pow_one] using twistTest_row_shift ht 1
    unfold TwistTest at h1
    rwa [hd_eq] at h1
  have f : cj E (a ^ k * a⁻¹) = c⁻¹ * (a * c * a⁻¹) := by
    calc
      cj E (a ^ k * a⁻¹) = (c⁻¹ * a * c) * a⁻¹ := by
        rw [stage1a_twist_conj t]; unfold E cm cj; group
      _ = c⁻¹ * (a * c * a⁻¹) := by group
  have g : d⁻¹ * b⁻¹ * d = (b ^ k)⁻¹ * c⁻¹ * b⁻¹ * c * b ^ k := by
    simpa [mul_assoc] using congrArg Inv.inv (stage1a_twist_conj s)
  have r : cj E (a ^ k * a⁻¹) * V * cj V (b ^ k * c) = 1 := by
    have q : a * c * a⁻¹ = d⁻¹ * b⁻¹ * d * c * b := stage1a_compare_norms hu h2 h4
    rw [f, q, g]
    unfold V cm cj
    group
  have j : cj V u⁻¹ = E := by unfold E V c b cm cj; group
  have hbk : b ^ k = u⁻¹ * a ^ k * u := by
    let φ : G ≃* G := MulAut.conj u⁻¹
    have hφ (w : G) : cj w u = φ w := by
      change cj w u = u⁻¹ * w * (u⁻¹)⁻¹
      unfold cj; group
    have hpow : cj (a ^ k) u = (cj a u) ^ k := by
      rw [hφ, hφ, map_zpow]
    simpa [b, cj] using hpow.symm
  have l : cj (cj V (b ^ k * c)) u⁻¹ = cj E (a ^ k * b) := by
    rw [← j, hbk]
    unfold c b cj
    group
  change cj E (a ^ k * a⁻¹ * u⁻¹) * E * cj E (a ^ k * b) = 1
  calc
    cj E (a ^ k * a⁻¹ * u⁻¹) * E * cj E (a ^ k * b)
      = cj (cj E (a ^ k * a⁻¹) * V * cj V (b ^ k * c)) u⁻¹ := by
          rw [← l, ← j]; unfold cj; group
    _ = 1 := by rw [r]; simp [cj]

/-- **Stage-1a `Five`-Free Inverse-Row Positive-Triple Identity for Arbitrary `k : ℤ`:**
In *any* group `G`, `u ^ 5 = 1`, `TwistTest a u k`, and the remaining two 1-syllable step-norms
`(a * u⁻¹) ^ 5 = 1` and `(a * (u ^ 3)⁻¹) ^ 5 = 1` force the second positive 3-conjugate relation
`cj E (a ^ k * cj a u * u⁻¹) * E * cj E (a ^ k * (cj a (u ^ 2))⁻¹) = 1` on `E = cm a (cj a u)`. -/
theorem stage1a_inverseRowTriple {G : Type u} [Group G] {a u : G} {k : ℤ}
    (hu : u ^ 5 = 1) (h1 : (a * u⁻¹) ^ 5 = 1) (h3 : (a * (u ^ 3)⁻¹) ^ 5 = 1)
    (ht : TwistTest a u k) :
    let b := cj a u
    let c := cj a (u ^ 2)
    let E := cm a b
    cj E (a ^ k * b * u⁻¹) * E * cj E (a ^ k * c⁻¹) = 1 := by
  let b := cj a u
  let c := cj b u
  let d := cj c u
  let E := cm a b
  let V := cm b c
  have hc_eq : cj a (u ^ 2) = c := by unfold c b cj; rw [pow_two]; group
  have hd_eq : cj b (u ^ 2) = d := by unfold d c cj; rw [pow_two]; group
  have hconj_pow5 (x g : G) (hx : x ^ 5 = 1) : (g⁻¹ * x * g) ^ 5 = 1 := by
    let φ : G ≃* G := MulAut.conj g⁻¹
    have hφ : g⁻¹ * x * g = φ x := by
      change g⁻¹ * x * g = g⁻¹ * x * (g⁻¹)⁻¹
      group
    rw [hφ, ← map_pow, hx, map_one]
  have hinv2 : (a⁻¹ * (u ^ 2)⁻¹) ^ 5 = 1 := by
    have h53 : u ^ 5 = u ^ 3 * u ^ 2 := by rw [← pow_add]
    have heq : (a⁻¹ * (u ^ 2)⁻¹)⁻¹ = (u ^ 2) * (a * (u ^ 3)⁻¹ * u ^ 5) * (u ^ 2)⁻¹ := by
      rw [h53]
      group
    rw [hu, mul_one] at heq
    have h5inv : ((a⁻¹ * (u ^ 2)⁻¹)⁻¹) ^ 5 = 1 := by
      rw [heq]
      simpa using hconj_pow5 (a * (u ^ 3)⁻¹) (u ^ 2)⁻¹ h3
    rw [inv_pow] at h5inv
    exact inv_eq_one.mp h5inv
  have hinv4 : (a⁻¹ * (u ^ 4)⁻¹) ^ 5 = 1 := by
    have h51 : u ^ 5 = u ^ 1 * u ^ 4 := by rw [← pow_add]
    have heq : (a⁻¹ * (u ^ 4)⁻¹)⁻¹ = (u ^ 4) * (a * u⁻¹ * u ^ 5) * (u ^ 4)⁻¹ := by
      rw [h51, pow_one]
      group
    rw [hu, mul_one] at heq
    have h5inv : ((a⁻¹ * (u ^ 4)⁻¹)⁻¹) ^ 5 = 1 := by
      rw [heq]
      simpa using hconj_pow5 (a * u⁻¹) (u ^ 4)⁻¹ h1
    rw [inv_pow] at h5inv
    exact inv_eq_one.mp h5inv
  have t : Commute a (b * a ^ k * c⁻¹) := by
    have h0 : Commute a (cj a u * a ^ k * (cj a (u ^ 2))⁻¹) := ht
    rwa [hc_eq] at h0
  have s : Commute b (c * b ^ k * d⁻¹) := by
    have h0 : TwistTest b u k := by
      simpa [b, pow_one] using twistTest_row_shift ht 1
    unfold TwistTest at h0
    rwa [hd_eq] at h0
  have f : cj E (a ^ k) = cm a c := by
    calc
      cj E (a ^ k) = a⁻¹ * (c⁻¹ * a * c) := by
        rw [stage1a_twist_conj t]; unfold E cm cj; group
      _ = cm a c := by unfold cm cj; group
  have g : cj V (b ^ k) = cm b d := by
    calc
      cj V (b ^ k) = b⁻¹ * (d⁻¹ * b * d) := by
        rw [stage1a_twist_conj s]; unfold V cm cj; group
      _ = cm b d := by unfold cm cj; group
  have q : a⁻¹ * c⁻¹ * a = d * b * d⁻¹ * c⁻¹ * b⁻¹ := by
    simpa [b, c, d, cj, mul_assoc] using stage1a_compare_norms hu hinv2 hinv4
  have r : cj (cj E (a ^ k)) b * V * cj (cj V (b ^ k)) d⁻¹ = 1 := by
    rw [f, g]
    calc
      cj (cm a c) b * V * cj (cm b d) d⁻¹
        = b⁻¹ * (a⁻¹ * c⁻¹ * a) * b * c * d * b⁻¹ * d⁻¹ * b := by unfold V cm cj; group
      _ = 1 := by rw [q]; group
  have j : cj V u⁻¹ = E := by unfold E V c b cm cj; group
  have hbk : b ^ k = u⁻¹ * a ^ k * u := by
    let φ : G ≃* G := MulAut.conj u⁻¹
    have hφ (w : G) : cj w u = φ w := by
      change cj w u = u⁻¹ * w * (u⁻¹)⁻¹
      unfold cj; group
    have hpow : cj (a ^ k) u = (cj a u) ^ k := by
      rw [hφ, hφ, map_zpow]
    simpa [b, cj] using hpow.symm
  have l : cj (cj (cj V (b ^ k)) d⁻¹) u⁻¹ = cj E (a ^ k * c⁻¹) := by
    rw [← j, hbk]
    unfold d c b cj
    group
  rw [hc_eq]
  change cj E (a ^ k * b * u⁻¹) * E * cj E (a ^ k * c⁻¹) = 1
  calc
    cj E (a ^ k * b * u⁻¹) * E * cj E (a ^ k * c⁻¹)
      = cj (cj (cj E (a ^ k)) b * V * cj (cj V (b ^ k)) d⁻¹) u⁻¹ := by
          rw [← l, ← j]; unfold cj; group
    _ = 1 := by rw [r]; simp [cj]

/-- **Stage-1a Self-Commutation (`C₁`) Reduction of the Positive Triple:**
Under the Stage-1a hypotheses of `stage1a_positiveTriple` together with the `BT1` finite-control
commutation `Commute a (cm a (cj a u))`, the positive triple collapses to the `k`-independent
3-term relation `cj E u⁻¹ * E * cj E (cj a u) = 1` (explaining why `C₁ : [a_i, E_i] = 1` collapses
the 7-relator Stage-1a group to `25` cosets without any 2-syllable fifth powers). -/
theorem stage1a_positiveTriple_of_commute_self_cm {G : Type u} [Group G] {a u : G} {k : ℤ}
    (hu : u ^ 5 = 1) (h2 : (a * (u ^ 2)⁻¹) ^ 5 = 1) (h4 : (a * (u ^ 4)⁻¹) ^ 5 = 1)
    (ht : TwistTest a u k) (hcomm : Commute a (cm a (cj a u))) :
    let b := cj a u
    let E := cm a b
    cj E u⁻¹ * E * cj E b = 1 := by
  let b := cj a u
  let E := cm a b
  have hpos := stage1a_positiveTriple hu h2 h4 ht
  dsimp only at hpos
  have hE_zpow (m : ℤ) : cj E (a ^ m) = E := by
    have hc : Commute (a ^ m) E := hcomm.zpow_left m
    calc
      cj E (a ^ m) = (a ^ m)⁻¹ * (E * a ^ m) := by unfold cj; group
      _ = (a ^ m)⁻¹ * (a ^ m * E) := by rw [hc.eq]
      _ = E := by group
  have h1 : cj E (a ^ k * a⁻¹ * u⁻¹) = cj E u⁻¹ := by
    have hm : a ^ k * a⁻¹ = a ^ (k - 1) := by rw [zpow_sub, zpow_one]
    have hmul (x s t : G) : cj x (s * t) = cj (cj x s) t := by unfold cj; group
    rw [hm, hmul, hE_zpow]
  have h3 : cj E (a ^ k * b) = cj E b := by
    have hmul (x s t : G) : cj x (s * t) = cj (cj x s) t := by unfold cj; group
    rw [hmul, hE_zpow]
  change cj E u⁻¹ * E * cj E b = 1
  rwa [h1, h3] at hpos

/-- Iterated adjacent Engel sequence `adjEngelSeq x y 0 = x`,
`adjEngelSeq x y (n + 1) = cm (adjEngelSeq x y n) y`. -/
def adjEngelSeq {G : Type u} [Group G] (x y : G) : ℕ → G
  | 0 => x
  | n + 1 => cm (adjEngelSeq x y n) y

private theorem adjEngel_step_finite {G : Type u} [Group G] (h5 : Five G) (x y : G) :
    Finite (closure ({cm x y, y} : Set G)) ↔ Finite (closure ({x, y} : Set G)) := by
  have he : closure ({cm x y, y} : Set G) = closure ({cm y x, y} : Set G) := by
    rw [Burnside.Triangle.cm_swap y x]
    apply le_antisymm <;> apply (closure_le _).mpr <;> apply Set.pair_subset_iff.mpr
    · exact ⟨(closure ({cm y x, y} : Set G)).inv_mem (subset_closure (Set.mem_insert _ _)),
        subset_closure (by simp)⟩
    · refine ⟨?_, subset_closure (by simp)⟩
      change cm y x ∈ closure ({(cm y x)⁻¹, y} : Set G)
      simpa only [inv_inv] using (closure ({(cm y x)⁻¹, y} : Set G)).inv_mem
        (show (cm y x)⁻¹ ∈ _ from subset_closure (Set.mem_insert _ _))
  have he' : closure ({cm y x, y} : Set G) = closure ({y, cj y x} : Set G) :=
    Burnside.Fibonacci.stage_succ y x 0
  rw [he, he', Burnside.Single.adjacent h5, Set.pair_comm y x]

private theorem adjEngel_iterate_finite {G : Type u} [Group G] (h5 : Five G) (x y : G) (n : ℕ) :
    Finite (closure ({adjEngelSeq x y n, y} : Set G)) ↔ Finite (closure ({x, y} : Set G)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [adjEngelSeq, adjEngel_step_finite h5, ih]

/-- **Universal Mark-Edge Finiteness Criterion Under `Five G`:**
If `E = cm a (cj a u)` commutes with its adjacent translate `cj E (cj a u)`, then `closure {a, u}`
is finite (combining `Fibonacci.finite_pair`, `adjEngel_step_finite`, and `Single.adjacent`). -/
theorem finite_pair_of_commute_mark_edge {G : Type u} [Group G] (h5 : Five G) {a u : G}
    (hco : Commute (cm a (cj a u)) (cj (cm a (cj a u)) (cj a u))) :
    Finite (closure ({a, u} : Set G)) :=
  (Burnside.Single.adjacent h5 a u).mp
    ((adjEngel_step_finite h5 a (cj a u)).mp (Burnside.Fibonacci.finite_pair h5 hco))

/-- **Mark-Edge Commutation Equivalence for `TwistGroup k` (`∀ k : ℤ`):**
For every integer offset `k : ℤ`, `TwistGroup k` is finite if and only if
`E_k = cm (twistA k) (cj (twistA k) (twistU k))` commutes with
`cj E_k (cj (twistA k) (twistU k))`. -/
theorem twistGroup_finite_iff_commute_mark_edge (k : ℤ) :
    Finite (TwistGroup k) ↔
      Commute (cm (twistA k) (cj (twistA k) (twistU k)))
        (cj (cm (twistA k) (cj (twistA k) (twistU k))) (cj (twistA k) (twistU k))) := by
  constructor
  · intro hfin
    have hcomm : Commute (twistA k) (cj (twistA k) (twistU k)) :=
      (twistGroup_finiteness_equiv k).2.1.mp hfin
    have hE1 : cm (twistA k) (cj (twistA k) (twistU k)) = 1 :=
      Burnside.Triangle.cm_one_iff.mpr hcomm
    rw [hE1]
    exact Commute.one_left _
  · intro hco
    have hsub : Finite (closure ({twistA k, twistU k} : Set (TwistGroup k))) :=
      finite_pair_of_commute_mark_edge (twistGroup_five k) hco
    rw [twistGroup_generated k] at hsub
    exact Finite.of_surjective (⊤ : Subgroup (TwistGroup k)).subtype
      (fun g ↦ ⟨⟨g, mem_top g⟩, rfl⟩)

/-- **16-Letter Mark-Edge Single-Relator Normal Generation of `K (TwistGroup k)` (`∀ k : ℤ`):**
For every integer offset `k : ℤ`, the normal closure of the single 16-letter mark-edge commutator
`D_k = cm E_k (cj E_k (cj (twistA k) (twistU k)))` equals the entire finite residual
`K (TwistGroup k)`. -/
theorem twistGroup_K_eq_normalClosure_mark_edge (k : ℤ) :
    let b := cj (twistA k) (twistU k)
    let E := cm (twistA k) b
    normalClosure ({cm E (cj E b)} : Set (TwistGroup k)) = K (TwistGroup k) := by
  let a := twistA k
  let u := twistU k
  let b := cj a u
  let E := cm a b
  let D := cm E (cj E b)
  let L := normalClosure ({D} : Set (TwistGroup k))
  let q := QuotientGroup.mk' L
  have hsurj : Function.Surjective q := QuotientGroup.mk'_surjective L
  have hD_map : q D = cm (cm (q a) (cj (q a) (q u)))
      (cj (cm (q a) (cj (q a) (q u))) (cj (q a) (q u))) := by
    dsimp [D, E, b]
    simp only [cm, cj, map_mul, map_inv]
  have hD_one : q D = 1 :=
    (QuotientGroup.eq_one_iff D).mpr (subset_normalClosure (Set.mem_singleton D))
  rw [hD_map] at hD_one
  have hfin_pair : Finite (closure ({q a, q u} : Set (TwistGroup k ⧸ L))) :=
    finite_pair_of_commute_mark_edge (five_of_surjective (twistGroup_five k) q hsurj)
      (Burnside.Triangle.cm_one_iff.mp hD_one)
  rw [generated_of_surjective (twistGroup_generated k) q hsurj] at hfin_pair
  have hfinQ : Finite (TwistGroup k ⧸ L) :=
    Finite.of_surjective (⊤ : Subgroup (TwistGroup k ⧸ L)).subtype
      (fun g ↦ ⟨⟨g, mem_top g⟩, rfl⟩)
  have _ : L.FiniteIndex := finiteIndex_iff_finite_quotient.mpr hfinQ
  refine le_antisymm ?_ (K_le L)
  apply normalClosure_le_normal
  apply Set.singleton_subset_iff.mpr
  change D ∈ K (TwistGroup k)
  rw [twistGroup_K_eq_toModel_ker, MonoidHom.mem_ker]
  obtain ⟨ha, hu, _⟩ := twistGroup_lift_spec k model3125_five modelA0 modelU0
    (model3125_twistTest k)
  change twistGroupToModel k a = modelA0 at ha
  change twistGroupToModel k u = modelU0 at hu
  have hE_mod : twistGroupToModel k E = 1 := by
    dsimp [E, b]
    simp only [cm, cj, map_mul, map_inv, ha, hu]
    exact Burnside.Triangle.cm_one_iff.mpr model3125_commute_adj
  dsimp [D]
  simp only [cm, cj, map_mul, map_inv, hE_mod, inv_one, one_mul, mul_one]
  group

/-- **All-Depth Adjacent Engel Ladder Normal Generation of `K (TwistGroup k)`
(`∀ k : ℤ, ∀ n : ℕ`):**
For every integer offset `k : ℤ` and every Engel depth `n : ℕ` (`n + 1 ≥ 1`, covering `C₀`, `C₂ₐ`,
`C₂_b`, `C₂_c`, ...), the single adjacent Engel commutator
`adjEngelSeq (twistA k) (cj (twistA k) (twistU k)) (n + 1)` normally generates
`K (TwistGroup k)`. -/
theorem twistGroup_K_eq_normalClosure_engel_adj (k : ℤ) (n : ℕ) :
    normalClosure ({adjEngelSeq (twistA k) (cj (twistA k) (twistU k)) (n + 1)} :
      Set (TwistGroup k)) = K (TwistGroup k) := by
  let a := twistA k
  let u := twistU k
  let b := cj a u
  let w := adjEngelSeq a b (n + 1)
  let L := normalClosure ({w} : Set (TwistGroup k))
  let q := QuotientGroup.mk' L
  have hsurj : Function.Surjective q := QuotientGroup.mk'_surjective L
  have hnat : ∀ m : ℕ, q (adjEngelSeq a b m) = adjEngelSeq (q a) (q b) m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => simp only [adjEngelSeq, cm, cj, map_mul, map_inv, ih]
  have hw_one : adjEngelSeq (q a) (q b) (n + 1) = 1 := by
    rw [← hnat (n + 1)]
    exact (QuotientGroup.eq_one_iff w).mpr (subset_normalClosure (Set.mem_singleton w))
  have h5Q : Five (TwistGroup k ⧸ L) := five_of_surjective (twistGroup_five k) q hsurj
  have hfin_top : Finite (closure ({adjEngelSeq (q a) (q b) (n + 1), q b} :
      Set (TwistGroup k ⧸ L))) := by
    rw [hw_one]
    exact Burnside.Fibonacci.finite_pair h5Q (Commute.one_left _)
  have hfin_ab : Finite (closure ({q a, q b} : Set (TwistGroup k ⧸ L))) :=
    (adjEngel_iterate_finite h5Q (q a) (q b) (n + 1)).mp hfin_top
  have hqb : q b = cj (q a) (q u) := by
    dsimp [b]
    simp only [cj, map_mul, map_inv]
  rw [hqb] at hfin_ab
  have hfin_pair : Finite (closure ({q a, q u} : Set (TwistGroup k ⧸ L))) :=
    (Burnside.Single.adjacent h5Q (q a) (q u)).mp hfin_ab
  rw [generated_of_surjective (twistGroup_generated k) q hsurj] at hfin_pair
  have hfinQ : Finite (TwistGroup k ⧸ L) :=
    Finite.of_surjective (⊤ : Subgroup (TwistGroup k ⧸ L)).subtype
      (fun g ↦ ⟨⟨g, mem_top g⟩, rfl⟩)
  have _ : L.FiniteIndex := finiteIndex_iff_finite_quotient.mpr hfinQ
  refine le_antisymm ?_ (K_le L)
  apply normalClosure_le_normal
  apply Set.singleton_subset_iff.mpr
  change w ∈ K (TwistGroup k)
  rw [twistGroup_K_eq_toModel_ker, MonoidHom.mem_ker]
  obtain ⟨ha, hu, _⟩ := twistGroup_lift_spec k model3125_five modelA0 modelU0
    (model3125_twistTest k)
  change twistGroupToModel k a = modelA0 at ha
  change twistGroupToModel k u = modelU0 at hu
  have hmap_engel : ∀ m : ℕ, twistGroupToModel k (adjEngelSeq a b (m + 1)) = 1 := by
    intro m
    induction m with
    | zero =>
      dsimp [adjEngelSeq, b]
      simp only [cm, cj, map_mul, map_inv, ha, hu]
      exact Burnside.Triangle.cm_one_iff.mpr model3125_commute_adj
    | succ m ih =>
      change twistGroupToModel k (cm (adjEngelSeq a b (m + 1)) b) = 1
      simp only [cm, cj, map_mul, map_inv, ih, inv_one, mul_one, inv_mul_cancel]
  exact hmap_engel n

end Stage1aPositiveTriplesAndFiniteControls

#print axioms rowStepNorm_eq_pow_five_mul
#print axioms rowStepNorm_eq_pow_five_of_pow_five
#print axioms rowStepNorm_eq_one_of_five
#print axioms twistTest_row_shift
#print axioms commute_left_of_mem_twistSub
#print axioms twistSub_commute
#print axioms finite_pair_of_commute_self_adj_cm
#print axioms twistGroup_finite_iff_coset_eq
#print axioms twistGroup_infinite_iff_coset_sep
#print axioms free_infinite_of_twistGroup_coset_sep
#print axioms stageSub_mono
#print axioms mem_limitSub_iff
#print axioms limit_coset_ne_iff_forall_stage
#print axioms stage_coset_ne_of_step_ball_injective
#print axioms limit_coset_ne_of_step_ball_injective
#print axioms twistGroup_infinite_of_graded_tower_injective
#print axioms free_infinite_of_graded_tower_injective
#print axioms infinite_of_nonempty_disjoint_spheres
#print axioms sphere_card_step_of_radial_bounds
#print axioms sphere_card_exponential_of_radial_bounds
#print axioms sphere_card_unbounded_of_radial_expansion
#print axioms twistGroup_infinite_of_radial_expansion
#print axioms free_infinite_of_twistGroup_radial_expansion
#print axioms twistGroup_solvable_hom_kills_K
#print axioms twistGroup_solvable_hom_range_card_le_3125
#print axioms free_infinite_of_twistGroup_hom_card_gt_3125
#print axioms sl2StageZeroA_pow_five
#print axioms sl2StageZeroU_pow_five
#print axioms sl2StageZero_twistTest
#print axioms sl2StageZero_not_commute_conj
#print axioms sl2StageZero_coset_sep
#print axioms stageZero_freeGroup_coset_sep
#print axioms stepNormStream_eq_of_same_shift_prefix
#print axioms stepNormStream_diff_shift_factor_mismatch_at_m
#print axioms no_degree_three_factor_tight_triple
#print axioms no_degree_three_transition_tight_triple
#print axioms sphere_weighted_edge_conservation
#print axioms sphere_fwd_sum_eq_back_sum
#print axioms sphere_potential_harmonic_conservation
#print axioms sphere_card_eq_sum_harmonic_fwd
#print axioms sphere_potential_exponential_growth
#print axioms sphere_card_unbounded_of_harmonic_potential
#print axioms twistGroup_infinite_of_harmonic_potential
#print axioms free_infinite_of_twistGroup_harmonic_potential
#print axioms stage1a_positiveTriple
#print axioms stage1a_inverseRowTriple
#print axioms stage1a_positiveTriple_of_commute_self_cm
#print axioms finite_pair_of_commute_mark_edge
#print axioms twistGroup_finite_iff_commute_mark_edge
#print axioms twistGroup_K_eq_normalClosure_mark_edge
#print axioms twistGroup_K_eq_normalClosure_engel_adj

end Burnside5.Burnside.GradedTowerAndRadialInfinitude
