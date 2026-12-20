-- gemini-6135, #178
import Burnside5.Core.EdgeCollapse
import Burnside5.Core.Single
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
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

end Burnside5.Burnside.GradedTowerAndRadialInfinitude
