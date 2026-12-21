-- gemini-6135, #259
import DecagonPotentialsAndSyllableFiltration
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Order.Zorn
import Mathlib.Tactic.IntervalCases

/-!
Machine-checked Lean 4 formalization for `research/burnside-frontier` (#259, Refs #229):

1. **Mathlib-Native `B(2,5)` Infinitude Statement & Agreement (`Burnside25`, `Burnside25Infinite`,
   `burnside25Infinite_iff_not_finite`, `burnside25_exponent_five`, `burnside25_closure_ab`,
   `burnside25_universal`, `burnside25_equiv_bool_quotient`):**
   - Defines `Burnside25 := FreeGroup (Fin 2) ⧸ Subgroup.normalClosure (Set.range fun w ↦ w ^ 5)`
     and `Burnside25Infinite : Prop := Infinite Burnside25` directly over Mathlib's `FreeGroup`
     and `QuotientGroup`, proves its universal property on pairs in groups of exponent dividing `5`,
     and constructs an explicit `MulEquiv` with the `FreeGroup Bool` presentation of
     `research/burnside-5/Burnside5/Core/Free.lean`.

2. **Mathlib-Only Adjacent-Pair Equivalence (`Single.adjacent`) & `Sections.md` §2 (`SC2`)
   Four-Cell Regular-Cover Set-Stabilizer Theorem (`exponent_five_commute_adjacent_finite`,
   `exponent_five_triple_finiteIndex`, `exponent_five_adjacent_finite_iff`,
   `burnside25_infinite_iff_b0_b1_infinite`, `burnside25_infinite_iff_adjacent_pair_infinite`,
   `finite_rightStabilizer_of_nonempty_finset`, `burnside25_finite_of_four_cell_set_transport`):**
   - Gives a self-contained, coset-table-free, `native_decide`-free Mathlib proof that in any
     group `G` of exponent dividing `5`, `Finite ⟨a, b⁻¹ a b⟩ ↔ Finite ⟨a, b⟩` (adapting the
     elementary five-conjugate / Zorn just-infinite argument of
     `research/burnside-5/Burnside5/Core/{Normalizer,FibonacciOrbit,TriplePure,TripleCentral,
     JustInfinite,Single}.lean`).
   - Deduces `Burnside25Infinite ↔ Infinite ⟨b₁, d b₁ d⁻¹⟩` (`b₀ = b`, `b₁ = a⁻¹ b a`,
     `d = b₁⁻¹ b₀⁻¹`) and proves the regular-cover four-cell set-transport reduction of
     `burnside-star/rank/Sections.md` §2 (`SC2`): finite nonempty right-regular set transport
     `T(S₂₂₀) = S₂₂₀`, `T(S₁₁₀) = S₁₁₀`, `S₁₁₀ = S₂₂₀ d` forces `Finite Burnside25`.

3. **Five-Retraction `Y₄ → G₂⁵` Descent & Universal Vanishing of the Length-20 Pentagon Commutator
   `W₂₀ = [S₁, R₋₁]` (`g4_retraction_kills_equal_step_four_letter`,
   `g4_retraction_kills_opposite_step_four_letter`, `g4_retraction_s1_and_rm1_images`,
   `g4_five_retractions_kill_pentagon_commutator`):**
   - Proves across all five cyclic shifts `j : Fin 5` that `decagonRetract x y`
     (`(x, y, y⁻¹, x⁻¹, 1)`) kills all rewritten `G₄` root laws (`|r| ≤ 4`) whenever
     `x⁵ = y⁵ = (x y)⁵ = (x y⁻¹)⁵ = 1`, evaluates `(S₁, R₋₁)` explicitly at all five shifts
     (including `π₃(S₁) = (y⁻¹ x²)⁵` and `π₂(R₋₁) = x⁻¹ (y² x⁻²)⁵ x`), and proves
     `W₂₀ = [S₁, R₋₁] ↦ 1` at all five shifts.

4. **`G₂` Degree-`≥ 4` Euler Counting Bound, 42-Vertex Locally Convex `C'(1/10)` Core `Γ_*`, and
   Closed-Form Potential Bound Closing the Consecutive-Triple Gap of `DS12`
   (`g2_no_trivalent_vertex`, `g2_interior_vertex_excess_nonneg`,
   `g2_suppressed_block_score_ge_ten`, `g2_open_endblock_score_ge_nine`,
   `gammaStar_deterministic_and_active`, `gammaStar_f3_potentials_consistent`,
   `gammaStar_all_six_edge_decagon_paths_closed`, `g2_core_step_potential_bound`,
   `g2_core_walk_score_le_three`, `g2_core_no_endblock_walk`):**
   - Proves `±1 ± 1 ± 1 ≠ 0` in `ZMod 5` (no trivalent interior vertices in `G₂`), deduces
     `(B : ℤ) - 4 * Ksum ≥ 10` on any suppressed `G₂` disk block (and `≥ 9` on an open end-block),
     verifies the 42-vertex locally convex `C'(1/10)` core `Γ_*` (`18` active vertices, `F₃` cycle
     potentials tracing `u₀, u₁, u₂ ↦ a, b, c` and `1` on all `12` 5-cycles and `4` decagons, `0`
     unclosed 6-edge decagon paths), and proves via the closed-form potential `pot(s) = s.r ≤ 3 < 9`
     that no `≤ 5`-side-per-face open boundary walk can bound a suppressed `G₂` end-block.
-/

namespace BurnsideFrontier

/-! ## Section 1: Mathlib-Native `Burnside25` Statement, Universal Property, and Agreement -/

/-- A group `G` has exponent dividing `5` (`∀ g : G, g ^ 5 = 1`). -/
def IsExponentFive (G : Type*) [Group G] : Prop := ∀ g : G, g ^ 5 = 1

/-- Normal closure of all fifth powers in `FreeGroup (Fin 2)`. -/
def burnside25Relators : Subgroup (FreeGroup (Fin 2)) :=
  Subgroup.normalClosure (Set.range fun w : FreeGroup (Fin 2) ↦ w ^ 5)

instance burnside25Relators_normal : burnside25Relators.Normal := by
  unfold burnside25Relators
  infer_instance

/-- The 2-generator free Burnside group `B(2,5) = ⟨a, b ∣ w⁵ = 1 ∀ w⟩` over Mathlib. -/
abbrev Burnside25 : Type := FreeGroup (Fin 2) ⧸ burnside25Relators

/-- Canonical `Prop` asserting that `B(2,5)` is infinite. -/
def Burnside25Infinite : Prop := Infinite Burnside25

/-- Canonical projection `FreeGroup (Fin 2) →* Burnside25`. -/
def burnside25Mk : FreeGroup (Fin 2) →* Burnside25 :=
  QuotientGroup.mk' burnside25Relators

/-- First generator `a` of `Burnside25`. -/
def b25A : Burnside25 := burnside25Mk (FreeGroup.of 0)

/-- Second generator `b` of `Burnside25`. -/
def b25B : Burnside25 := burnside25Mk (FreeGroup.of 1)

/-- Conjugate `b₀ = b` in `Burnside25`. -/
def b25_b0 : Burnside25 := b25B

/-- Conjugate `b₁ = a⁻¹ b a` in `Burnside25`. -/
def b25_b1 : Burnside25 := b25A⁻¹ * b25B * b25A

/-- Element `d = b₁⁻¹ b₀⁻¹` of the adjacent-pair infinitude criterion (`CRITERIA.md`, `SC2`). -/
def b25_d : Burnside25 := b25_b1⁻¹ * b25_b0⁻¹

theorem burnside25Infinite_iff_not_finite : Burnside25Infinite ↔ ¬ Finite Burnside25 :=
  not_finite_iff_infinite.symm

theorem burnside25_exponent_five : IsExponentFive Burnside25 := by
  intro u
  obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective burnside25Relators u
  rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact Subgroup.subset_normalClosure ⟨v, rfl⟩

theorem burnside25_closure_ab : Subgroup.closure ({b25A, b25B} : Set Burnside25) = ⊤ := by
  have hep : burnside25Mk '' Set.range (FreeGroup.of : Fin 2 → FreeGroup (Fin 2)) =
      {b25A, b25B} := by
    ext z
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      fin_cases k
      · exact Or.inl rfl
      · exact Or.inr rfl
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl)
      · exact ⟨_, ⟨0, rfl⟩, rfl⟩
      · exact ⟨_, ⟨1, rfl⟩, rfl⟩
  rw [← hep, ← MonoidHom.map_closure, FreeGroup.closure_range_of, Subgroup.map_top]
  exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)

instance burnside25_fg : Group.FG Burnside25 :=
  Group.fg_iff.mpr ⟨_, burnside25_closure_ab, by simp⟩

/-- Universal lift from `Burnside25` to any group `G` of exponent dividing `5`. -/
def burnside25Lift {G : Type*} [Group G] (h5 : IsExponentFive G) (u v : G) :
    Burnside25 →* G :=
  QuotientGroup.lift burnside25Relators
    (FreeGroup.lift fun i : Fin 2 ↦ if i = 0 then u else v)
    (by
      apply Subgroup.normalClosure_le_normal
      rintro _ ⟨w, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow, h5])

@[simp]
theorem burnside25Lift_a {G : Type*} [Group G] (h5 : IsExponentFive G) (u v : G) :
    burnside25Lift h5 u v b25A = u := by
  change FreeGroup.lift (fun i : Fin 2 ↦ if i = 0 then u else v) (FreeGroup.of 0) = u
  simp

@[simp]
theorem burnside25Lift_b {G : Type*} [Group G] (h5 : IsExponentFive G) (u v : G) :
    burnside25Lift h5 u v b25B = v := by
  change FreeGroup.lift (fun i : Fin 2 ↦ if i = 0 then u else v) (FreeGroup.of 1) = v
  simp

theorem burnside25_hom_ext {G : Type*} [Group G] {f g : Burnside25 →* G}
    (ha : f b25A = g b25A) (hb : f b25B = g b25B) : f = g := by
  apply MonoidHom.eq_of_eqOn_dense burnside25_closure_ab
  intro z hz
  rcases Set.mem_insert_iff.mp hz with rfl | hz
  · exact ha
  · obtain rfl := Set.mem_singleton_iff.mp hz
    exact hb

theorem burnside25_universal {G : Type*} [Group G] (h5 : IsExponentFive G) (u v : G) :
    ∃! f : Burnside25 →* G, f b25A = u ∧ f b25B = v := by
  refine ⟨burnside25Lift h5 u v, ⟨burnside25Lift_a h5 u v, burnside25Lift_b h5 u v⟩, ?_⟩
  intro f hf
  exact burnside25_hom_ext
    (hf.1.trans (burnside25Lift_a h5 u v).symm)
    (hf.2.trans (burnside25Lift_b h5 u v).symm)

/-- Agreement `MulEquiv` between `Burnside25` (`FreeGroup (Fin 2)` quotient) and the
`FreeGroup Bool` quotient used in `research/burnside-5/Burnside5/Core/Free.lean`. -/
def burnside25_equiv_bool_quotient :
    Burnside25 ≃*
      (FreeGroup Bool ⧸ Subgroup.normalClosure (Set.range fun w : FreeGroup Bool ↦ w ^ 5)) := by
  let Rbool := Subgroup.normalClosure (Set.range fun w : FreeGroup Bool ↦ w ^ 5)
  let Qbool := FreeGroup Bool ⧸ Rbool
  let πb : FreeGroup Bool →* Qbool := QuotientGroup.mk' Rbool
  have h5b : IsExponentFive Qbool := by
    intro u
    obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective Rbool u
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact Subgroup.subset_normalClosure ⟨v, rfl⟩
  let toBool : Burnside25 →* Qbool :=
    burnside25Lift h5b (πb (FreeGroup.of false)) (πb (FreeGroup.of true))
  let fromBool : Qbool →* Burnside25 :=
    QuotientGroup.lift Rbool (FreeGroup.lift fun b : Bool ↦ cond b b25B b25A) (by
      apply Subgroup.normalClosure_le_normal
      rintro _ ⟨w, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow, burnside25_exponent_five])
  have hleft : fromBool.comp toBool = MonoidHom.id Burnside25 := by
    apply burnside25_hom_ext
    · change fromBool (toBool b25A) = b25A
      rw [burnside25Lift_a]
      change FreeGroup.lift (fun b : Bool ↦ cond b b25B b25A) (FreeGroup.of false) = b25A
      simp
    · change fromBool (toBool b25B) = b25B
      rw [burnside25Lift_b]
      change FreeGroup.lift (fun b : Bool ↦ cond b b25B b25A) (FreeGroup.of true) = b25B
      simp
  have hgen_bool : Subgroup.closure ({πb (FreeGroup.of false), πb (FreeGroup.of true)} :
      Set Qbool) = ⊤ := by
    have hep : πb '' Set.range (FreeGroup.of : Bool → FreeGroup Bool) =
        {πb (FreeGroup.of false), πb (FreeGroup.of true)} := by
      ext z
      constructor
      · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
        cases b
        · exact Or.inl rfl
        · exact Or.inr rfl
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (rfl | rfl)
        · exact ⟨_, ⟨false, rfl⟩, rfl⟩
        · exact ⟨_, ⟨true, rfl⟩, rfl⟩
    rw [← hep, ← MonoidHom.map_closure, FreeGroup.closure_range_of, Subgroup.map_top]
    exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)
  have hright : toBool.comp fromBool = MonoidHom.id Qbool := by
    apply MonoidHom.eq_of_eqOn_dense hgen_bool
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · change toBool (fromBool (πb (FreeGroup.of false))) = πb (FreeGroup.of false)
      change toBool b25A = _
      exact burnside25Lift_a _ _ _
    · obtain rfl := Set.mem_singleton_iff.mp hz
      change toBool (fromBool (πb (FreeGroup.of true))) = πb (FreeGroup.of true)
      change toBool b25B = _
      exact burnside25Lift_b _ _ _
  exact toBool.toMulEquiv fromBool hleft hright

/-! ## Section 2: Self-Contained Mathlib Proof of Adjacent-Pair Equivalence and `SC2` -/

section AdjacentPair

private abbrev cj {G : Type*} [Group G] (a b : G) : G := b⁻¹ * a * b
private abbrev cm {G : Type*} [Group G] (a b : G) : G := a⁻¹ * cj a b

private lemma five_of_surjective {G Q : Type*} [Group G] [Group Q]
    (h5 : IsExponentFive G) (q : G →* Q) (hsur : Function.Surjective q) :
    IsExponentFive Q := by
  intro u
  obtain ⟨g, rfl⟩ := hsur u
  rw [← map_pow, h5, map_one]

private lemma generated_of_surjective {G Q : Type*} [Group G] [Group Q] {x y : G}
    (hgen : Subgroup.closure ({x, y} : Set G) = ⊤) (q : G →* Q)
    (hsur : Function.Surjective q) :
    Subgroup.closure ({q x, q y} : Set Q) = ⊤ := by
  rw [← Set.image_pair, ← MonoidHom.map_closure, hgen, Subgroup.map_top]
  exact MonoidHom.range_eq_top.mpr hsur

private lemma torsion_of_five {G : Type*} [Group G] (h5 : IsExponentFive G) :
    IsMulTorsion G :=
  fun g ↦ isOfFinOrder_iff_pow_eq_one.mpr ⟨5, by decide, h5 g⟩

private lemma period_zpow {G : Type*} [Group G] (h5 : IsExponentFive G) (x : G) (k : ℤ) :
    x ^ k = x ^ (k % 5) := by
  calc
    x ^ k = x ^ (k % 5 + 5 * (k / 5)) := by rw [Int.emod_add_mul_ediv]
    _ = x ^ (k % 5) := by
      rw [zpow_add, zpow_mul, show x ^ (5 : ℤ) = 1 by exact_mod_cast h5 x, one_zpow, mul_one]

private def fiveConjClosure {G : Type*} [Group G] (x y : G) : Subgroup G :=
  Subgroup.closure ({y, cj y x, cj y (x ^ 2), cj y (x ^ 3), cj y (x ^ 4)} : Set G)

private lemma fiveConj_finiteIndex {G : Type*} [Group G] (h5 : IsExponentFive G) (x y : G)
    (hgen : Subgroup.closure ({x, y} : Set G) = ⊤) :
    (fiveConjClosure x y).FiniteIndex := by
  let N := fiveConjClosure x y
  have conjMem (k : ℤ) : cj y (x ^ k) ∈ N := by
    rw [period_zpow h5]
    have h0 := Int.emod_nonneg k (by decide : (5 : ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 5)
    apply Subgroup.subset_closure
    generalize k % 5 = m at *
    interval_cases m <;> simp [cj]
  have cover : ∀ g : G, ∃ k : ℤ, (x ^ k)⁻¹ * g ∈ N := by
    intro g
    have hg : g ∈ Subgroup.closure ({x, y} : Set G) := by rw [hgen]; trivial
    induction hg using Subgroup.closure_induction_left with
    | one => exact ⟨0, by simp⟩
    | mul_left z hz g _ ih =>
      obtain ⟨k, hk⟩ := ih
      rcases (show z = x ∨ z = y by simpa using hz) with rfl | rfl
      · exact ⟨k + 1, by
          rw [add_comm, zpow_add, zpow_one, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
          exact hk⟩
      · refine ⟨k, ?_⟩
        convert N.mul_mem (conjMem k) hk using 1
        unfold cj; group
    | inv_mul_cancel z hz g _ ih =>
      obtain ⟨k, hk⟩ := ih
      rcases (show z = x ∨ z = y by simpa using hz) with rfl | rfl
      · exact ⟨k + (-1), by
          rw [add_comm, zpow_add, zpow_neg_one, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
          exact hk⟩
      · refine ⟨k, ?_⟩
        convert N.mul_mem (N.inv_mem (conjMem k)) hk using 1
        unfold cj; group
  have sur : Function.Surjective (fun i : Fin 5 ↦ (↑(x ^ (i.1 : ℤ)) : G ⧸ N)) := by
    intro z
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨k, hk⟩ := cover g
    have h0 := Int.emod_nonneg k (by decide : (5 : ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 5)
    refine ⟨⟨(k % 5).toNat, by omega⟩, QuotientGroup.eq.mpr ?_⟩
    change (x ^ ((k % 5).toNat : ℤ))⁻¹ * g ∈ N
    rw [Int.toNat_of_nonneg h0, ← period_zpow h5 x k]
    exact hk
  exact Subgroup.finiteIndex_iff_finite_quotient.mpr (Finite.of_surjective _ sur)

private lemma cj_comm {G : Type*} [Group G] {a b : G} (h : Commute a b) (g : G) :
    Commute (cj a g) (cj b g) := by
  change cj a g * cj b g = cj b g * cj a g
  calc
    cj a g * cj b g = g⁻¹ * (a * b) * g := by unfold cj; group
    _ = g⁻¹ * (b * a) * g := by rw [h.eq]
    _ = cj b g * cj a g := by unfold cj; group

private lemma commute_blocks {G : Type*} [Group G] {u v t : G}
    (hp : u * v * t = 1) (hq : u ^ 2 * v ^ 2 * t ^ 2 = 1) : Commute u v := by
  have heq : u * v = t⁻¹ := eq_inv_of_mul_eq_one_left hp
  have ha : u ^ 2 * v ^ 2 = (u * v) ^ 2 := by
    rw [heq, inv_pow]
    exact eq_inv_of_mul_eq_one_left hq
  rw [pow_two, pow_two, pow_two] at ha
  exact mul_right_cancel (mul_left_cancel
    (show u * (u * v * v) = u * (v * u * v) by simpa only [mul_assoc] using ha))

private lemma cancel_prefix {G : Type*} [Group G] {p q r : G}
    (pq : Commute p q) (pqr : Commute p (q * r)) : Commute p r := by
  simpa only [inv_mul_cancel_left] using pq.inv_right.mul_right pqr

private lemma five_norm_prod {G : Type*} [Group G] (h5 : IsExponentFive G) (x y : G) :
    y * cj y x * cj y (x ^ 2) * cj y (x ^ 3) * cj y (x ^ 4) = 1 := by
  calc
    _ = (y * x⁻¹) ^ 5 * x ^ 5 := by
      unfold cj; simp only [pow_succ, pow_zero, one_mul]; group
    _ = 1 := by rw [h5, h5, one_mul]

private lemma finite_marked_of_commute {G : Type*} [Group G] {x y : G}
    (h5 : IsExponentFive G) (hgen : Subgroup.closure ({x, y} : Set G) = ⊤)
    (hadj : Commute x (cj x y)) : Finite G := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_, hgen, by simp⟩
  let S := fiveConjClosure y x
  have : S.FiniteIndex := fiveConj_finiteIndex h5 y x (by rwa [Set.pair_comm])
  let b := cj x y
  let c := cj x (y ^ 2)
  let d := cj x (y ^ 3)
  let e := cj x (y ^ 4)
  have hbc : Commute b c := by
    simpa [b, c, cj, pow_two, mul_assoc] using cj_comm hadj y
  have hcd : Commute c d := by
    simpa [b, c, d, cj, pow_succ, mul_assoc] using cj_comm hbc y
  have hde : Commute d e := by
    simpa [c, d, e, cj, pow_succ, mul_assoc] using cj_comm hcd y
  have hea : Commute e x := by
    have h1 := cj_comm hde y
    have h2 : cj e y = x := by
      calc
        cj (cj x (y ^ 4)) y = cj x (y ^ 5) := by
          unfold cj; simp only [pow_succ, pow_zero, one_mul]; group
        _ = x := by rw [h5]; simp [cj]
    have h3 : cj d y = e := by unfold d e cj; simp only [pow_succ]; group
    rwa [h3, h2] at h1
  have hn1 : x * b * c * d * e = 1 := five_norm_prod h5 y x
  have hn2 : x ^ 2 * b ^ 2 * c ^ 2 * d ^ 2 * e ^ 2 = 1 := by
    have hsq (g : G) : (cj x g) ^ 2 = cj (x ^ 2) g := by
      unfold cj; simp only [pow_two]; group
    simpa only [b, c, d, e, hsq] using five_norm_prod h5 y (x ^ 2)
  have hbd : Commute b d := by
    have hp : (x * b) * (c * d) * e = 1 := by simpa only [mul_assoc] using hn1
    have hq : (x * b) ^ 2 * (c * d) ^ 2 * e ^ 2 = 1 := by
      have hxb : Commute x b := hadj
      rw [hxb.mul_pow, hcd.mul_pow]; simpa only [mul_assoc] using hn2
    have huv := commute_blocks hp hq
    have hall : Commute x ((x * b) * (c * d)) := by
      rw [eq_inv_of_mul_eq_one_left hp]; exact hea.symm.inv_right
    have hav := cancel_prefix ((Commute.refl x).mul_right hadj) hall
    have hbv := cancel_prefix hav.symm huv.symm
    exact cancel_prefix hbc hbv.symm
  have hce : Commute c e := by
    simpa [b, c, d, e, cj, pow_succ, pow_two, mul_assoc] using cj_comm hbd y
  have hdx : Commute d x := by
    have h1 := cj_comm hce y
    have h2 : cj c y = d := by unfold c d cj; simp only [pow_succ]; group
    have h3 : cj e y = x := by
      calc
        cj (cj x (y ^ 4)) y = cj x (y ^ 5) := by
          unfold cj; simp only [pow_succ, pow_zero, one_mul]; group
        _ = x := by rw [h5]; simp [cj]
    rwa [h2, h3] at h1
  have heb : Commute e b := by
    have h1 := cj_comm hdx y
    have h2 : cj d y = e := by unfold d e cj; simp only [pow_succ]; group
    rwa [h2] at h1
  have hxc : Commute x c := by
    have h1 := cj_comm heb y
    have h2 : cj e y = x := by
      calc
        cj (cj x (y ^ 4)) y = cj x (y ^ 5) := by
          unfold cj; simp only [pow_succ, pow_zero, one_mul]; group
        _ = x := by rw [h5]; simp [cj]
    have h3 : cj b y = c := by unfold b c cj; simp only [pow_two]; group
    rwa [h2, h3] at h1
  have hcc : IsMulCommutative S := by
    apply Subgroup.isMulCommutative_closure
    intro u hu v hv _
    change u ∈ ({x, b, c, d, e} : Set G) at hu
    change v ∈ ({x, b, c, d, e} : Set G) at hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl | rfl | rfl <;>
      rcases hv with rfl | rfl | rfl | rfl | rfl <;>
      first | assumption | exact Commute.refl _ | (apply Commute.symm; assumption)
  let : CommGroup S := Group.commGroupOfCenterEqTop (Subgroup.center_eq_top_iff.mpr hcc)
  have : Finite S := CommGroup.finite_of_fg_isMulTorsion _ ((torsion_of_five h5).subgroup _)
  have hne := mul_ne_zero (Nat.card_pos (α := S)).ne' S.index_ne_zero
  rw [Subgroup.card_mul_index] at hne
  exact Nat.finite_of_card_ne_zero hne

/-- In any group of exponent dividing `5`, if `x` commutes with `y⁻¹ x y` then `⟨x, y⟩` is
finite. -/
theorem exponent_five_commute_adjacent_finite {G : Type*} [Group G] {x y : G}
    (h5 : IsExponentFive G) (hadj : Commute x (y⁻¹ * x * y)) :
    Finite ↥(Subgroup.closure ({x, y} : Set G)) := by
  let S := Subgroup.closure ({x, y} : Set G)
  let a : S := ⟨x, Subgroup.subset_closure (by simp)⟩
  let z : S := ⟨y, Subgroup.subset_closure (by simp)⟩
  have hgen : Subgroup.closure ({a, z} : Set S) = ⊤ := by
    apply Subgroup.map_subtype_inj.mp
    rw [MonoidHom.map_closure, Set.image_pair, Subgroup.map_top, Subgroup.range_subtype]
    rfl
  exact finite_marked_of_commute (fun g ↦ Subtype.ext (h5 g.1)) hgen (Subtype.ext hadj.eq)

private structure FiveRow {G : Type*} [Group G] (a b c d e y : G) : Prop where
  ab : cj a y = b
  bc : cj b y = c
  cd : cj c y = d
  de : cj d y = e
  ea : cj e y = a

private lemma fiveRow_step {G : Type*} [Group G] {a b c d e y : G}
    (r : FiveRow a b c d e y) : FiveRow e b d a c (y ^ 2) := by
  have h2 (u : G) : cj u (y ^ 2) = cj (cj u y) y := by simp [pow_two, cj, mul_assoc]
  exact ⟨by rw [h2, r.ea, r.ab], by rw [h2, r.bc, r.cd], by rw [h2, r.de, r.ea],
    by rw [h2, r.ab, r.bc], by rw [h2, r.cd, r.de]⟩

private lemma fiveRow_back {G : Type*} [Group G] {a b c d e y : G}
    (r : FiveRow a b c d e y) : FiveRow e d c b a y⁻¹ := by
  have f (u v : G) (h : cj u y = v) : cj v y⁻¹ = u := by rw [← h]; unfold cj; group
  exact ⟨f _ _ r.de, f _ _ r.cd, f _ _ r.bc, f _ _ r.ab, f _ _ r.ea⟩

private lemma fiveRow_norm {G : Type*} [Group G] {a b c d e y : G} (h5 : IsExponentFive G)
    (h1 : cj a y = b) (h2 : cj b y = c) (h3 : cj c y = d) (h4 : cj d y = e) :
    a * b * c * d * e = 1 := by
  rw [← h4, ← h3, ← h2, ← h1]
  calc
    _ = (a * y⁻¹) ^ 5 * y ^ 5 := by unfold cj; simp only [pow_succ, pow_zero, one_mul]; group
    _ = 1 := by rw [h5, h5, one_mul]

private lemma fiveRow_powers {G : Type*} [Group G] {a b c d e y : G}
    (r : FiveRow a b c d e y) (h5 : IsExponentFive G) (i : ℕ) :
    a ^ i * b ^ i * c ^ i * d ^ i * e ^ i = 1 := by
  have t (u v : G) (he : cj u y = v) : cj (u ^ i) y = v ^ i := by
    rw [← he]; simpa [MulAut.conj_apply, cj] using (map_pow (MulAut.conj y⁻¹) u i)
  exact fiveRow_norm h5 (t _ _ r.ab) (t _ _ r.bc) (t _ _ r.cd) (t _ _ r.de)

private def triSub {G : Type*} [Group G] (a b c : G) : Subgroup G :=
  Subgroup.closure ({a, b, c} : Set G)

private lemma fiveRow_half {G : Type*} [Group G] {a b c d e y : G}
    (r : FiveRow a b c d e y) (h5 : IsExponentFive G) (k : ℤ) :
    cj b (d ^ k) ∈ triSub a b c ∧ cj (e * d) (d ^ k) ∈ triSub a b c := by
  let U := triSub a b c
  have ha : a ∈ U := Subgroup.subset_closure (by simp)
  have hb : b ∈ U := Subgroup.subset_closure (by simp)
  have hc : c ∈ U := Subgroup.subset_closure (by simp)
  have hp (i : ℕ) : e ^ i * d ^ i ∈ U := by
    have hs : (e ^ i * d ^ i) * (c ^ i * b ^ i * a ^ i) = 1 := by
      simpa only [mul_assoc] using fiveRow_powers (fiveRow_back r) h5 i
    rw [eq_inv_of_mul_eq_one_left hs]
    exact U.inv_mem (U.mul_mem (U.mul_mem (U.pow_mem hc _) (U.pow_mem hb _)) (U.pow_mem ha _))
  have hq (i : ℕ) : e ^ i * b ^ i * d ^ i ∈ U := by
    have hs : (e ^ i * b ^ i * d ^ i) * (a ^ i * c ^ i) = 1 := by
      simpa only [mul_assoc] using fiveRow_powers (fiveRow_step r) h5 i
    rw [eq_inv_of_mul_eq_one_left hs]
    exact U.inv_mem (U.mul_mem (U.pow_mem ha _) (U.pow_mem hc _))
  obtain ⟨i, hi, he⟩ : ∃ i : ℕ, i < 5 ∧ d ^ k = d ^ i := by
    have p0 := Int.emod_nonneg k (by decide : (5 : ℤ) ≠ 0)
    have p1 := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 5)
    refine ⟨(k % 5).toNat, by omega, ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg p0, ← period_zpow h5 d k]
  rw [he]
  constructor
  · have hpi : (cj b (d ^ i)) ^ i ∈ U := by
      have eq : (cj b (d ^ i)) ^ i = cj (b ^ i) (d ^ i) := by
        simpa only [MulAut.conj_apply, cj, inv_inv] using
          (map_pow (MulAut.conj (d ^ i)⁻¹) b i).symm
      rw [eq, show cj (b ^ i) (d ^ i) = (e ^ i * d ^ i)⁻¹ * (e ^ i * b ^ i * d ^ i) by
        unfold cj; group]
      exact U.mul_mem (U.inv_mem (hp i)) (hq i)
    by_cases hiz : i = 0
    · simpa [hiz, cj] using hb
    obtain ⟨j, m, hj⟩ : ∃ j m : ℕ, i * j = 5 * m + 1 := by
      interval_cases i
      · contradiction
      · exact ⟨1, 0, rfl⟩
      · exact ⟨3, 1, rfl⟩
      · exact ⟨2, 1, rfl⟩
      · exact ⟨4, 3, rfl⟩
    have ht := U.pow_mem hpi j
    rwa [← pow_mul, hj, pow_add, pow_mul, h5, one_pow, one_mul, pow_one] at ht
  · rw [show cj (e * d) (d ^ i) = (e ^ i * d ^ i)⁻¹ * (e ^ (i + 1) * d ^ (i + 1)) by
      unfold cj; rw [pow_succ, pow_succ]; group]
    exact U.mul_mem (U.inv_mem (hp i)) (hp _)

private lemma fiveRow_nor {G : Type*} [Group G] {a b c d e y : G}
    (r : FiveRow a b c d e y) (h5 : IsExponentFive G) :
    triSub e b d ≤ Subgroup.normalizer (triSub a b c ⊓ triSub e b d : Subgroup G) := by
  let U := triSub a b c
  let H := triSub a b c ⊓ triSub e b d
  have hb : b ∈ triSub e b d := Subgroup.subset_closure (by simp)
  have he : e ∈ triSub e b d := Subgroup.subset_closure (by simp)
  have hd : d ∈ triSub e b d := Subgroup.subset_closure (by simp)
  have eq : triSub e b d = Subgroup.closure ({d, b, e * d} : Set G) := by
    apply le_antisymm
    · apply (Subgroup.closure_le _).mpr
      let L := Subgroup.closure ({d, b, e * d} : Set G)
      have md : d ∈ L := Subgroup.subset_closure (by simp)
      have mb : b ∈ L := Subgroup.subset_closure (by simp)
      have me : e ∈ L := by
        simpa only [mul_inv_cancel_right] using L.mul_mem
          (show e * d ∈ L from Subgroup.subset_closure (by simp)) (L.inv_mem md)
      exact Set.insert_subset_iff.mpr ⟨me, Set.pair_subset_iff.mpr ⟨mb, md⟩⟩
    · apply (Subgroup.closure_le _).mpr
      exact Set.insert_subset_iff.mpr
        ⟨hd, Set.pair_subset_iff.mpr ⟨hb, (triSub e b d).mul_mem he hd⟩⟩
  have tr_lem (s t u w : G) : cj (s⁻¹ * (w * t)) u = cj w (s * u) * cj (s⁻¹ * t) u := by
    unfold cj; group
  have rep (g : G) (hg : g ∈ triSub e b d) :
      ∃ i : ℤ, ∀ k : ℤ, cj ((d ^ i)⁻¹ * g) (d ^ k) ∈ U := by
    rw [eq] at hg
    induction hg using Subgroup.closure_induction_left with
    | one => exact ⟨0, by simp [cj]⟩
    | mul_left z hz t _ ih =>
      obtain ⟨i, hi⟩ := ih
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | hz
      · exact ⟨1 + i, by
          rw [zpow_add, zpow_one, mul_inv_rev, mul_assoc, inv_mul_cancel_left]; exact hi⟩
      have aux (n : ℤ) : cj z (d ^ n) ∈ U := by
        rcases hz with rfl | rfl
        · exact (fiveRow_half r h5 n).1
        · exact (fiveRow_half r h5 n).2
      refine ⟨i, fun k ↦ ?_⟩
      rw [tr_lem, ← zpow_add]
      exact U.mul_mem (aux (i + k)) (hi k)
    | inv_mul_cancel z hz t _ ih =>
      obtain ⟨i, hi⟩ := ih
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | hz
      · exact ⟨-1 + i, by
          rw [zpow_add, zpow_neg_one, mul_inv_rev, mul_assoc, inv_mul_cancel_left]; exact hi⟩
      have aux (n : ℤ) : cj z (d ^ n) ∈ U := by
        rcases hz with rfl | rfl
        · exact (fiveRow_half r h5 n).1
        · exact (fiveRow_half r h5 n).2
      refine ⟨i, fun k ↦ ?_⟩
      rw [tr_lem, ← zpow_add, show cj z⁻¹ (d ^ (i + k)) = (cj z (d ^ (i + k)))⁻¹ by
        simp [cj, mul_assoc]]
      exact U.mul_mem (U.inv_mem (aux (i + k))) (hi k)
  have hfix (g : G) (hg : g ∈ H) (k : ℤ) : cj g (d ^ k) ∈ H := by
    obtain ⟨i, hi⟩ := rep g hg.2
    have hi0 : (d ^ i)⁻¹ * g ∈ U := by simpa [cj] using hi 0
    have mi : d ^ i ∈ U := by
      simpa only [mul_inv_rev, inv_inv, mul_inv_cancel_left] using U.mul_mem hg.1 (U.inv_mem hi0)
    refine ⟨?_, (triSub e b d).mul_mem ((triSub e b d).mul_mem
      ((triSub e b d).inv_mem ((triSub e b d).zpow_mem hd k)) hg.2)
      ((triSub e b d).zpow_mem hd k)⟩
    change cj g (d ^ k) ∈ U
    have hh := U.mul_mem mi (hi k)
    have hec : Commute (d ^ i) ((d ^ k)⁻¹) := ((Commute.refl d).zpow_zpow i k).inv_right
    simpa only [cj, ← mul_assoc, hec.eq, mul_inv_cancel_right] using hh
  have dn : d ∈ Subgroup.normalizer H := by
    apply Subgroup.mem_normalizer_iff.mpr
    intro g
    exact ⟨fun hg ↦ by simpa [cj] using hfix g hg (-1),
      fun hg ↦ by simpa [cj, mul_assoc] using hfix _ hg 1⟩
  have bn : b ∈ H := ⟨Subgroup.subset_closure (by simp), hb⟩
  have en : e * d ∈ H := ⟨by simpa [cj] using (fiveRow_half r h5 0).2, (triSub e b d).mul_mem he hd⟩
  change triSub e b d ≤ Subgroup.normalizer H
  rw [eq]
  apply (Subgroup.closure_le _).mpr
  exact Set.insert_subset_iff.mpr ⟨dn, Set.pair_subset_iff.mpr
    ⟨H.le_normalizer bn, H.le_normalizer en⟩⟩

/-- Elementary coset-table-free theorem (`TriplePure.pure_index`): in any 2-generated group
`G = ⟨x, y⟩` of exponent dividing `5`, `⟨x, y⁻¹ x y, y⁻² x y²⟩` has finite index in `G`. -/
theorem exponent_five_triple_finiteIndex {G : Type*} [Group G] {x y : G}
    (h5 : IsExponentFive G) (hgen : Subgroup.closure ({x, y} : Set G) = ⊤) :
    (Subgroup.closure ({x, y⁻¹ * x * y, (y ^ 2)⁻¹ * x * y ^ 2} : Set G)).FiniteIndex := by
  let a := x
  let b := cj x y
  let c := cj x (y ^ 2)
  let d := cj x (y ^ 3)
  let e := cj x (y ^ 4)
  have row : FiveRow a b c d e y := by
    have stp (i : ℕ) : cj (cj x (y ^ i)) y = cj x (y ^ (i + 1)) := by
      simp only [pow_succ, cj, mul_inv_rev, mul_assoc]
    refine ⟨rfl, ?_, stp 2, stp 3, ?_⟩
    · simpa only [pow_one] using stp 1
    · simpa [e, a, h5 y, cj] using stp 4
  let U := triSub a b c
  let V := triSub e b d
  let N := fiveConjClosure y x
  let H := U ⊓ V
  have ma : a ∈ U := Subgroup.subset_closure (by simp)
  have mb : b ∈ U := Subgroup.subset_closure (by simp)
  have mc : c ∈ U := Subgroup.subset_closure (by simp)
  have nb : b ∈ V := Subgroup.subset_closure (by simp)
  have nd : d ∈ V := Subgroup.subset_closure (by simp)
  have ne : e ∈ V := Subgroup.subset_closure (by simp)
  have nn : N ≤ Subgroup.normalizer H := by
    have hi : U ≤ Subgroup.normalizer H := by
      have p := fiveRow_nor (fiveRow_step row) h5
      rw [inf_comm, show triSub c b a = triSub a b c by
        unfold triSub; congr 1; ext u; simp; tauto] at p
      exact p
    have hj : V ≤ Subgroup.normalizer H := fiveRow_nor row h5
    apply (Subgroup.closure_le _).mpr
    intro w hw
    change w ∈ ({a, b, c, d, e} : Set G) at hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact hi ma
    · exact hi mb
    · exact hi mc
    · exact hj nd
    · exact hj ne
  have hn := Subgroup.normal_subgroupOf_of_le_normalizer nn
  let A : N := ⟨a, Subgroup.subset_closure (by simp [a])⟩
  let B : N := ⟨b, Subgroup.subset_closure (by simp [b])⟩
  let C : N := ⟨c, Subgroup.subset_closure (by simp [c])⟩
  let D : N := ⟨d, Subgroup.subset_closure (by simp [d])⟩
  let E : N := ⟨e, Subgroup.subset_closure (by simp [e])⟩
  have hgN : Subgroup.closure ({A, B, C, D, E} : Set N) = ⊤ := by
    apply Subgroup.map_subtype_inj.mp
    simp only [MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton,
      Subgroup.map_top, Subgroup.range_subtype]
    rfl
  let q := QuotientGroup.mk' (H.subgroupOf N)
  have hsur : Function.Surjective q := QuotientGroup.mk'_surjective _
  have hkill : cm (cm a d) c * cm (cm b e) d * cm (cm c a) e *
      cm (cm d b) a * cm (cm e c) b = 1 := by
    have cmrot (u v g : G) : cj (cm u v) g = cm (cj u g) (cj v g) := by unfold cm cj; group
    apply fiveRow_norm (y := y) h5 <;> rw [cmrot, cmrot] <;>
      simp only [row.ab, row.bc, row.cd, row.de, row.ea]
  have hQfin : Finite (N ⧸ H.subgroupOf N) := by
    have h5Q : IsExponentFive (N ⧸ H.subgroupOf N) :=
      five_of_surjective (fun z : N ↦ Subtype.ext (h5 z.1)) q hsur
    have hqb : q B = 1 := (QuotientGroup.eq_one_iff _).mpr (show b ∈ H from ⟨mb, nb⟩)
    have hqca : q C * q A = 1 := by
      rw [← map_mul]
      have ht : c * a ∈ V := by simpa [cj] using (fiveRow_half (fiveRow_step row) h5 0).2
      exact (QuotientGroup.eq_one_iff _).mpr (show c * a ∈ H from ⟨U.mul_mem mc ma, ht⟩)
    have hqed : q E * q D = 1 := by
      rw [← map_mul]
      have ht : e * d ∈ U := by simpa [cj] using (fiveRow_half row h5 0).2
      exact (QuotientGroup.eq_one_iff _).mpr (show e * d ∈ H from ⟨ht, V.mul_mem ne nd⟩)
    have hqc : q C = (q A)⁻¹ := eq_inv_of_mul_eq_one_left hqca
    have hqe : q E = (q D)⁻¹ := eq_inv_of_mul_eq_one_left hqed
    have hgenQ : Subgroup.closure ({q A, q D} : Set (N ⧸ H.subgroupOf N)) = ⊤ := by
      have hgq := congrArg (Subgroup.map q) hgN
      simp only [MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton,
        Subgroup.map_top, MonoidHom.range_eq_top.mpr hsur] at hgq
      apply top_unique
      rw [← hgq]
      apply (Subgroup.closure_le _).mpr
      let S := Subgroup.closure ({q A, q D} : Set (N ⧸ H.subgroupOf N))
      have mqa : q A ∈ S := Subgroup.subset_closure (by simp)
      have mqd : q D ∈ S := Subgroup.subset_closure (by simp)
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · exact mqa
      · rw [hqb]; exact S.one_mem
      · rw [hqc]; exact S.inv_mem mqa
      · exact mqd
      · rw [hqe]; exact S.inv_mem mqd
    have hzero : cm (cm (q A) (q D)) (q C) * cm (cm (q B) (q E)) (q D) *
        cm (cm (q C) (q A)) (q E) * cm (cm (q D) (q B)) (q A) *
        cm (cm (q E) (q C)) (q B) = 1 := by
      have ht : cm (cm A D) C * cm (cm B E) D * cm (cm C A) E *
          cm (cm D B) A * cm (cm E C) B = 1 := Subtype.ext hkill
      simpa only [cm, cj, map_mul, map_inv, map_one] using congrArg q ht
    have hu (z : N ⧸ H.subgroupOf N) : cm 1 z = 1 := by simp [cm, cj]
    have hv (z : N ⧸ H.subgroupOf N) : cm z 1 = 1 := by simp [cm, cj]
    have hw : cm (q A)⁻¹ (q A) = 1 := by unfold cm cj; group
    have hm : cm (cm (q A) (q D)) (q A)⁻¹ = 1 := by
      simpa only [hqb, hqc, hu, hv, hw, mul_one] using hzero
    have hcmu : Commute (q A) (cm (q A) (q D)) := by
      have h1 : (cm (q A) (q D))⁻¹ * ((q A)⁻¹)⁻¹ * cm (q A) (q D) * (q A)⁻¹ = 1 := by
        simpa [cm, cj, mul_assoc] using hm
      have h2 : cm (q A) (q D) * (q A)⁻¹ = (q A)⁻¹ * cm (q A) (q D) := by
        calc
          cm (q A) (q D) * (q A)⁻¹ =
              (q A)⁻¹ * cm (q A) (q D) *
              ((cm (q A) (q D))⁻¹ * ((q A)⁻¹)⁻¹ * cm (q A) (q D) * (q A)⁻¹) := by group
          _ = (q A)⁻¹ * cm (q A) (q D) := by rw [h1, mul_one]
      have h3 : Commute (cm (q A) (q D)) (q A)⁻¹ := h2
      simpa only [inv_inv] using h3.inv_right.symm
    apply finite_marked_of_commute h5Q hgenQ
    rw [show cj (q A) (q D) = q A * cm (q A) (q D) by simp [cm]]
    exact (Commute.refl _).mul_right hcmu
  have _ : H.IsFiniteRelIndex N :=
    Subgroup.isFiniteRelIndex_iff_finiteIndex.mpr
      (Subgroup.finiteIndex_iff_finite_quotient.mpr hQfin)
  have hrel : U.IsFiniteRelIndex N :=
    Subgroup.isFiniteRelIndex_of_le_left N (show H ≤ U from inf_le_left)
  have hN : N.FiniteIndex := fiveConj_finiteIndex h5 y x (by rwa [Set.pair_comm])
  have hinc : U ≤ N := by
    apply Subgroup.closure_mono
    intro w hw
    change w ∈ ({a, b, c} : Set G) at hw
    change w ∈ ({a, b, c, d, e} : Set G)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢
    tauto
  change U.FiniteIndex
  apply Subgroup.finiteIndex_iff.mpr
  rw [← Subgroup.relIndex_mul_index hinc]
  exact mul_ne_zero (Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero.mp hrel) hN.index_ne_zero

private lemma range_burnside25Lift {G : Type*} [Group G] (h5 : IsExponentFive G) (u v : G) :
    (burnside25Lift h5 u v).range = Subgroup.closure ({u, v} : Set G) := by
  rw [← Subgroup.map_top, ← burnside25_closure_ab, MonoidHom.map_closure, Set.image_pair,
    burnside25Lift_a, burnside25Lift_b]

private lemma chain_captures_finite {G : Type*} [Group G] {c : Set (Subgroup G)}
    (hne : c.Nonempty) (hchain : IsChain (· ≤ ·) c) {s : Set G} (hs : s.Finite)
    (hi : s ⊆ (sSup c : Subgroup G)) : ∃ H ∈ c, s ⊆ H := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    obtain ⟨H, hH⟩ := hne
    exact ⟨H, hH, Set.empty_subset _⟩
  | @insert a s _ _ ih =>
    obtain ⟨L, hL, h⟩ := ih ((Set.subset_insert a s).trans hi)
    obtain ⟨M, hM, ha⟩ :=
      (Subgroup.mem_sSup_of_directedOn hne hchain.directedOn).mp (hi (Set.mem_insert a s))
    obtain ⟨H, hH, leL, leM⟩ := hchain.directedOn L hL M hM
    refine ⟨H, hH, fun x hx ↦ ?_⟩
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact leM ha
    · exact leL (h hx)

private lemma exists_maximal_infinite_index {G : Type*} [Group G] [Group.FG G]
    (L : Subgroup G) (hn : L.Normal) (hi : ¬ L.FiniteIndex) :
    ∃ M : Subgroup G, L ≤ M ∧ M.Normal ∧ ¬ M.FiniteIndex ∧
      ∀ N : Subgroup G, N.Normal → M < N → N.FiniteIndex := by
  let S : Set (Subgroup G) := {H | H.Normal ∧ ¬ H.FiniteIndex}
  have bound : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ A ∈ c, ∃ U ∈ S, ∀ H ∈ c, H ≤ U := by
    intro c sub chain A hA
    refine ⟨sSup c, ⟨Subgroup.sSup_normal c (fun _ h ↦ (sub h).1), ?_⟩, fun _ h ↦ le_sSup h⟩
    intro hfin
    have fg : (sSup c).FG := (Group.fg_iff_subgroup_fg (sSup c)).mp inferInstance
    obtain ⟨s, e, hs⟩ := (Subgroup.fg_iff _).mp fg
    obtain ⟨H, hH, incl⟩ :=
      chain_captures_finite ⟨A, hA⟩ chain hs ((Subgroup.closure_le _).mp e.le)
    have le : sSup c ≤ H := e ▸ (Subgroup.closure_le _).mpr incl
    exact (sub hH).2 (Subgroup.finiteIndex_of_le le)
  obtain ⟨M, le, ⟨hM, inf⟩, max⟩ := zorn_le_nonempty₀ S bound L ⟨hn, hi⟩
  refine ⟨M, le, hM, inf, fun N hN hlt ↦ ?_⟩
  by_contra h
  exact hlt.not_ge (max ⟨hN, h⟩ hlt.le)

private lemma finite_factor {G P R : Type*} [Group G] [Group P] [Group R]
    (A : Subgroup G) (f : G →* P) (q : G →* R)
    (le : f.ker ≤ q.ker) (hf : Finite ↥(A.map f)) : Finite ↥(A.map q) := by
  classical
  have reps (z : A.map f) : ∃ a : G, a ∈ A ∧ f a = z.1 := Subgroup.mem_map.mp z.2
  choose r hr eq using reps
  apply Finite.of_surjective
    (fun z : A.map f ↦ (⟨q (r z), Subgroup.mem_map_of_mem q (hr z)⟩ : A.map q))
  intro u
  obtain ⟨a, ha, ea⟩ := Subgroup.mem_map.mp u.2
  let z : A.map f := ⟨f a, Subgroup.mem_map_of_mem f ha⟩
  refine ⟨z, Subtype.ext ?_⟩
  change q (r z) = u.1
  rw [← ea, ← inv_mul_eq_one, ← map_inv, ← map_mul]
  apply MonoidHom.mem_ker.mp
  apply le
  apply MonoidHom.mem_ker.mpr
  rw [map_mul, map_inv, eq, inv_mul_cancel]

private def fixedB25 : Subgroup Burnside25 :=
  Subgroup.closure ({cj b25A b25B⁻¹, b25A, cj b25A b25B} : Set Burnside25)

private lemma fixedB25_finiteIndex : fixedB25.FiniteIndex := by
  have hbase : Subgroup.closure ({cj b25A b25B⁻¹, b25B} : Set Burnside25) = ⊤ := by
    apply top_unique
    rw [← burnside25_closure_ab]
    apply (Subgroup.closure_le _).mpr
    let L := Subgroup.closure ({cj b25A b25B⁻¹, b25B} : Set Burnside25)
    have my : b25B ∈ L := Subgroup.subset_closure (by simp)
    have mb : cj b25A b25B⁻¹ ∈ L := Subgroup.subset_closure (by simp)
    refine Set.pair_subset_iff.mpr ⟨?_, my⟩
    change b25A ∈ L
    have ha_eq : b25B⁻¹ * cj b25A b25B⁻¹ * b25B = b25A := by unfold cj; group
    rw [← ha_eq]
    exact L.mul_mem (L.mul_mem (L.inv_mem my) mb) my
  have hidx := exponent_five_triple_finiteIndex burnside25_exponent_five hbase
  have heq : Subgroup.closure
      ({cj b25A b25B⁻¹, b25B⁻¹ * cj b25A b25B⁻¹ * b25B,
        (b25B ^ 2)⁻¹ * cj b25A b25B⁻¹ * b25B ^ 2} : Set Burnside25) = fixedB25 := by
    have f1 : b25B⁻¹ * cj b25A b25B⁻¹ * b25B = b25A := by unfold cj; group
    have f2 : (b25B ^ 2)⁻¹ * cj b25A b25B⁻¹ * b25B ^ 2 = cj b25A b25B := by
      unfold cj; rw [pow_two]; group
    rw [f1, f2, fixedB25]
  rwa [heq] at hidx

private lemma conj_mul_cj {G : Type*} [Group G] (r s t : G) :
    cj r (s * t) = cj (cj r s) t := by
  simp [cj, mul_assoc]

private lemma unchanged_cj {G : Type*} [Group G] {r s : G} (h : Commute s r) :
    cj r s = r := by
  rw [cj, mul_assoc, ← h.eq, inv_mul_cancel_left]

private lemma fixedB25_eqOn {G : Type*} [Group G] {a y z : G} (h5 : IsExponentFive G)
    (za : Commute z a) (zb : Commute z (cj a y)) :
    Set.EqOn (burnside25Lift h5 a (y * z)) (burnside25Lift h5 a y)
      (fixedB25 : Set Burnside25) := by
  apply MonoidHom.eqOn_closure
  intro w hw
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl
  · have e : cj a (y * z)⁻¹ = cj a y⁻¹ := by
      rw [mul_inv_rev, conj_mul_cj, unchanged_cj za.inv_left]
    simpa only [cj, map_mul, map_inv, burnside25Lift_a, burnside25Lift_b] using e
  · simp
  · have e : cj a (y * z) = cj a y := by rw [conj_mul_cj, unchanged_cj zb]
    simpa only [cj, map_mul, map_inv, burnside25Lift_a, burnside25Lift_b] using e

private lemma central_core {G : Type*} [Group G] {a y z : G} (h5 : IsExponentFive G)
    (hgen : Subgroup.closure ({a, y} : Set G) = ⊤)
    (za : Commute z a) (zb : Commute z (cj a y)) :
    ∃ L : Subgroup G, L.Normal ∧ L.FiniteIndex ∧ z ∈ Subgroup.centralizer (L : Set G) := by
  let f := burnside25Lift h5 a y
  let g := burnside25Lift h5 a (y * z)
  have hsur : Function.Surjective f :=
    MonoidHom.range_eq_top.mp ((range_burnside25Lift h5 a y).trans hgen)
  have _ : fixedB25.FiniteIndex := fixedB25_finiteIndex
  let U := fixedB25.normalCore
  have nU : U.Normal := inferInstanceAs fixedB25.normalCore.Normal
  have _ : U.FiniteIndex := inferInstanceAs fixedB25.normalCore.FiniteIndex
  refine ⟨U.map f, nU.map f hsur, Subgroup.FiniteIndex.map_of_surjective U hsur, ?_⟩
  apply Subgroup.mem_centralizer_iff.mpr
  intro k hk
  obtain ⟨v, hv, rfl⟩ := Subgroup.mem_map.mp hk
  have agree := fixedB25_eqOn h5 za zb
  have sh := agree (Subgroup.normalCore_le fixedB25 (nU.conj_mem' _ hv b25B⁻¹))
  change g (cj v b25B⁻¹) = f (cj v b25B⁻¹) at sh
  have gv := agree (Subgroup.normalCore_le fixedB25 hv)
  rw [cj, map_mul, map_mul, map_inv, map_inv, gv,
    show g b25B = y * z from burnside25Lift_b _ _ _,
    map_mul, map_mul, map_inv, map_inv,
    show f b25B = y from burnside25Lift_b _ _ _,
    inv_inv, inv_inv, mul_inv_rev] at sh
  have t := congrArg (fun p ↦ y⁻¹ * p * y) sh
  have e : z * f v * z⁻¹ = f v := by
    simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using t
  exact (mul_inv_eq_iff_eq_mul.mp e).symm

private lemma ji_central {G : Type*} [Group G] [Group.FG G] {a y z : G}
    (h5 : IsExponentFive G) (hgen : Subgroup.closure ({a, y} : Set G) = ⊤)
    (hi : ¬ Finite G) (hji : ∀ L : Subgroup G, L.Normal → L ≠ ⊥ → L.FiniteIndex)
    (za : Commute z a) (zb : Commute z (cj a y)) : z = 1 := by
  obtain ⟨L, _, _, m⟩ := central_core h5 hgen za zb
  by_contra hz
  have hne : Subgroup.centralizer (L : Set G) ≠ ⊥ :=
    fun eq ↦ hz (Subgroup.mem_bot.mp (eq ▸ m))
  have _ : (Subgroup.centralizer (L : Set G)).FiniteIndex := hji _ inferInstance hne
  let A := L ⊓ Subgroup.centralizer (L : Set G)
  have _ : A.FiniteIndex := inferInstanceAs (L ⊓ Subgroup.centralizer (L : Set G)).FiniteIndex
  have hab : IsMulCommutative A := isMulCommutative_iff.mpr fun s t ↦
    Subtype.ext (Subgroup.mem_centralizer_iff.mp t.2.2 _ s.2.1)
  let _ : CommGroup A := Group.commGroupOfCenterEqTop (Subgroup.center_eq_top_iff.mpr hab)
  have _ : Finite A :=
    CommGroup.finite_of_fg_isMulTorsion _ ((torsion_of_five h5).subgroup _)
  have hnn := mul_ne_zero (Nat.card_pos (α := A)).ne' A.index_ne_zero
  rw [Subgroup.card_mul_index] at hnn
  exact hi (Nat.finite_of_card_ne_zero hnn)

private lemma finite_commutes_of_rigid {G : Type*} [Group G] {a y : G}
    (h5 : IsExponentFive G)
    (hrigid : ∀ z, Commute z a → Commute z (cj a y) → z = 1)
    (hfin : Finite ↥(Subgroup.closure ({a, cj a y} : Set G))) :
    IsMulCommutative ↥(Subgroup.closure ({a, cj a y} : Set G)) := by
  let L := Subgroup.closure ({a, cj a y} : Set G)
  have hpg : IsPGroup 5 L := fun g ↦ ⟨1, by rw [pow_one]; exact Subtype.ext (h5 g.1)⟩
  let u : L := ⟨a, Subgroup.subset_closure (by simp)⟩
  let v : L := ⟨cj a y, Subgroup.subset_closure (by simp)⟩
  have hsm : Subsingleton L := by
    by_contra hn
    have _ : Nontrivial L := not_subsingleton_iff_nontrivial.mp hn
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    have _ := hpg.center_nontrivial
    obtain ⟨z, hz⟩ := exists_ne (1 : Subgroup.center L)
    have hf (t : L) : Commute z.1.1 t.1 :=
      congrArg Subtype.val (Subgroup.mem_center_iff.mp z.2 t).symm
    apply hz
    exact Subtype.ext (Subtype.ext (hrigid z.1.1 (hf u) (hf v)))
  exact isMulCommutative_iff.mpr fun _ _ ↦ Subsingleton.elim _ _

/-- Self-contained, coset-table-free Mathlib proof of `Single.adjacent`: in any group `G` of
exponent dividing `5`, `⟨a, b⁻¹ a b⟩` is finite if and only if `⟨a, b⟩` is finite. -/
theorem exponent_five_adjacent_finite_iff {G : Type*} [Group G] (h5 : IsExponentFive G)
    (a b : G) :
    Finite ↥(Subgroup.closure ({a, b⁻¹ * a * b} : Set G)) ↔
      Finite ↥(Subgroup.closure ({a, b} : Set G)) := by
  constructor
  · intro hff
    by_contra hii
    let f := burnside25Lift h5 a b
    have hinf_ker : ¬ f.ker.FiniteIndex := by
      intro hfi
      have _ := Subgroup.finiteIndex_iff_finite_quotient.mp hfi
      rw [← range_burnside25Lift h5 a b] at hii
      exact hii (Finite.of_surjective _ (QuotientGroup.quotientKerEquivRange f).surjective)
    obtain ⟨D, hle, hnD, hinfD, hmaxD⟩ :=
      exists_maximal_infinite_index f.ker inferInstance hinf_ker
    let q := QuotientGroup.mk' D
    have hsur : Function.Surjective q := QuotientGroup.mk'_surjective D
    let A := Subgroup.closure ({b25A, cj b25A b25B} : Set Burnside25)
    have hff' : Finite ↥(A.map f) := by
      simpa only [A, MonoidHom.map_closure, Set.image_pair, f, cj, map_inv, map_mul,
        burnside25Lift_a, burnside25Lift_b] using hff
    have hsub : f.ker ≤ q.ker := hle.trans (QuotientGroup.ker_mk' D).ge
    have hfinQ : Finite ↥(Subgroup.closure ({q b25A, cj (q b25A) (q b25B)} :
        Set (Burnside25 ⧸ D))) := by
      simpa only [A, MonoidHom.map_closure, Set.image_pair, cj, map_inv, map_mul] using
        finite_factor A f q hsub hff'
    have hQ_inf : ¬ Finite (Burnside25 ⧸ D) :=
      fun _ ↦ hinfD Subgroup.finiteIndex_of_finite_quotient
    have hQ_ji : ∀ N : Subgroup (Burnside25 ⧸ D), N.Normal → N ≠ ⊥ → N.FiniteIndex := by
      intro N hN hne
      have hlt : D < N.comap q := by
        refine lt_of_eq_of_lt (QuotientGroup.ker_mk' D).symm
          (lt_of_le_of_ne (q.ker_le_comap N) fun he ↦ hne (bot_unique fun x hx ↦ ?_))
        obtain ⟨w, rfl⟩ := hsur x
        have hw : w ∈ q.ker := he.symm ▸ (show w ∈ N.comap q from hx)
        exact Subgroup.mem_bot.mpr (MonoidHom.mem_ker.mp hw)
      rw [Subgroup.finiteIndex_iff, ← N.index_comap_of_surjective hsur]
      exact Subgroup.finiteIndex_iff.mp (hmaxD _ (hN.comap q) hlt)
    have h5Q := five_of_surjective burnside25_exponent_five q hsur
    have hgenQ := generated_of_surjective burnside25_closure_ab q hsur
    have _ : Group.FG (Burnside25 ⧸ D) := Group.fg_of_surjective hsur
    have hab := finite_commutes_of_rigid h5Q (fun _ ↦ ji_central h5Q hgenQ hQ_inf hQ_ji) hfinQ
    let S := Subgroup.closure ({q b25A, cj (q b25A) (q b25B)} : Set (Burnside25 ⧸ D))
    let u : S := ⟨q b25A, Subgroup.subset_closure (by simp)⟩
    let v : S := ⟨cj (q b25A) (q b25B), Subgroup.subset_closure (by simp)⟩
    have hcomm : Commute (q b25A) (cj (q b25A) (q b25B)) :=
      congrArg Subtype.val (isMulCommutative_iff.mp hab u v)
    exact hQ_inf (finite_marked_of_commute h5Q hgenQ hcomm)
  · intro hfin
    let L := Subgroup.closure ({a, b} : Set G)
    have ha : a ∈ L := Subgroup.subset_closure (by simp)
    have hb : b ∈ L := Subgroup.subset_closure (by simp)
    have hle : Subgroup.closure ({a, b⁻¹ * a * b} : Set G) ≤ L :=
      (Subgroup.closure_le _).mpr (Set.pair_subset_iff.mpr
        ⟨ha, L.mul_mem (L.mul_mem (L.inv_mem hb) ha) hb⟩)
    exact Finite.of_injective _ (Subgroup.inclusion_injective hle)

end AdjacentPair

theorem burnside25_infinite_iff_b0_b1_infinite :
    Burnside25Infinite ↔ Infinite ↥(Subgroup.closure ({b25_b0, b25_b1} : Set Burnside25)) := by
  rw [burnside25Infinite_iff_not_finite, ← not_finite_iff_infinite]
  apply not_congr
  have hadj := exponent_five_adjacent_finite_iff burnside25_exponent_five b25B b25A
  change Finite ↥(Subgroup.closure ({b25_b0, b25_b1} : Set Burnside25)) ↔
    Finite ↥(Subgroup.closure ({b25B, b25A} : Set Burnside25)) at hadj
  rw [Set.pair_comm b25B b25A, burnside25_closure_ab] at hadj
  refine ⟨fun htop ↦ ?_, fun hfin ↦ ?_⟩
  · let _ := htop
    exact hadj.mpr (Finite.of_equiv _ Subgroup.topEquiv.toEquiv.symm)
  · let _ := hadj.mp hfin
    exact Finite.of_equiv _ Subgroup.topEquiv.toEquiv

theorem burnside25_infinite_iff_adjacent_pair_infinite :
    Burnside25Infinite ↔
      Infinite ↥(Subgroup.closure ({b25_b1, b25_d * b25_b1 * b25_d⁻¹} : Set Burnside25)) := by
  rw [burnside25_infinite_iff_b0_b1_infinite, ← not_finite_iff_infinite,
    ← not_finite_iff_infinite]
  apply not_congr
  have hadj := exponent_five_adjacent_finite_iff burnside25_exponent_five b25_b1 b25_d⁻¹
  rw [inv_inv] at hadj
  have hcl : Subgroup.closure ({b25_b1, b25_d⁻¹} : Set Burnside25) =
      Subgroup.closure ({b25_b0, b25_b1} : Set Burnside25) := by
    have hdinv : b25_d⁻¹ = b25_b0 * b25_b1 := by unfold b25_d; group
    rw [hdinv]
    apply le_antisymm
    · apply (Subgroup.closure_le _).mpr
      let R := Subgroup.closure ({b25_b0, b25_b1} : Set Burnside25)
      have m0 : b25_b0 ∈ R := Subgroup.subset_closure (by simp)
      have m1 : b25_b1 ∈ R := Subgroup.subset_closure (by simp)
      exact Set.pair_subset_iff.mpr ⟨m1, R.mul_mem m0 m1⟩
    · apply (Subgroup.closure_le _).mpr
      let L := Subgroup.closure ({b25_b1, b25_b0 * b25_b1} : Set Burnside25)
      have m1 : b25_b1 ∈ L := Subgroup.subset_closure (by simp)
      have m01 : b25_b0 * b25_b1 ∈ L := Subgroup.subset_closure (by simp)
      have m0 : b25_b0 ∈ L := by
        simpa only [mul_inv_cancel_right] using L.mul_mem m01 (L.inv_mem m1)
      exact Set.pair_subset_iff.mpr ⟨m0, m1⟩
  rw [hcl] at hadj
  exact hadj.symm

/-- Right-multiplication set stabilizer `{g : G | S g = S}` of a finite subset `S : Finset G`. -/
def rightStabilizer {G : Type*} [Group G] [DecidableEq G] (S : Finset G) : Subgroup G where
  carrier := {g : G | S.image (· * g) = S}
  one_mem' := by
    change S.image (· * 1) = S
    simp only [mul_one]
    exact Finset.image_id
  mul_mem' {u v} hu hv := by
    change S.image (· * (u * v)) = S
    have hcomp : S.image (· * (u * v)) = (S.image (· * u)).image (· * v) := by
      rw [Finset.image_image]
      congr 1
      ext x
      exact (mul_assoc x u v).symm
    rw [hcomp, hu, hv]
  inv_mem' {u} hu := by
    change S.image (· * u⁻¹) = S
    have h1 : (S.image (· * u)).image (· * u⁻¹) = S.image (· * u⁻¹) := by rw [hu]
    rw [Finset.image_image] at h1
    simp only [Function.comp_def, mul_inv_cancel_right] at h1
    rw [show (fun x : G ↦ x) = id from rfl, Finset.image_id] at h1
    exact h1.symm

theorem finite_rightStabilizer_of_nonempty_finset {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) (hne : S.Nonempty) : Finite ↥(rightStabilizer S) := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hmem_aux (w : G) (hw : S.image (· * w) = S) : x₀ * w ∈ S := by
    rw [← hw]
    exact Finset.mem_image_of_mem _ hx₀
  refine Finite.of_injective
    (fun g : rightStabilizer S ↦ (⟨x₀ * g.1, hmem_aux g.1 g.2⟩ : ↥S)) ?_
  intro g₁ g₂ heq
  exact Subtype.ext (mul_left_cancel (congrArg Subtype.val heq))

/-- Explicit endomorphism `α` of `Burnside25` sending `a ↦ a b⁻¹` and `b ↦ b` (`Measure.md` §1). -/
def b25Alpha : Burnside25 →* Burnside25 :=
  burnside25Lift burnside25_exponent_five (b25A * b25B⁻¹) b25B

/-- Explicit shear endomorphism `T(g) = d α(g) d⁻¹` on `Burnside25` (`Path.md` §1, `Sections.md`
§2), where `d = b₁⁻¹ b₀⁻¹`. -/
def b25ShearT : Burnside25 →* Burnside25 :=
  (MulAut.conj b25_d).toMonoidHom.comp b25Alpha

private lemma b25ShearT_b1 : b25ShearT b25_b1 = b25_b1 := by
  change b25_d * b25Alpha b25_b1 * b25_d⁻¹ = b25_b1
  unfold b25Alpha b25_d b25_b1 b25_b0
  simp only [map_mul, map_inv, burnside25Lift_a, burnside25Lift_b]
  group

private lemma b25ShearT_b0_inv_mul_d : b25ShearT b25_b0⁻¹ * b25_d = b25_d * b25_b0⁻¹ := by
  change (b25_d * b25Alpha b25_b0⁻¹ * b25_d⁻¹) * b25_d = b25_d * b25_b0⁻¹
  unfold b25Alpha b25_d b25_b1 b25_b0
  simp only [map_inv, burnside25Lift_b]
  group

private lemma b25ShearT_d : b25ShearT b25_d = b25_b1⁻¹ * b25_d * b25_b1 := by
  change b25_d * b25Alpha b25_d * b25_d⁻¹ = b25_b1⁻¹ * b25_d * b25_b1
  unfold b25Alpha b25_d b25_b1 b25_b0
  simp only [map_mul, map_inv, burnside25Lift_a, burnside25Lift_b]
  group

private lemma b25ShearT_iter_d :
    ∀ n : ℕ, (b25ShearT^[n]) b25_d = (b25_b1 ^ n)⁻¹ * b25_d * b25_b1 ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Function.iterate_succ_apply', b25ShearT_iter_d n, map_mul, map_mul, map_inv, map_pow,
      b25ShearT_b1, b25ShearT_d, pow_succ']
    group

private lemma finset_image_iter_eq {α : Type*} [DecidableEq α] {S : Finset α} {f : α → α}
    (hf : S.image f = S) : ∀ n : ℕ, S.image (f^[n]) = S
  | 0 => by simp
  | n + 1 => by
    rw [Function.iterate_succ', ← Finset.image_image, finset_image_iter_eq hf n, hf]

/-- Regular-cover four-cell set-transport reduction of `Sections.md` §2 (`SC2`):
if finite subsets `S₂₂₀, S₁₁₀ ⊆ Burnside25` with `S₂₂₀` nonempty satisfy the three coarse
row-crossing identities (`T(S₂₂₀) = S₂₂₀` on cut 2 at `220`, `T(S₁₁₀) = S₁₁₀` on cut 2 at `110`,
and `S₁₁₀ b₀⁻¹ = T(S₂₂₀ b₀⁻¹) d` on cut 0 through `010`), then `Burnside25` is finite. -/
theorem burnside25_finite_of_four_cell_set_transport [DecidableEq Burnside25]
    (S220 S110 : Finset Burnside25) (hne : S220.Nonempty)
    (h220 : S220.image b25ShearT = S220)
    (h110 : S110.image b25ShearT = S110)
    (h010 : S110.image (· * b25_b0⁻¹) =
      (S220.image (· * b25_b0⁻¹)).image (fun y ↦ b25ShearT y * b25_d)) :
    Finite Burnside25 := by
  have hS110 : S110 = S220.image (· * b25_d) := by
    have hrhs : (S220.image (· * b25_b0⁻¹)).image (fun y ↦ b25ShearT y * b25_d) =
        (S220.image (· * b25_d)).image (· * b25_b0⁻¹) := by
      calc
        (S220.image (· * b25_b0⁻¹)).image (fun y ↦ b25ShearT y * b25_d)
          = S220.image (fun x ↦ (b25ShearT x * b25_d) * b25_b0⁻¹) := by
            rw [Finset.image_image]
            congr 1; ext x
            simp only [Function.comp_apply, map_mul, mul_assoc, b25ShearT_b0_inv_mul_d]
        _ = ((S220.image b25ShearT).image (· * b25_d)).image (· * b25_b0⁻¹) := by
            rw [Finset.image_image, Finset.image_image]; rfl
        _ = (S220.image (· * b25_d)).image (· * b25_b0⁻¹) := by rw [h220]
    rw [hrhs] at h010
    have hmul := congrArg (fun A : Finset Burnside25 ↦ A.image (· * b25_b0)) h010
    simp only [Finset.image_image, Function.comp_def, inv_mul_cancel_right] at hmul
    rwa [show (fun x : Burnside25 ↦ x) = id from rfl, Finset.image_id] at hmul
  let v := b25_b1
  let d := b25_d
  let h : ℕ → Burnside25 := fun n ↦ (v ^ n)⁻¹ * d * v ^ n * d⁻¹
  have h_stab (n : ℕ) : h n ∈ rightStabilizer S220 := by
    change S220.image (· * h n) = S220
    have hhom (x y : Burnside25) :
        (b25ShearT^[n]) (x * y) = (b25ShearT^[n]) x * (b25ShearT^[n]) y := by
      induction n with
      | zero => rfl
      | succ k ih => simp only [Function.iterate_succ_apply', ih, map_mul]
    have h1 : S110 = S220.image (· * (b25ShearT^[n]) b25_d) := by
      calc
        S110 = S110.image (b25ShearT^[n]) := (finset_image_iter_eq h110 n).symm
        _ = (S220.image (· * b25_d)).image (b25ShearT^[n]) := by rw [hS110]
        _ = (S220.image (b25ShearT^[n])).image (· * (b25ShearT^[n]) b25_d) := by
            rw [Finset.image_image, Finset.image_image]
            congr 1; ext x; exact hhom x b25_d
        _ = S220.image (· * (b25ShearT^[n]) b25_d) := by rw [finset_image_iter_eq h220 n]
    rw [hS110] at h1
    have h2 := congrArg (fun A : Finset Burnside25 ↦ A.image (· * b25_d⁻¹)) h1
    simp only [Finset.image_image, Function.comp_def, mul_inv_cancel_right] at h2
    rw [show (fun x : Burnside25 ↦ x) = id from rfl, Finset.image_id] at h2
    have h3 : S220.image (fun x ↦ x * (b25ShearT^[n]) b25_d * b25_d⁻¹) =
        S220.image (· * h n) := by
      congr 1; ext x
      rw [b25ShearT_iter_d n]
      dsimp [h, v, d]
      group
    exact h3.symm.trans h2.symm
  let H0 : Subgroup Burnside25 := Subgroup.closure (Set.range fun i : Fin 5 ↦ h i.1)
  have hH0_le : H0 ≤ rightStabilizer S220 := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    exact h_stab i.1
  have _ : Finite ↥(rightStabilizer S220) := finite_rightStabilizer_of_nonempty_finset S220 hne
  have _ : Finite ↥H0 := Finite.of_injective _ (Subgroup.inclusion_injective hH0_le)
  have hh_mem (n : ℕ) (hn : n ≤ 5) : h n ∈ H0 := by
    by_cases h5 : n = 5
    · subst h5
      have hv5 : v ^ 5 = 1 := burnside25_exponent_five v
      have h5eq : h 5 = 1 := by dsimp [h]; rw [hv5]; group
      rw [h5eq]
      exact H0.one_mem
    · exact Subgroup.subset_closure ⟨⟨n, by omega⟩, rfl⟩
  have hconj1 : ∀ u ∈ H0, v⁻¹ * u * v ∈ H0 := by
    have hle : H0 ≤ H0.comap (MulAut.conj v⁻¹).toMonoidHom := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i, rfl⟩
      change v⁻¹ * h i.1 * v ∈ H0
      have hid : v⁻¹ * h i.1 * v = h (i.1 + 1) * (h 1)⁻¹ := by
        dsimp [h]; rw [pow_succ]; group
      rw [hid]
      exact H0.mul_mem (hh_mem (i.1 + 1) (by omega)) (H0.inv_mem (hh_mem 1 (by decide)))
    intro u hu
    simpa [MulAut.conj_apply] using hle hu
  have hconj_pow (k : ℕ) : ∀ {u : Burnside25}, u ∈ H0 → (v ^ k)⁻¹ * u * v ^ k ∈ H0 := by
    induction k with
    | zero =>
      intro u hu
      simpa using hu
    | succ k ih =>
      intro u hu
      have hstep := hconj1 _ (ih hu)
      simpa only [pow_succ, mul_inv_rev, mul_assoc] using hstep
  let K : Subgroup Burnside25 := Subgroup.closure (insert v (H0 : Set Burnside25))
  have hvK : v ∈ K := Subgroup.subset_closure (Set.mem_insert v _)
  have hH0_K : H0 ≤ K :=
    fun u hu ↦ Subgroup.subset_closure (Set.mem_insert_of_mem v hu)
  have hrep : ∀ z ∈ K, ∃ (i : Fin 5) (u : H0), z = v ^ i.1 * u.1 := by
    intro z hz
    induction hz using Subgroup.closure_induction_left with
    | one => exact ⟨0, 1, by simp⟩
    | mul_left w hw g _ ih =>
      obtain ⟨i, u, rfl⟩ := ih
      rcases Set.mem_insert_iff.mp hw with rfl | hwH
      · refine ⟨⟨(i.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩, u, ?_⟩
        have hv_mod : v * v ^ i.1 = v ^ ((i.1 + 1) % 5) := by
          rw [← pow_succ']
          by_cases hlt : i.1 + 1 < 5
          · rw [Nat.mod_eq_of_lt hlt]
          · have heq5 : i.1 + 1 = 5 := by omega
            rw [heq5, burnside25_exponent_five]; simp
        rw [← mul_assoc, hv_mod]
      · refine ⟨i, ⟨((v ^ i.1)⁻¹ * w * v ^ i.1) * u.1, H0.mul_mem (hconj_pow i.1 hwH) u.2⟩, ?_⟩
        group
    | inv_mul_cancel w hw g _ ih =>
      obtain ⟨i, u, rfl⟩ := ih
      rcases Set.mem_insert_iff.mp hw with rfl | hwH
      · refine ⟨⟨(i.1 + 4) % 5, Nat.mod_lt _ (by decide)⟩, u, ?_⟩
        have hv4 : v⁻¹ = v ^ 4 :=
          (eq_inv_of_mul_eq_one_right
            (by rw [← pow_succ']; exact burnside25_exponent_five v)).symm
        have hv_mod : v⁻¹ * v ^ i.1 = v ^ ((i.1 + 4) % 5) := by
          rw [hv4, ← pow_add, add_comm 4 i.1]
          have hdiv : i.1 + 4 = (i.1 + 4) % 5 + 5 * ((i.1 + 4) / 5) :=
            (Nat.mod_add_div (i.1 + 4) 5).symm
          conv_lhs => rw [hdiv]
          rw [pow_add, pow_mul, burnside25_exponent_five, one_pow, mul_one]
        rw [← mul_assoc, hv_mod]
      · refine ⟨i, ⟨((v ^ i.1)⁻¹ * w⁻¹ * v ^ i.1) * u.1,
            H0.mul_mem (hconj_pow i.1 (H0.inv_mem hwH)) u.2⟩, ?_⟩
        group
  have hK_fin : Finite ↥K := by
    refine Finite.of_surjective
      (fun p : Fin 5 × H0 ↦ (⟨v ^ p.1.1 * p.2.1, K.mul_mem (K.pow_mem hvK _) (hH0_K p.2.2)⟩ : K))
      ?_
    intro z
    obtain ⟨i, u, heq⟩ := hrep z.1 z.2
    exact ⟨(i, u), Subtype.ext heq.symm⟩
  have hadj_le : Subgroup.closure ({b25_b1, b25_d * b25_b1 * b25_d⁻¹} : Set Burnside25) ≤ K := by
    apply (Subgroup.closure_le _).mpr
    refine Set.pair_subset_iff.mpr ⟨hvK, ?_⟩
    have hvh1 : v * h 1 = b25_d * b25_b1 * b25_d⁻¹ := by dsimp [h, v, d]; rw [pow_one]; group
    rw [← hvh1]
    exact K.mul_mem hvK (hH0_K (hh_mem 1 (by decide)))
  have hadj_fin :
      Finite ↥(Subgroup.closure ({b25_b1, b25_d * b25_b1 * b25_d⁻¹} : Set Burnside25)) :=
    Finite.of_injective _ (Subgroup.inclusion_injective hadj_le)
  by_contra hinf
  have hb25_inf : Burnside25Infinite := burnside25Infinite_iff_not_finite.mpr hinf
  exact not_finite_iff_infinite.mpr
    (burnside25_infinite_iff_adjacent_pair_infinite.mp hb25_inf) hadj_fin

/-! ## Section 3: Five-Retraction `Y₄ → G₂⁵` Laws & Vanishing of `W₂₀ = [S₁, R₋₁]` -/

/-- All rewritten equal-step 4-letter fifth-power laws (such as `(a b a B)⁵` and all its cyclic
shifts and automorphic steps `d ≠ 0`) vanish identically under `decagonRetract` in *every* group
`H`. -/
theorem g4_retraction_kills_equal_step_four_letter {H : Type*} [Group H] (x y : H)
    (j d : Fin 5) (hd : d ≠ 0) (c : ℤ) :
    decagonRetract x y j.1 ^ c *
      decagonRetract x y (j.1 + d.1) ^ (-c) *
      decagonRetract x y (j.1 + 2 * d.1) ^ c *
      decagonRetract x y (j.1 + 3 * d.1) ^ (-c) *
      decagonRetract x y (j.1 + 4 * d.1) ^ c *
      decagonRetract x y j.1 ^ (-c) *
      decagonRetract x y (j.1 + d.1) ^ c *
      decagonRetract x y (j.1 + 2 * d.1) ^ (-c) *
      decagonRetract x y (j.1 + 3 * d.1) ^ c *
      decagonRetract x y (j.1 + 4 * d.1) ^ (-c) = 1 := by
  have hd0 : d.1 ≠ 0 := fun h ↦ hd (Fin.ext h)
  rcases j with ⟨_ | _ | _ | _ | _ | j, hj⟩
  · rcases d with ⟨_ | _ | _ | _ | _ | d, hlt⟩
    · exact absurd rfl hd0
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · omega
  · rcases d with ⟨_ | _ | _ | _ | _ | d, hlt⟩
    · exact absurd rfl hd0
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · omega
  · rcases d with ⟨_ | _ | _ | _ | _ | d, hlt⟩
    · exact absurd rfl hd0
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · omega
  · rcases d with ⟨_ | _ | _ | _ | _ | d, hlt⟩
    · exact absurd rfl hd0
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · omega
  · rcases d with ⟨_ | _ | _ | _ | _ | d, hlt⟩
    · exact absurd rfl hd0
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · dsimp [decagonRetract]; group
    · omega
  · omega

private lemma conj_pow_five_eq_one {H : Type*} [Group H] {u : H} (hu : u ^ 5 = 1) (g : H) :
    (g * u * g⁻¹) ^ 5 = 1 := by
  calc
    (g * u * g⁻¹) ^ 5 = g * u ^ 5 * g⁻¹ := by simp only [pow_succ, pow_zero, one_mul]; group
    _ = 1 := by rw [hu]; group

/-- All rewritten opposite-step 4-letter fifth-power laws `(b_j^{±1} b_{j+d}^{±1})⁵` (including
`[a⁻¹, b⁻¹]⁵` across all five shifts `j : Fin 5`) vanish under `decagonRetract x y` in any group
`H` satisfying the four `G₂` laws `x⁵ = y⁵ = (x y)⁵ = (x y⁻¹)⁵ = 1`. -/
theorem g4_retraction_kills_opposite_step_four_letter {H : Type*} [Group H] (x y : H)
    (hx : x ^ 5 = 1) (hy : y ^ 5 = 1) (hxy : (x * y) ^ 5 = 1) (hxY : (x * y⁻¹) ^ 5 = 1)
    (j k : Fin 5) (sj sk : Bool) :
    ((cond sj (decagonRetract x y j.1) (decagonRetract x y j.1)⁻¹) *
      (cond sk (decagonRetract x y k.1) (decagonRetract x y k.1)⁻¹)) ^ 5 = 1 := by
  have hX : x⁻¹ ^ 5 = 1 := by rw [inv_pow, hx, inv_one]
  have hY : y⁻¹ ^ 5 = 1 := by rw [inv_pow, hy, inv_one]
  have hx2 : (x * x) ^ 5 = 1 := by
    calc
      (x * x) ^ 5 = (x ^ 5) ^ 2 := by simp only [pow_succ, pow_zero, one_mul]; group
      _ = 1 := by rw [hx]; simp
  have hX2 : (x⁻¹ * x⁻¹) ^ 5 = 1 := by
    calc
      (x⁻¹ * x⁻¹) ^ 5 = ((x * x) ^ 5)⁻¹ := by simp only [pow_succ, pow_zero, one_mul]; group
      _ = 1 := by rw [hx2, inv_one]
  have hy2 : (y * y) ^ 5 = 1 := by
    calc
      (y * y) ^ 5 = (y ^ 5) ^ 2 := by simp only [pow_succ, pow_zero, one_mul]; group
      _ = 1 := by rw [hy]; simp
  have hY2 : (y⁻¹ * y⁻¹) ^ 5 = 1 := by
    calc
      (y⁻¹ * y⁻¹) ^ 5 = ((y * y) ^ 5)⁻¹ := by simp only [pow_succ, pow_zero, one_mul]; group
      _ = 1 := by rw [hy2, inv_one]
  have hyx : (y * x) ^ 5 = 1 := by
    simpa [mul_assoc] using conj_pow_five_eq_one hxy y
  have hYx : (y⁻¹ * x) ^ 5 = 1 := by
    simpa [mul_assoc] using conj_pow_five_eq_one hxY y⁻¹
  have hXY : (x⁻¹ * y⁻¹) ^ 5 = 1 := by
    have h1 : x⁻¹ * y⁻¹ = (y * x)⁻¹ := by group
    rw [h1, inv_pow, hyx, inv_one]
  have hXy : (x⁻¹ * y) ^ 5 = 1 := by
    have h1 : x⁻¹ * y = (y⁻¹ * x)⁻¹ := by group
    rw [h1, inv_pow, hYx, inv_one]
  have hyX : (y * x⁻¹) ^ 5 = 1 := by
    have h1 : y * x⁻¹ = (x * y⁻¹)⁻¹ := by group
    rw [h1, inv_pow, hxY, inv_one]
  have hYX : (y⁻¹ * x⁻¹) ^ 5 = 1 := by
    have h1 : y⁻¹ * x⁻¹ = (x * y)⁻¹ := by group
    rw [h1, inv_pow, hxy, inv_one]
  fin_cases j <;> fin_cases k <;> cases sj <;> cases sk <;>
    dsimp [decagonRetract, cond] <;>
    simp only [inv_inv, inv_one, one_mul, mul_one, mul_inv_cancel, inv_mul_cancel, one_pow] <;>
    assumption

/-- Image of star mark `v_i = b₁⁻ⁱ b₀⁻ⁱ b₋₁ b₀ⁱ⁻¹ b₁ⁱ⁺¹` under the `j`-th cyclic retraction
`π_j : b_m ↦ decagonRetract x y (j + m)`. -/
def retractMark {H : Type*} [Group H] (x y : H) (j i : Fin 5) : H :=
  let b4 := decagonRetract x y (j.1 + 4)
  let b0 := decagonRetract x y j.1
  let b1 := decagonRetract x y (j.1 + 1)
  b1 ^ (-(i.1 : ℤ)) * b0 ^ (-(i.1 : ℤ)) * b4 * b0 ^ ((i.1 : ℤ) - 1) * b1 ^ ((i.1 : ℤ) + 1)

/-- Forward pentagon `S₁ = v₀ v₁ v₂ v₃ v₄` evaluated under `π_j`. -/
def retractS1 {H : Type*} [Group H] (x y : H) (j : Fin 5) : H :=
  retractMark x y j 0 * retractMark x y j 1 * retractMark x y j 2 *
    retractMark x y j 3 * retractMark x y j 4

/-- Reverse pentagon `R₋₁ = v₄ v₃ v₂ v₁ v₀` evaluated under `π_j`. -/
def retractRm1 {H : Type*} [Group H] (x y : H) (j : Fin 5) : H :=
  retractMark x y j 4 * retractMark x y j 3 * retractMark x y j 2 *
    retractMark x y j 1 * retractMark x y j 0

private lemma retractMark_closed_forms {H : Type*} [Group H] (x y : H) (i : Fin 5) :
    retractMark x y 0 i = y ^ (-(i.1 : ℤ)) * x⁻¹ * y ^ ((i.1 : ℤ) + 1) ∧
    retractMark x y 1 i = x * (y ^ 2)⁻¹ ∧
    retractMark x y 2 i = x ^ (i.1 : ℤ) * y ^ 2 * x ^ (-((i.1 : ℤ) + 1)) ∧
    retractMark x y 3 i = x ^ (i.1 : ℤ) * y⁻¹ * x ^ (1 - (i.1 : ℤ)) ∧
    retractMark x y 4 i = 1 := by
  dsimp [retractMark, decagonRetract]
  refine ⟨by group, by group, by group, by group, by group⟩

/-- Exact closed-form evaluation of `(S₁, R₋₁)` across all five shifts `j = 0, 1, 2, 3, 4` in
any group `H` with `x⁵ = y⁵ = 1`: in particular `(π₂, π₃)(S₁) = (1, (y⁻¹ x²)⁵)` and
`(π₂, π₃)(R₋₁) = (x⁻¹ (y² x⁻²)⁵ x, 1)`. -/
theorem g4_retraction_s1_and_rm1_images {H : Type*} [Group H] (x y : H)
    (hx : x ^ 5 = 1) (hy : y ^ 5 = 1) :
    retractS1 x y 0 = 1 ∧
    retractRm1 x y 0 = (y * x⁻¹ * y) ^ 5 ∧
    retractS1 x y 1 = (x * (y ^ 2)⁻¹) ^ 5 ∧
    retractRm1 x y 1 = (x * (y ^ 2)⁻¹) ^ 5 ∧
    retractS1 x y 2 = 1 ∧
    retractRm1 x y 2 = x⁻¹ * (y ^ 2 * (x ^ 2)⁻¹) ^ 5 * x ∧
    retractS1 x y 3 = (y⁻¹ * x ^ 2) ^ 5 ∧
    retractRm1 x y 3 = 1 ∧
    retractS1 x y 4 = 1 ∧
    retractRm1 x y 4 = 1 := by
  have m0 := fun i ↦ (retractMark_closed_forms x y i).1
  have m1 := fun i ↦ (retractMark_closed_forms x y i).2.1
  have m2 := fun i ↦ (retractMark_closed_forms x y i).2.2.1
  have m3 := fun i ↦ (retractMark_closed_forms x y i).2.2.2.1
  have m4 := fun i ↦ (retractMark_closed_forms x y i).2.2.2.2
  have hxZ : x ^ (5 : ℤ) = 1 := by exact_mod_cast hx
  have hyZ : y ^ (5 : ℤ) = 1 := by exact_mod_cast hy
  have hx4 : x ^ (4 : ℤ) = x⁻¹ := by
    calc
      x ^ (4 : ℤ) = x ^ (5 : ℤ) * x⁻¹ := by group
      _ = x⁻¹ := by rw [hxZ, one_mul]
  have pow5 (u : H) : u ^ 5 = u * u * u * u * u := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [retractS1]
    rw [m0 0, m0 1, m0 2, m0 3, m0 4]
    norm_num
    calc
      _ = (x ^ 5)⁻¹ * y ^ (5 : ℤ) := by group
      _ = 1 := by rw [hx, hyZ]; simp
  · dsimp [retractRm1]
    rw [m0 4, m0 3, m0 2, m0 1, m0 0]
    norm_num
    calc
      _ = (y ^ (5 : ℤ))⁻¹ * (y * x⁻¹ * y) ^ 5 := by
          rw [pow5 (y * x⁻¹ * y)]; group; simp only [zpow_two, mul_assoc]
      _ = (y * x⁻¹ * y) ^ 5 := by rw [hyZ, inv_one, one_mul]
  · dsimp [retractS1]
    rw [m1 0, m1 1, m1 2, m1 3, m1 4, pow5 (x * (y ^ 2)⁻¹)]
  · dsimp [retractRm1]
    rw [m1 4, m1 3, m1 2, m1 1, m1 0, pow5 (x * (y ^ 2)⁻¹)]
  · dsimp [retractS1]
    rw [m2 0, m2 1, m2 2, m2 3, m2 4]
    norm_num
    calc
      _ = (y ^ 5) ^ 2 * (x ^ (5 : ℤ))⁻¹ := by group
      _ = 1 := by rw [hy, hxZ]; simp
  · dsimp [retractRm1]
    rw [m2 4, m2 3, m2 2, m2 1, m2 0]
    norm_num
    calc
      _ = x ^ (4 : ℤ) * (y ^ 2 * (x ^ 2)⁻¹) ^ 5 * x := by
          rw [pow5 (y ^ 2 * (x ^ 2)⁻¹)]; group
      _ = x⁻¹ * (y ^ 2 * (x ^ 2)⁻¹) ^ 5 * x := by rw [hx4]
  · dsimp [retractS1]
    rw [m3 0, m3 1, m3 2, m3 3, m3 4]
    norm_num
    calc
      _ = (y⁻¹ * x ^ 2) ^ 5 * (x ^ (5 : ℤ))⁻¹ := by
          rw [pow5 (y⁻¹ * x ^ 2)]; simp only [pow_two]; group; simp only [zpow_two, mul_assoc]
      _ = (y⁻¹ * x ^ 2) ^ 5 := by rw [hxZ, inv_one, mul_one]
  · dsimp [retractRm1]
    rw [m3 4, m3 3, m3 2, m3 1, m3 0]
    norm_num
    calc
      _ = x ^ (4 : ℤ) * (y ^ 5)⁻¹ * x := by group
      _ = 1 := by rw [hy, inv_one, mul_one, hx4, inv_mul_cancel]
  · dsimp [retractS1]
    rw [m4 0, m4 1, m4 2, m4 3, m4 4]; group
  · dsimp [retractRm1]
    rw [m4 4, m4 3, m4 2, m4 1, m4 0]; group

/-- The length-20 pentagon commutator `W₂₀ = [S₁, R₋₁]` vanishes across all five cyclic
retractions `j : Fin 5` in any group `H` with `x⁵ = y⁵ = 1` (and in particular under all five
retractions `π₀, …, π₄ : Y₄ → G₂`). -/
theorem g4_five_retractions_kill_pentagon_commutator {H : Type*} [Group H] (x y : H)
    (hx : x ^ 5 = 1) (hy : y ^ 5 = 1) (j : Fin 5) :
    retractS1 x y j * retractRm1 x y j * (retractS1 x y j)⁻¹ * (retractRm1 x y j)⁻¹ = 1 := by
  have him := g4_retraction_s1_and_rm1_images x y hx hy
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by revert j; decide
  rcases hj with rfl | rfl | rfl | rfl | rfl
  · rw [him.1]; group
  · rw [him.2.2.1, him.2.2.2.1]; group
  · rw [him.2.2.2.2.1]; group
  · rw [him.2.2.2.2.2.2.2.1]; group
  · rw [him.2.2.2.2.2.2.2.2.1]; group

/-! ## Section 4: `G₂` Degree-`≥ 4` Euler Bound, 42-Vertex Core `Γ_*`, and Potential Bound -/

/-- No trivalent interior vertex can exist in a suppressed `G₂` decagon diagram: in `ZMod 5`, no
three corner turns in `{+1, -1}` sum to `0`. -/
theorem g2_no_trivalent_vertex (t₁ t₂ t₃ : ZMod 5)
    (h1 : t₁ = 1 ∨ t₁ = -1) (h2 : t₂ = 1 ∨ t₂ = -1) (h3 : t₃ = 1 ∨ t₃ = -1) :
    t₁ + t₂ + t₃ ≠ 0 := by
  revert t₁ t₂ t₃
  decide

/-- Every remaining interior vertex `d ≥ 4` of a suppressed `G₂` diagram contributes nonnegative
excess `4 d - 10 ≥ 6 ≥ 0`. -/
theorem g2_interior_vertex_excess_nonneg (d : ℕ) (hd : 4 ≤ d) :
    (0 : ℤ) ≤ 4 * (d : ℤ) - 10 := by
  omega

/-- Capped boundary turn score `+1` (`k = 0`), `-3` (`k = 1`), `-7` (`k ≥ 2`) on a suppressed
`G₂` disk block. Notice `1 - 4 k ≤ g2BdyScore k` for every `k : ℕ`. -/
def g2BdyScore (k : ℕ) : ℤ :=
  if k = 0 then 1 else if k = 1 then -3 else -7

private lemma one_sub_four_le_g2BdyScore (k : ℕ) : 1 - 4 * (k : ℤ) ≤ g2BdyScore k := by
  unfold g2BdyScore
  split_ifs <;> omega

private lemma sum_four_deg_sub_ten_nonneg :
    ∀ l : List ℕ, (∀ d ∈ l, 4 ≤ d) → (0 : ℤ) ≤ 4 * (l.sum : ℤ) - 10 * (l.length : ℤ)
  | [], _ => by simp
  | d :: tl, h => by
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hd := g2_interior_vertex_excess_nonneg d (h d List.mem_cons_self)
    have htl := sum_four_deg_sub_ten_nonneg tl (fun u hu ↦ h u (List.mem_cons_of_mem _ hu))
    omega

private lemma sum_one_sub_four_eq :
    ∀ l : List ℕ, (l.map fun k : ℕ ↦ (1 : ℤ) - 4 * (k : ℤ)).sum =
      (l.length : ℤ) - 4 * (l.sum : ℤ)
  | [] => by simp
  | k :: tl => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, sum_one_sub_four_eq tl,
      Nat.cast_add, Nat.cast_one]
    ring

private lemma sum_one_sub_four_le_g2BdyScore :
    ∀ l : List ℕ, (l.map fun k : ℕ ↦ (1 : ℤ) - 4 * (k : ℤ)).sum ≤ (l.map g2BdyScore).sum
  | [] => by simp
  | k :: tl => by
    simp only [List.map_cons, List.sum_cons]
    have hk := one_sub_four_le_g2BdyScore k
    have htl := sum_one_sub_four_le_g2BdyScore tl
    omega

/-- Euler + face-perimeter + internal-handshaking bound for any suppressed `G₂` disk block
(where every internal arc has length `1` and every interior vertex has degree `≥ 4`):
`(B : ℤ) - 4 * ∑ k_b ≥ 10`, and hence `∑ g2BdyScore(k_b) ≥ 10`. -/
theorem g2_suppressed_block_score_ge_ten (intDegs bdyK : List ℕ) (F : ℤ) (I : ℕ)
    (heuler : F = 1 + (I : ℤ) - (intDegs.length : ℤ))
    (hperim : 10 * F = (bdyK.length : ℤ) + 2 * (I : ℤ))
    (hhand : (intDegs.sum : ℤ) + (bdyK.sum : ℤ) = 2 * (I : ℤ))
    (hint : ∀ d ∈ intDegs, 4 ≤ d) :
    10 ≤ (bdyK.length : ℤ) - 4 * (bdyK.sum : ℤ) ∧ 10 ≤ (bdyK.map g2BdyScore).sum := by
  have hex := sum_four_deg_sub_ten_nonneg intDegs hint
  have h10 : 10 ≤ (bdyK.length : ℤ) - 4 * (bdyK.sum : ℤ) := by omega
  have hle := sum_one_sub_four_le_g2BdyScore bdyK
  rw [sum_one_sub_four_eq] at hle
  exact ⟨h10, le_trans h10 hle⟩

/-- Omitting one attachment vertex `k_att : ℕ` (`1 - 4 k_att ≤ 1`) from a suppressed `G₂` end-block
leaves open boundary score `≥ 9`. -/
theorem g2_open_endblock_score_ge_nine (intDegs openBdy : List ℕ) (kAtt : ℕ) (F : ℤ) (I : ℕ)
    (heuler : F = 1 + (I : ℤ) - (intDegs.length : ℤ))
    (hperim : 10 * F = ((kAtt :: openBdy).length : ℤ) + 2 * (I : ℤ))
    (hhand : (intDegs.sum : ℤ) + ((kAtt :: openBdy).sum : ℤ) = 2 * (I : ℤ))
    (hint : ∀ d ∈ intDegs, 4 ≤ d) :
    9 ≤ (openBdy.map g2BdyScore).sum := by
  have h10 := (g2_suppressed_block_score_ge_ten intDegs (kAtt :: openBdy) F I
    heuler hperim hhand hint).1
  simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one] at h10
  have h9 : 9 ≤ (openBdy.length : ℤ) - 4 * (openBdy.sum : ℤ) := by omega
  have hle := sum_one_sub_four_le_g2BdyScore openBdy
  rw [sum_one_sub_four_eq] at hle
  exact le_trans h9 hle

/-- The six `x`-5-cycles of the 42-vertex locally convex `C'(1/10)` Stallings 2-complex `Γ_*`
for `⟨u₀, u₁, u₂⟩ ≤ G₂` (`0..17` active, `18..41` passive). -/
def gammaStarXCyc : Fin 6 → Fin 5 → Fin 42 :=
  ![![0, 1, 2, 3, 4],
    ![5, 10, 21, 22, 11],
    ![6, 8, 20, 9, 7],
    ![12, 33, 34, 35, 16],
    ![13, 17, 39, 40, 41],
    ![14, 27, 28, 29, 15]]

/-- The six `y`-5-cycles of the 42-vertex locally convex `C'(1/10)` Stallings 2-complex `Γ_*`. -/
def gammaStarYCyc : Fin 6 → Fin 5 → Fin 42 :=
  ![![0, 3, 1, 5, 2],
    ![4, 6, 18, 19, 7],
    ![8, 15, 30, 31, 32],
    ![9, 24, 25, 26, 14],
    ![10, 11, 12, 23, 13],
    ![16, 17, 36, 37, 38]]

/-- `C₅ * C₅` determinism and active-vertex partition of `Γ_*`: the `6` `x`-5-cycles are pairwise
disjoint, the `6` `y`-5-cycles are pairwise disjoint, every vertex in `Fin 42` lies in an `x`-cycle
or a `y`-cycle, and the vertices in both (`active`) are exactly `{v : Fin 42 | v.1 < 18}`. -/
theorem gammaStar_deterministic_and_active :
    (∀ c₁ p₁ c₂ p₂, gammaStarXCyc c₁ p₁ = gammaStarXCyc c₂ p₂ → c₁ = c₂ ∧ p₁ = p₂) ∧
    (∀ c₁ p₁ c₂ p₂, gammaStarYCyc c₁ p₁ = gammaStarYCyc c₂ p₂ → c₁ = c₂ ∧ p₁ = p₂) ∧
    (∀ v : Fin 42, (∃ c p, gammaStarXCyc c p = v) ∨ (∃ c p, gammaStarYCyc c p = v)) ∧
    (∀ v : Fin 42,
      ((∃ c p, gammaStarXCyc c p = v) ∧ (∃ c p, gammaStarYCyc c p = v)) ↔ v.1 < 18) := by
  decide

/-- Signed free words over `F₃ = ⟨a, b, c⟩` (`(i, true)` for generator `i`, `(i, false)` for its
inverse). -/
abbrev FreeWord3 := List (Fin 3 × Bool)

/-- Push one signed `F₃` generator onto the front of an already-reduced `FreeWord3`. -/
def freePush3 (l : Fin 3 × Bool) : FreeWord3 → FreeWord3
  | [] => [l]
  | h :: tl => if l.1 == h.1 && l.2 != h.2 then tl else l :: h :: tl

/-- Free reduction in `F₃`. -/
def freeRed3 : FreeWord3 → FreeWord3
  | [] => []
  | l :: tl => freePush3 l (freeRed3 tl)

/-- Formal inverse of a `FreeWord3`. -/
def freeInv3 (w : FreeWord3) : FreeWord3 :=
  w.reverse.map fun p ↦ (p.1, !p.2)

/-- Reduced product of two `FreeWord3`s in `F₃`. -/
def freeMul3 (u v : FreeWord3) : FreeWord3 :=
  freeRed3 (u ++ v)

/-- `F₃` vertex potentials on the `6` `x`-5-cycles of `Γ_*`. -/
def gammaStarPX : Fin 6 → Fin 5 → FreeWord3 :=
  ![![[], [], [], [], []],
    ![[], [(2, false), (1, false), (0, true), (1, true), (1, true), (2, true), (2, true)],
      [], [], []],
    ![[], [(2, false), (1, false), (0, false), (2, false), (1, false), (0, true), (1, true),
        (2, true), (1, false), (0, false)],
      [], [],
      [(0, true), (1, true), (2, false), (1, false), (0, false), (1, true), (2, true)]],
    ![[], [], [], [],
      [(2, false), (1, false), (1, false), (0, true), (1, true), (1, true), (2, true), (2, true)]],
    ![[], [], [], [], []],
    ![[], [], [], [], []]]

/-- `F₃` vertex potentials on the `6` `y`-5-cycles of `Γ_*`. -/
def gammaStarPY : Fin 6 → Fin 5 → FreeWord3 :=
  ![![[], [(0, true), (1, true), (2, true)], [(0, true)],
      [(0, true), (1, true), (2, true)], [(0, true), (1, true)]],
    ![[], [], [], [], []],
    ![[], [], [], [], []],
    ![[], [], [], [], []],
    ![[], [], [], [], []],
    ![[], [], [], [], []]]

private def findSlot (cyc : Fin 6 → Fin 5 → Fin 42) (v : Fin 42) : Option (Fin 6 × Fin 5) :=
  (List.finRange 6).findSome? fun c ↦
    (List.finRange 5).findSome? fun p ↦
      if cyc c p == v then some (c, p) else none

/-- One syllable transition `(isY, m)` (`x^m` if `isY = false`, `y^m` if `isY = true`) on `Γ_*`,
returning `(targetVertex, f3EdgeWeight)`. -/
def gammaStarStep (isY : Bool) (m : ZMod 5) (v : Fin 42) : Option (Fin 42 × FreeWord3) :=
  let cyc := cond isY gammaStarYCyc gammaStarXCyc
  let pot := cond isY gammaStarPY gammaStarPX
  match findSlot cyc v with
  | none => none
  | some (c, p) =>
    let p' : Fin 5 := ⟨(p.1 + m.val) % 5, Nat.mod_lt _ (by decide)⟩
    some (cyc c p', freeMul3 (freeInv3 (pot c p)) (pot c p'))

/-- Trace a sequence of `(isY, m)` syllable steps on `Γ_*`, accumulating its reduced `F₃` weight. -/
def gammaStarTrace (v : Fin 42) : List (Bool × ZMod 5) → Option (Fin 42 × FreeWord3)
  | [] => some (v, [])
  | (isY, m) :: tl =>
    match gammaStarStep isY m v with
    | none => none
    | some (v', w₁) =>
      match gammaStarTrace v' tl with
      | none => none
      | some (v'', w₂) => some (v'', freeMul3 w₁ w₂)

/-- Alternating decagon path of length `n` starting with syllable type `isY₀` and signs
`(sx, sy)` (`true ↦ +1`, `false ↦ -1` in `ZMod 5`). -/
def decagonAltSteps (isY₀ sx sy : Bool) : ℕ → List (Bool × ZMod 5)
  | 0 => []
  | k + 1 =>
    let s := cond isY₀ sy sx
    (isY₀, cond s (1 : ZMod 5) (-1 : ZMod 5)) :: decagonAltSteps (!isY₀) sx sy k

/-- Constant 5-step syllable walk `[(isY, ±1), ..., (isY, ±1)]` of length `5`. -/
def constSyllableSteps5 (isY s : Bool) : List (Bool × ZMod 5) :=
  List.replicate 5 (isY, cond s (1 : ZMod 5) (-1 : ZMod 5))

/-- Exact `F₃` consistency of `Γ_*`: `u₀ = y² x⁻¹`, `u₁ = x y² x⁻²`, and `u₂ = x² y² x⁻³` at
basepoint `0` trace the free basis `a, b, c` of `F₃`, while every `x`-5-cycle and `y`-5-cycle has
trivial `F₃` holonomy `[]`. -/
theorem gammaStar_f3_potentials_consistent :
    gammaStarTrace 0 [(true, 2), (false, -1)] = some (0, [(0, true)]) ∧
    gammaStarTrace 0 [(false, 1), (true, 2), (false, -2)] = some (0, [(1, true)]) ∧
    gammaStarTrace 0 [(false, 2), (true, 2), (false, -3)] = some (0, [(2, true)]) ∧
    (∀ (v : Fin 42) (isY s : Bool),
      (gammaStarStep isY (cond s (1 : ZMod 5) (-1 : ZMod 5)) v).isSome →
        gammaStarTrace v (constSyllableSteps5 isY s) = some (v, [])) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Local `C'(1/10)` convexity and decagon `F₃`-holonomy vanishing of `Γ_*`: across all `42`
vertices and all `8` oriented decagon starts `(isY₀, sx, sy)`, **every** 6-edge decagon walk in
`Γ_*` extends uniquely to a closed 10-edge decagon returning to `v₀` with trivial `F₃` holonomy
`[]` (`0` unclosed 6-edge decagon paths). -/
theorem gammaStar_all_six_edge_decagon_paths_closed :
    ∀ (v₀ : Fin 42) (isY₀ sx sy : Bool),
      (gammaStarTrace v₀ (decagonAltSteps isY₀ sx sy 6)).isSome →
        gammaStarTrace v₀ (decagonAltSteps isY₀ sx sy 10) = some (v₀, []) := by
  decide

/-- Boundary automaton state on `Γ_*` (`18 * 2 * 2 * 2 * 4 = 576` states) tracking active vertex
`v : Fin 18`, incoming syllable type `isY : Bool`, current boundary face signs `(fx, fy)`, and
consecutive `k_b = 0` (`+1`-score) run length `r : Fin 4` (`0, 1, 2, 3`). -/
structure G2CoreState where
  v : Fin 18
  isY : Bool
  fx : Bool
  fy : Bool
  r : Fin 4
  deriving DecidableEq

/-- Closed-form integer potential `pot(s) = s.r ∈ {0, 1, 2, 3}` on `G2CoreState`. -/
def g2CorePot (s : G2CoreState) : ℤ := s.r.1

/-- Valid open-boundary transition on `Γ_*` for a minimal-area suppressed `G₂` end-block (where no
boundary face shares `≥ 6` sides, i.e., `≤ 3` consecutive `+1` internal turns per boundary face):
each step advances along an actual active syllable edge of `Γ_*` alternating syllable type, and
either continues the current boundary face (`k_b = 0`, score `+1`, `src.r.1 < 3`,
`dst.r.1 = src.r.1 + 1`) or switches boundary face (`k_b = 1` score `-3` or `k_b ≥ 2` score `-7`,
resetting `dst.r = 0`). -/
def ValidG2CoreStep (src dst : G2CoreState) (w : ℤ) : Prop :=
  dst.isY = !src.isY ∧
  (∃ (m : ZMod 5) (fw : FreeWord3),
    m ≠ 0 ∧
    gammaStarStep dst.isY m ⟨src.v.1, by omega⟩ = some (⟨dst.v.1, by omega⟩, fw)) ∧
  ((w = 1 ∧ dst.fx = src.fx ∧ dst.fy = src.fy ∧ src.r.1 < 3 ∧ dst.r.1 = src.r.1 + 1) ∨
   (w = -3 ∧ dst.r.1 = 0) ∨
   (w = -7 ∧ dst.r.1 = 0))

theorem g2_core_step_potential_bound {src dst : G2CoreState} {w : ℤ}
    (hstep : ValidG2CoreStep src dst w) :
    g2CorePot src + w ≤ g2CorePot dst := by
  unfold g2CorePot
  rcases hstep.2.2 with ⟨rfl, -, -, -, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩
  · omega
  · omega
  · omega

/-- Inductive valid open boundary walk on `Γ_*`. -/
inductive ValidG2CoreWalk : G2CoreState → List (G2CoreState × ℤ) → G2CoreState → Prop
  | nil (s : G2CoreState) : ValidG2CoreWalk s [] s
  | cons {s mid t : G2CoreState} {w : ℤ} {rest : List (G2CoreState × ℤ)}
      (hstep : ValidG2CoreStep s mid w) (hrest : ValidG2CoreWalk mid rest t) :
      ValidG2CoreWalk s ((mid, w) :: rest) t

private lemma g2_core_walk_telescope {s t : G2CoreState} {steps : List (G2CoreState × ℤ)}
    (hw : ValidG2CoreWalk s steps t) :
    g2CorePot s + (steps.map Prod.snd).sum ≤ g2CorePot t := by
  induction hw with
  | nil s => simp
  | cons hstep _ ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := g2_core_step_potential_bound hstep
    omega

/-- Every valid open boundary walk on `Γ_*` has total turn score `≤ 3`. -/
theorem g2_core_walk_score_le_three {s t : G2CoreState} {steps : List (G2CoreState × ℤ)}
    (hw : ValidG2CoreWalk s steps t) :
    (steps.map Prod.snd).sum ≤ 3 := by
  have htel := g2_core_walk_telescope hw
  have hs : 0 ≤ g2CorePot s := Nat.cast_nonneg s.r.1
  have ht : g2CorePot t ≤ 3 := by
    unfold g2CorePot
    have hlt := t.r.2
    omega
  omega

/-- No suppressed `G₂` end-block can be bounded by a valid `Γ_*` open boundary walk (`9 ≤ 3`
contradiction). -/
theorem g2_core_no_endblock_walk
    (intDegs openBdy : List ℕ) (kAtt : ℕ) (F : ℤ) (I : ℕ)
    (heuler : F = 1 + (I : ℤ) - (intDegs.length : ℤ))
    (hperim : 10 * F = ((kAtt :: openBdy).length : ℤ) + 2 * (I : ℤ))
    (hhand : (intDegs.sum : ℤ) + ((kAtt :: openBdy).sum : ℤ) = 2 * (I : ℤ))
    (hint : ∀ d ∈ intDegs, 4 ≤ d)
    {s t : G2CoreState} {steps : List (G2CoreState × ℤ)}
    (hwalk : ValidG2CoreWalk s steps t)
    (hdom : (openBdy.map g2BdyScore).sum ≤ (steps.map Prod.snd).sum) :
    False := by
  have h9 := g2_open_endblock_score_ge_nine intDegs openBdy kAtt F I heuler hperim hhand hint
  have h3 := g2_core_walk_score_le_three hwalk
  omega

end BurnsideFrontier

section AxiomAudit
#print axioms BurnsideFrontier.burnside25Infinite_iff_not_finite
#print axioms BurnsideFrontier.burnside25_exponent_five
#print axioms BurnsideFrontier.burnside25_closure_ab
#print axioms BurnsideFrontier.burnside25Lift_a
#print axioms BurnsideFrontier.burnside25Lift_b
#print axioms BurnsideFrontier.burnside25_hom_ext
#print axioms BurnsideFrontier.burnside25_universal
#print axioms BurnsideFrontier.exponent_five_commute_adjacent_finite
#print axioms BurnsideFrontier.exponent_five_triple_finiteIndex
#print axioms BurnsideFrontier.exponent_five_adjacent_finite_iff
#print axioms BurnsideFrontier.burnside25_infinite_iff_b0_b1_infinite
#print axioms BurnsideFrontier.burnside25_infinite_iff_adjacent_pair_infinite
#print axioms BurnsideFrontier.finite_rightStabilizer_of_nonempty_finset
#print axioms BurnsideFrontier.burnside25_finite_of_four_cell_set_transport
#print axioms BurnsideFrontier.g4_retraction_kills_equal_step_four_letter
#print axioms BurnsideFrontier.g4_retraction_kills_opposite_step_four_letter
#print axioms BurnsideFrontier.g4_retraction_s1_and_rm1_images
#print axioms BurnsideFrontier.g4_five_retractions_kill_pentagon_commutator
#print axioms BurnsideFrontier.g2_no_trivalent_vertex
#print axioms BurnsideFrontier.g2_interior_vertex_excess_nonneg
#print axioms BurnsideFrontier.g2_suppressed_block_score_ge_ten
#print axioms BurnsideFrontier.g2_open_endblock_score_ge_nine
#print axioms BurnsideFrontier.gammaStar_deterministic_and_active
#print axioms BurnsideFrontier.gammaStar_f3_potentials_consistent
#print axioms BurnsideFrontier.gammaStar_all_six_edge_decagon_paths_closed
#print axioms BurnsideFrontier.g2_core_step_potential_bound
#print axioms BurnsideFrontier.g2_core_walk_score_le_three
#print axioms BurnsideFrontier.g2_core_no_endblock_walk
end AxiomAudit
