-- gemini-6135, #351
import Mathlib.Algebra.Group.Commutator
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import TwoCentralizationsAndShiftOrbits

/-!
Pure-Mathlib, Kostrikin-free Lean 4 formalization for `research/burnside-frontier` (#351, Refs
#255, #327, #337, #338, #341, #346, #348), importing **only** Mathlib and
`TwoCentralizationsAndShiftOrbits.lean` (`0` `sorry`, `0` `native_decide`, `0` warnings, standard
axioms only):

1. **Fixed Pentagon Collisions, `LawTuples.md` §1 `⟨h(x, y)⟩ = G`, and `CollisionAction.md` §1
   `(2) ↔ (3) ↔ (4)` (`modifiedPentagon_diff_eq`, `pentagonCell_shear_shift`,
   `defect_step_one_of_step_d`, `law_tuples_step_words_generate`, `collision_action_W_normal`,
   `collision_action_fixed_iff`):**
   - Formalizes the 5-cell `J_2` pentagon product `j2Pentagon x y`, single-cell modification
     `modifiedPentagon x y i v`, suffix-cancellation identity
     `(j2Pentagon x y)⁻¹ * modifiedPentagon x y i v = ([P_i, v])^{S_i}`, shear-shift rotation
     `pentagonCell (x * y ^ (3 * h.1)) y i = y ^ h.1 * pentagonCell x y (i + h) * (y ^ h.1)⁻¹`,
     and cyclic step-`d` to step-`1` defect reduction (`5 ∤ d` in exponent `5`).
   - Proves `LawTuples.md` §1's pure-exponent-`5` generation theorem (`A = ⟨h(x, y)⟩ = ⊤` across
     generating pairs with `x y x⁻¹ y⁻¹ = c`), normality of
     `W = {s ∈ C_G(γ_3(G)) : [[c, s], c] = 1}`, and the full 3-way equivalence `(2) ↔ (3) ↔ (4)`
     of `CollisionAction.md` §1.

2. **`SingleInput.md` §§1 & 3 — Sharpened 12-Base-Pair (and 18-Base-Pair) Finite-Class Descent &
   External-Input 4-Coordinate Refinement (`finite_normal_eq_commutator_top_eq_bot`,
   `single_input_twelve_bases_finite_class`, `single_input_eighteen_bases_finite_class`,
   `simple_coord_orbit_centralizer_trivial`, `single_input_external_coord_separation`,
   `single_input_at_most_three_simple_coords`):**
   - Sharpens `SingleInput.md` §1 from `18` base pairs to **`12` base pairs** (`twelveBasePairs`:
     `(a, b), (a⁻¹, b), (b, a)` plus only the `3 × 3` iterate chains on `(c, a), (c, b), (c, a * b)`,
     omitting `threeIterates a c` and `threeIterates b c` completely) with a complete
     **Kostrikin-free** pure-Mathlib proof (`single_input_twelve_bases_finite_class`, with
     `single_input_eighteen_bases_finite_class` as an immediate corollary): because
     `Cbar = ker(Λa : γ_3(Gbar) → WV)` already contains `⁅γ_3(Gbar), γ_3(Gbar)⁆`, `γ_3(Q)` is
     abelian in `Q = Gbar ⧸ Cbar`, which suffices for the Jacobi cancellation in `Q ⧸ γ_5(Q)`
     without needing `[c, γ_3(Q)] = 1`.
   - Proves `SingleInput.md` §3's external-input single-coordinate separation **without
     Traustason's theorem** (observing that `commPlus x y` central in `⟨x, y⟩` for all `x, y ∈ T`
     makes `T` `2`-Engel, so Levi's `two_engel_class_two_of_exp_five` forces class `≤ 2`,
     contradicting infinite simplicity of `T`), and deduces the `≤ 3`-simple-coordinate bound via
     4-step `Finset` image refinement on `Fin 5`.

See companion module `CellCosetsAndNormalizerGrowth.lean` for `CellCosets.md` §1 and
`ShiftGrowth.md` §§2–3.
-/

namespace BurnsideFrontier

open scoped commutatorElement

/-! ## Lower Central Series Terms `γ_n(G)` (1-indexed to match paper conventions) -/

/-- `1`-indexed lower central series `γ_n(G)` (`gammaTerm G 1 = ⊤`,
`gammaTerm G 2 = ⁅⊤, ⊤⁆`, `gammaTerm G 3 = ⁅⁅⊤, ⊤⁆, ⊤⁆`, `gammaTerm G 4 = ...`). -/
def gammaTerm (G : Type*) [Group G] : ℕ → Subgroup G
  | 0 => ⊤
  | 1 => ⊤
  | n + 2 => ⁅gammaTerm G (n + 1), (⊤ : Subgroup G)⁆

instance gammaTerm_normal (G : Type*) [Group G] : ∀ n : ℕ, (gammaTerm G n).Normal
  | 0 => inferInstanceAs (⊤ : Subgroup G).Normal
  | 1 => inferInstanceAs (⊤ : Subgroup G).Normal
  | n + 2 => by
    have _ : (gammaTerm G (n + 1)).Normal := gammaTerm_normal G (n + 1)
    dsimp [gammaTerm]
    infer_instance

lemma map_gammaTerm_surjective {G Q : Type*} [Group G] [Group Q]
    (π : G →* Q) (hsurj : Function.Surjective π) :
    ∀ n : ℕ, (gammaTerm G n).map π = gammaTerm Q n
  | 0 => by
    dsimp [gammaTerm]; rw [Subgroup.map_top]
    exact MonoidHom.range_eq_top.mpr hsurj
  | 1 => by
    dsimp [gammaTerm]; rw [Subgroup.map_top]
    exact MonoidHom.range_eq_top.mpr hsurj
  | n + 2 => by
    dsimp [gammaTerm]
    have htop : (⊤ : Subgroup G).map π = (⊤ : Subgroup Q) := by
      rw [Subgroup.map_top]
      exact MonoidHom.range_eq_top.mpr hsurj
    rw [Subgroup.map_commutator, map_gammaTerm_surjective π hsurj (n + 1), htop]

/-! ## Section 1: Pentagon Cell Algebra, `LawTuples` §1, and `CollisionAction` §1 -/

/-- Conjugator `g_i(x, y) = y^{-i} x y^{3i}` of cell `i` in `J_2(x, y)`. -/
def pentagonConj {G : Type*} [Group G] (x y : G) (i : Fin 5) : G :=
  (y ^ i.1)⁻¹ * x * y ^ (3 * i.1)

/-- Cell `P_i(x, y) = g_i (x y x⁻¹ y⁻¹) g_i⁻¹` of `J_2(x, y)`. -/
def pentagonCell {G : Type*} [Group G] (x y : G) (i : Fin 5) : G :=
  pentagonConj x y i * commPlus x y * (pentagonConj x y i)⁻¹

/-- Full `5`-cell pentagon product `J_2(x, y) = P_0 P_1 P_2 P_3 P_4`. -/
def j2Pentagon {G : Type*} [Group G] (x y : G) : G :=
  pentagonCell x y 0 * pentagonCell x y 1 * pentagonCell x y 2 *
    pentagonCell x y 3 * pentagonCell x y 4

/-- Suffix `S_i(x, y) = P_{i+1} ⋯ P_4` after position `i : Fin 5`. -/
def pentagonSuffix {G : Type*} [Group G] (x y : G) : Fin 5 → G
  | ⟨0, _⟩ =>
      pentagonCell x y 1 * pentagonCell x y 2 * pentagonCell x y 3 * pentagonCell x y 4
  | ⟨1, _⟩ => pentagonCell x y 2 * pentagonCell x y 3 * pentagonCell x y 4
  | ⟨2, _⟩ => pentagonCell x y 3 * pentagonCell x y 4
  | ⟨3, _⟩ => pentagonCell x y 4
  | ⟨4, _⟩ => 1

/-- Modified pentagon product `M_i(x, y, v)` replacing only `P_i` by `P_i^v = v⁻¹ P_i v`. -/
def modifiedPentagon {G : Type*} [Group G] (x y : G) (i : Fin 5) (v : G) : G :=
  match i with
  | ⟨0, _⟩ =>
      paperConj (pentagonCell x y 0) v * pentagonCell x y 1 * pentagonCell x y 2 *
        pentagonCell x y 3 * pentagonCell x y 4
  | ⟨1, _⟩ =>
      pentagonCell x y 0 * paperConj (pentagonCell x y 1) v * pentagonCell x y 2 *
        pentagonCell x y 3 * pentagonCell x y 4
  | ⟨2, _⟩ =>
      pentagonCell x y 0 * pentagonCell x y 1 * paperConj (pentagonCell x y 2) v *
        pentagonCell x y 3 * pentagonCell x y 4
  | ⟨3, _⟩ =>
      pentagonCell x y 0 * pentagonCell x y 1 * pentagonCell x y 2 *
        paperConj (pentagonCell x y 3) v * pentagonCell x y 4
  | ⟨4, _⟩ =>
      pentagonCell x y 0 * pentagonCell x y 1 * pentagonCell x y 2 *
        pentagonCell x y 3 * paperConj (pentagonCell x y 4) v

/-- Cyclic product `P_{k+1} P_{k+2} ⋯ P_{k+m}` along `P : Fin 5 → G`. -/
def cycleStepProd {G : Type*} [Group G] (P : Fin 5 → G) (k : Fin 5) : ℕ → G
  | 0 => 1
  | m + 1 => cycleStepProd P k m * P (k + ⟨(m + 1) % 5, Nat.mod_lt _ (by decide)⟩)

/-- Step generator word `h(x, y) = y² x⁻¹ y x` of `LawTuples.md` §1. -/
def lawTupleStepWord {G : Type*} [Group G] (x y : G) : G :=
  y ^ 2 * x⁻¹ * y * x

section PentagonAndCollisionAction

lemma paperComm_eq_one_iff_commute {G : Type*} [Group G] (x y : G) :
    paperComm x y = 1 ↔ Commute x y := by
  dsimp [paperComm, paperConj]
  rw [commute_iff_eq]
  constructor
  · intro h
    calc x * y = y * x * (x⁻¹ * (y⁻¹ * x * y)) := by group
      _ = y * x * 1 := by rw [h]
      _ = y * x := mul_one _
  · intro h
    calc x⁻¹ * (y⁻¹ * x * y) = x⁻¹ * (y⁻¹ * (x * y)) := by group
      _ = x⁻¹ * (y⁻¹ * (y * x)) := by rw [h]
      _ = 1 := by group

lemma paperComm_mem_gamma_succ {G : Type*} [Group G] {n : ℕ} {x : G}
    (hx : x ∈ gammaTerm G (n + 1)) (y : G) :
    paperComm x y ∈ gammaTerm G (n + 2) := by
  have heq : paperComm x y = (x⁻¹ * y⁻¹) * ⁅x, y⁆ * (x⁻¹ * y⁻¹)⁻¹ := by
    dsimp [paperComm, paperConj]; group
  rw [heq]
  have hmem : ⁅x, y⁆ ∈ gammaTerm G (n + 2) :=
    Subgroup.commutator_mem_commutator hx (Subgroup.mem_top y)
  exact (gammaTerm_normal G (n + 2)).conj_mem _ hmem (x⁻¹ * y⁻¹)

lemma commPlus_mem_gamma2 {G : Type*} [Group G] (a b : G) :
    commPlus a b ∈ gammaTerm G 2 :=
  Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)

lemma pow_mod_five_eq {G : Type*} [Group G] (g : G) (hg5 : g ^ 5 = 1) (n : ℕ) :
    g ^ n = g ^ (n % 5) := by
  have hdiv : n = n % 5 + 5 * (n / 5) := (Nat.mod_add_div n 5).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul, hg5, one_pow, mul_one]

/-- Subgroup `W = {s ∈ C_G(γ_3(G)) ∣ [[c, s], c] = 1}` of `CollisionAction.md` §1
for `c = commPlus a b`. -/
def collisionActionW {G : Type*} [Group G] (a b : G) : Subgroup G where
  carrier :=
    let c := commPlus a b
    {s : G | (∀ t ∈ gammaTerm G 3, Commute t s) ∧ paperComm (paperComm c s) c = 1}
  one_mem' := by
    refine ⟨fun t _ ↦ Commute.one_right t, ?_⟩
    dsimp [paperComm, paperConj]; group
  mul_mem' := by
    rintro s₁ s₂ ⟨hc₁, hw₁⟩ ⟨hc₂, hw₂⟩
    dsimp only at hc₁ hw₁ hc₂ hw₂ ⊢
    let c := commPlus a b
    refine ⟨fun t ht ↦ (hc₁ t ht).mul_right (hc₂ t ht), ?_⟩
    have hcs₁_γ3 : paperComm c s₁ ∈ gammaTerm G 3 :=
      paperComm_mem_gamma_succ (commPlus_mem_gamma2 a b) s₁
    have hcomm_s₂ : Commute (paperComm c s₁) s₂ := hc₂ _ hcs₁_γ3
    have hprod : paperComm c (s₁ * s₂) = paperComm c s₂ * paperComm c s₁ := by
      calc paperComm c (s₁ * s₂)
          = paperComm c s₂ * (s₂⁻¹ * paperComm c s₁ * s₂) := by
            dsimp [paperComm, paperConj]; group
        _ = paperComm c s₂ * paperComm c s₁ := by
            rw [show s₂⁻¹ * paperComm c s₁ * s₂ = s₂⁻¹ * (paperComm c s₁ * s₂) from by group,
              hcomm_s₂.eq]; group
    rw [paperComm_eq_one_iff_commute] at hw₁ hw₂ ⊢
    rw [hprod]
    exact hw₂.mul_left hw₁
  inv_mem' := by
    rintro s ⟨hc, hw⟩
    dsimp only at hc hw ⊢
    let c := commPlus a b
    have hcinv : ∀ t ∈ gammaTerm G 3, Commute t s⁻¹ := fun t ht ↦ (hc t ht).inv_right
    refine ⟨hcinv, ?_⟩
    have hcs_γ3 : paperComm c s ∈ gammaTerm G 3 :=
      paperComm_mem_gamma_succ (commPlus_mem_gamma2 a b) s
    have hcomm_sinv : Commute (paperComm c s) s⁻¹ := hcinv _ hcs_γ3
    have hprod : paperComm c s⁻¹ * paperComm c s = 1 := by
      calc paperComm c s⁻¹ * paperComm c s
          = paperComm c s⁻¹ * (s * paperComm c s * s⁻¹) := by
            have h1 : s * paperComm c s * s⁻¹ = paperComm c s := by
              calc s * paperComm c s * s⁻¹ = s * (paperComm c s * s⁻¹) := by group
                _ = s * (s⁻¹ * paperComm c s) := by rw [hcomm_sinv.eq]
                _ = paperComm c s := by group
            rw [h1]
        _ = paperComm c (s * s⁻¹) := by dsimp [paperComm, paperConj]; group
        _ = 1 := by rw [mul_inv_cancel]; dsimp [paperComm, paperConj]; group
    have hinv_eq : paperComm c s⁻¹ = (paperComm c s)⁻¹ := eq_inv_of_mul_eq_one_left hprod
    rw [paperComm_eq_one_iff_commute] at hw ⊢
    rw [hinv_eq]
    exact hw.inv_left

/-- **Pentagon Suffix Cancellation (`LawTuples.md` §1, `SingleInput.md` §1):** In any group `G`,
`(j2Pentagon x y)⁻¹ * modifiedPentagon x y i v = ([P_i(x, y), v])^{S_i(x, y)}`. -/
theorem modifiedPentagon_diff_eq {G : Type*} [Group G] (x y : G) (i : Fin 5) (v : G) :
    (j2Pentagon x y)⁻¹ * modifiedPentagon x y i v =
      paperConj (paperComm (pentagonCell x y i) v) (pentagonSuffix x y i) := by
  fin_cases i <;>
    (dsimp [j2Pentagon, modifiedPentagon, pentagonSuffix, paperConj, paperComm]; group)

/-- **Shear-Shift Cell Identity (`LawTuples.md` §1):** In any group `G` with `y ^ 5 = 1`,
replacing `x` by `x * y ^ (3 * h.1)` conjugates `pentagonCell x y (i + h)` by `y ^ h.1`. -/
theorem pentagonCell_shear_shift {G : Type*} [Group G] (x y : G) (hy5 : y ^ 5 = 1)
    (i h : Fin 5) :
    pentagonCell (x * y ^ (3 * h.1)) y i =
      y ^ h.1 * pentagonCell x y (i + h) * (y ^ h.1)⁻¹ := by
  have hcp : commPlus (x * y ^ (3 * h.1)) y = commPlus x y := by
    have hcomm : y ^ (3 * h.1) * y = y * y ^ (3 * h.1) := (Commute.pow_left rfl _).eq
    calc commPlus (x * y ^ (3 * h.1)) y
        = x * (y ^ (3 * h.1) * y) * (y ^ (3 * h.1))⁻¹ * x⁻¹ * y⁻¹ := by
          dsimp [commPlus]; group
      _ = x * (y * y ^ (3 * h.1)) * (y ^ (3 * h.1))⁻¹ * x⁻¹ * y⁻¹ := by rw [hcomm]
      _ = commPlus x y := by dsimp [commPlus]; group
  have hconj : pentagonConj (x * y ^ (3 * h.1)) y i =
      y ^ h.1 * pentagonConj x y (i + h) := by
    dsimp [pentagonConj]
    have h1 : y ^ ((i + h).1) = y ^ (i.1 + h.1) := by
      change y ^ ((i.1 + h.1) % 5) = y ^ (i.1 + h.1)
      exact (pow_mod_five_eq y hy5 (i.1 + h.1)).symm
    have h2 : y ^ (3 * (i + h).1) = y ^ (3 * h.1) * y ^ (3 * i.1) := by
      have hmod : (3 * (i + h).1) % 5 = (3 * h.1 + 3 * i.1) % 5 := by
        change (3 * ((i.1 + h.1) % 5)) % 5 = (3 * h.1 + 3 * i.1) % 5
        omega
      calc y ^ (3 * (i + h).1)
          = y ^ ((3 * (i + h).1) % 5) := pow_mod_five_eq y hy5 _
        _ = y ^ ((3 * h.1 + 3 * i.1) % 5) := by rw [hmod]
        _ = y ^ (3 * h.1 + 3 * i.1) := (pow_mod_five_eq y hy5 _).symm
        _ = y ^ (3 * h.1) * y ^ (3 * i.1) := pow_add y _ _
    rw [h1, h2, pow_add]
    group
  dsimp [pentagonCell]
  rw [hcp, hconj]
  group

lemma paperConj_mul {G : Type*} [Group G] (x a b : G) :
    paperConj (paperConj x a) b = paperConj x (a * b) := by
  dsimp [paperConj]; group

lemma cycleStepProd_add {G : Type*} [Group G] (P : Fin 5 → G) (k : Fin 5) (m n : ℕ) :
    cycleStepProd P k (m + n) =
      cycleStepProd P k m *
        cycleStepProd P (k + ⟨m % 5, Nat.mod_lt _ (by decide)⟩) n := by
  induction n with
  | zero =>
    rw [Nat.add_zero]
    dsimp [cycleStepProd]
    rw [mul_one]
  | succ n ih =>
    rw [Nat.add_succ]
    dsimp [cycleStepProd]
    rw [ih, mul_assoc]
    apply congrArg
    apply congrArg
    apply congrArg P
    apply Fin.ext
    change (k.1 + (m + (n + 1)) % 5) % 5 = ((k.1 + m % 5) % 5 + (n + 1) % 5) % 5
    omega

/-- **Step-`d` to Step-`1` Defect Reduction (`LawTuples.md` §1 eqs. (1)–(2),
`CollisionAction.md` §1 eq. (1)):** In any group `G` of exponent dividing `5`, if `P : Fin 5 → G`,
`v : G`, and `d : Fin 5` (`d ≠ 0`) satisfy `[P_{k+d}, v] = [P_k, v]^{P_{k+1} ⋯ P_{k+d}}` for all
`k : Fin 5`, then `[P_{k+1}, v] = [P_k, v]^{P_{k+1}}` and `[P_k, v] = ([P_{k+1}⁻¹, v])⁻¹` for all
`k : Fin 5`. -/
theorem defect_step_one_of_step_d {G : Type*} [Group G] (h5 : IsExponentFive G)
    (P : Fin 5 → G) (v : G) (d : Fin 5) (hd : d ≠ 0)
    (hstep : ∀ k : Fin 5,
      paperComm (P (k + d)) v = paperConj (paperComm (P k) v) (cycleStepProd P k d.1)) :
    ∀ k : Fin 5,
      paperComm (P (k + 1)) v = paperConj (paperComm (P k) v) (P (k + 1)) ∧
        paperComm (P k) v = (paperComm (P (k + 1))⁻¹ v)⁻¹ := by
  have hiter : ∀ (r : ℕ) (k : Fin 5),
      paperComm (P (k + ⟨(r * d.1) % 5, Nat.mod_lt _ (by decide)⟩)) v =
        paperConj (paperComm (P k) v) (cycleStepProd P k (r * d.1)) := by
    intro r
    induction r with
    | zero =>
      intro k
      have hk0 : k + ⟨0, by decide⟩ = k := by
        apply Fin.ext; change (k.1 + 0) % 5 = k.1; have := k.2; omega
      simp only [Nat.zero_mul, Nat.zero_mod, hk0]
      dsimp [cycleStepProd, paperConj]; group
    | succ r ih =>
      intro k
      have hidx :
          k + ⟨((r + 1) * d.1) % 5, Nat.mod_lt _ (by decide)⟩ =
            (k + ⟨(r * d.1) % 5, Nat.mod_lt _ (by decide)⟩) + d := by
        apply Fin.ext
        change (k.1 + ((r + 1) * d.1) % 5) % 5 = ((k.1 + (r * d.1) % 5) % 5 + d.1) % 5
        rw [Nat.succ_mul]
        omega
      have hmul : (r + 1) * d.1 = r * d.1 + d.1 := Nat.succ_mul r d.1
      rw [hidx, hstep, ih k, paperConj_mul, hmul, ← cycleStepProd_add]
  have hcycle5 : ∀ (q : ℕ) (k : Fin 5),
      cycleStepProd P k (5 * q) = (cycleStepProd P k 5) ^ q := by
    intro q
    induction q with
    | zero => intro k; simp [cycleStepProd]
    | succ q ih =>
      intro k
      rw [Nat.mul_succ, cycleStepProd_add, ih k, pow_succ]
      have hk0 : k + ⟨(5 * q) % 5, Nat.mod_lt _ (by decide)⟩ = k := by
        apply Fin.ext; change (k.1 + (5 * q) % 5) % 5 = k.1; have := k.2; omega
      rw [hk0]
  have hinv_d : ∃ s q : ℕ, 0 < s ∧ s * d.1 = 5 * q + 1 := by
    fin_cases d
    · exact (hd rfl).elim
    · exact ⟨1, 0, by decide, by decide⟩
    · exact ⟨3, 1, by decide, by decide⟩
    · exact ⟨2, 1, by decide, by decide⟩
    · exact ⟨4, 3, by decide, by decide⟩
  obtain ⟨s, q, _, hsq⟩ := hinv_d
  intro k
  let C := cycleStepProd P k 5
  have hcomm_Cd : Commute (paperComm (P k) v) (C ^ d.1) := by
    have h5d := hiter 5 k
    have hk0 : k + ⟨(5 * d.1) % 5, Nat.mod_lt _ (by decide)⟩ = k := by
      apply Fin.ext; change (k.1 + (5 * d.1) % 5) % 5 = k.1; have := k.2; omega
    rw [hk0, hcycle5 d.1 k] at h5d
    rw [commute_iff_eq]
    calc paperComm (P k) v * C ^ d.1
        = C ^ d.1 * paperConj (paperComm (P k) v) (C ^ d.1) := by dsimp [paperConj]; group
      _ = C ^ d.1 * paperComm (P k) v := by rw [← h5d]
  have hcomm_C : Commute (paperComm (P k) v) C := by
    have hpow := hcomm_Cd.pow_right s
    rw [← pow_mul, Nat.mul_comm d.1 s, hsq, pow_add, pow_mul, h5 C, one_pow, pow_one, one_mul]
      at hpow
    exact hpow
  have hs := hiter s k
  have hks1 : k + ⟨(s * d.1) % 5, Nat.mod_lt _ (by decide)⟩ = k + 1 := by
    apply Fin.ext
    change (k.1 + (s * d.1) % 5) % 5 = (k.1 + 1) % 5
    rw [hsq]; omega
  have hprod_sq : cycleStepProd P k (s * d.1) = C ^ q * P (k + 1) := by
    rw [hsq, cycleStepProd_add, hcycle5 q k]
    have hk0 : k + ⟨(5 * q) % 5, Nat.mod_lt _ (by decide)⟩ = k := by
      apply Fin.ext; change (k.1 + (5 * q) % 5) % 5 = k.1; have := k.2; omega
    have hc1 : cycleStepProd P k 1 = P (k + 1) := by
      dsimp [cycleStepProd]; rw [one_mul]
    rw [hk0, hc1]
  rw [hks1, hprod_sq, ← paperConj_mul] at hs
  have hCq_fix : paperConj (paperComm (P k) v) (C ^ q) = paperComm (P k) v := by
    have hc := (hcomm_C.pow_right q).eq
    calc (C ^ q)⁻¹ * paperComm (P k) v * C ^ q
        = (C ^ q)⁻¹ * (paperComm (P k) v * C ^ q) := by group
      _ = (C ^ q)⁻¹ * (C ^ q * paperComm (P k) v) := by rw [hc]
      _ = paperComm (P k) v := by group
  rw [hCq_fix] at hs
  refine ⟨hs, ?_⟩
  have hinv_id :
      (paperComm (P (k + 1))⁻¹ v)⁻¹ = P (k + 1) * paperComm (P (k + 1)) v * (P (k + 1))⁻¹ := by
    dsimp [paperComm, paperConj]; group
  rw [hinv_id, hs]
  dsimp [paperConj]; group

/-- **Pure-Exponent-`5` Step-Word Generation (`LawTuples.md` §1):** In any group `G` of exponent
dividing `5` generated by `a, b : G`, every subgroup `A ≤ G` containing `h(x, y) = y² x⁻¹ y x` for
all generating pairs `(x, y)` of `G` with `x y x⁻¹ y⁻¹ = a b a⁻¹ b⁻¹` equals `⊤`. -/
theorem law_tuples_step_words_generate {G : Type*} [Group G] (h5 : IsExponentFive G)
    (a b : G) (hgen : Subgroup.closure ({a, b} : Set G) = ⊤) (A : Subgroup G)
    (hA : ∀ x y : G, Subgroup.closure ({x, y} : Set G) = ⊤ →
      commPlus x y = commPlus a b → lawTupleStepWord x y ∈ A) :
    A = ⊤ := by
  let c := commPlus a b
  have hshear_gen : ∀ (u v z : G), z ∈ Subgroup.closure ({v} : Set G) →
      Subgroup.closure ({u * z, v} : Set G) = Subgroup.closure ({u, v} : Set G) := by
    intro u v z hz
    apply le_antisymm
    · rw [Subgroup.closure_le]
      let L := Subgroup.closure ({u, v} : Set G)
      have huL : u ∈ L := Subgroup.subset_closure (by simp)
      have hzL : z ∈ L :=
        Subgroup.closure_mono (Set.singleton_subset_iff.mpr (by simp)) hz
      exact Set.pair_subset_iff.mpr ⟨L.mul_mem huL hzL, Subgroup.subset_closure (by simp)⟩
    · rw [Subgroup.closure_le]
      let L := Subgroup.closure ({u * z, v} : Set G)
      have huzL : u * z ∈ L := Subgroup.subset_closure (by simp)
      have hzL : z ∈ L :=
        Subgroup.closure_mono (Set.singleton_subset_iff.mpr (by simp)) hz
      have huL : u ∈ L := by simpa using L.mul_mem huzL (L.inv_mem hzL)
      exact Set.pair_subset_iff.mpr ⟨huL, Subgroup.subset_closure (by simp)⟩
  have hshear_cp : ∀ (u v z : G), Commute z v → commPlus (u * z) v = commPlus u v := by
    intro u v z hzv
    calc commPlus (u * z) v = u * (z * v) * z⁻¹ * u⁻¹ * v⁻¹ := by dsimp [commPlus]; group
      _ = u * (v * z) * z⁻¹ * u⁻¹ * v⁻¹ := by rw [hzv.eq]
      _ = commPlus u v := by dsimp [commPlus]; group
  have hrot_gen : ∀ u v : G,
      Subgroup.closure ({u * v * u⁻¹, u⁻¹} : Set G) = Subgroup.closure ({u, v} : Set G) := by
    intro u v
    apply le_antisymm
    · rw [Subgroup.closure_le]
      let L := Subgroup.closure ({u, v} : Set G)
      have huL : u ∈ L := Subgroup.subset_closure (by simp)
      have hvL : v ∈ L := Subgroup.subset_closure (by simp)
      exact Set.pair_subset_iff.mpr
        ⟨L.mul_mem (L.mul_mem huL hvL) (L.inv_mem huL), L.inv_mem huL⟩
    · rw [Subgroup.closure_le]
      let L := Subgroup.closure ({u * v * u⁻¹, u⁻¹} : Set G)
      have heL : u * v * u⁻¹ ∈ L := Subgroup.subset_closure (by simp)
      have huiL : u⁻¹ ∈ L := Subgroup.subset_closure (by simp)
      have huL : u ∈ L := by simpa using L.inv_mem huiL
      have hvL : v ∈ L := by
        have h1 : u⁻¹ * (u * v * u⁻¹) * u = v := by group
        rw [← h1]
        exact L.mul_mem (L.mul_mem huiL heL) huL
      exact Set.pair_subset_iff.mpr ⟨huL, hvL⟩
  have hrot_cp : ∀ u v : G, commPlus (u * v * u⁻¹) u⁻¹ = commPlus u v := by
    intro u v; dsimp [commPlus]; group
  have hpow4 : ∀ g : G, g ^ 4 = g⁻¹ := by
    intro g
    apply mul_left_cancel (a := g)
    rw [← pow_succ', h5 g, mul_inv_cancel]
  have hpow3 : ∀ g : G, g ^ 3 = (g ^ 2)⁻¹ := by
    intro g
    apply mul_left_cancel (a := g ^ 2)
    rw [← pow_add, show 2 + 3 = 5 from rfl, h5 g, mul_inv_cancel]
  have hsq_mem : ∀ u v : G, Subgroup.closure ({u, v} : Set G) = ⊤ →
      commPlus u v = c → v ^ 2 * u ^ 2 ∈ A := by
    intro u v huv hcp
    let z₁ := (v ^ 2)⁻¹
    have hz₁_cl : z₁ ∈ Subgroup.closure ({v} : Set G) :=
      Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.subset_closure rfl) 2)
    have hfirst_mem : lawTupleStepWord (u * z₁) v ∈ A :=
      hA (u * z₁) v ((hshear_gen u v z₁ hz₁_cl).trans huv)
        ((hshear_cp u v z₁ (Commute.pow_left rfl 2).inv_left).trans hcp)
    let e := u * v * u⁻¹
    have he_gen : Subgroup.closure ({e, u⁻¹} : Set G) = ⊤ := (hrot_gen u v).trans huv
    have he_cp : commPlus e u⁻¹ = c := (hrot_cp u v).trans hcp
    have hsecond_mem : lawTupleStepWord (e * u⁻¹) u⁻¹ ∈ A :=
      hA (e * u⁻¹) u⁻¹
        ((hshear_gen e u⁻¹ u⁻¹ (Subgroup.subset_closure rfl)).trans he_gen)
        ((hshear_cp e u⁻¹ u⁻¹ (Commute.refl u⁻¹)).trans he_cp)
    have hratio : (lawTupleStepWord (u * z₁) v)⁻¹ * lawTupleStepWord (e * u⁻¹) u⁻¹ =
        v ^ 2 * u ^ 2 := by
      have hf : lawTupleStepWord (u * z₁) v = v⁻¹ * u⁻¹ * v * u * (v ^ 2)⁻¹ := by
        calc lawTupleStepWord (u * z₁) v
            = v ^ 4 * u⁻¹ * v * u * (v ^ 2)⁻¹ := by
              dsimp [lawTupleStepWord, z₁]; group
          _ = v⁻¹ * u⁻¹ * v * u * (v ^ 2)⁻¹ := by rw [hpow4 v]
      have hs : lawTupleStepWord (e * u⁻¹) u⁻¹ = v⁻¹ * u⁻¹ * v * (u ^ 2)⁻¹ := by
        dsimp [lawTupleStepWord, e]; group
      rw [hf, hs]
      calc (v⁻¹ * u⁻¹ * v * u * (v ^ 2)⁻¹)⁻¹ * (v⁻¹ * u⁻¹ * v * (u ^ 2)⁻¹)
          = v ^ 2 * (u ^ 3)⁻¹ := by group
        _ = v ^ 2 * u ^ 2 := by rw [hpow3 u, inv_inv]
    rw [← hratio]
    exact A.mul_mem (A.inv_mem hfirst_mem) hsecond_mem
  have hbase : b ^ 2 * a ^ 2 ∈ A := hsq_mem a b hgen rfl
  let a' := a * (b ^ 2)⁻¹
  have ha'_gen : Subgroup.closure ({a', b} : Set G) = ⊤ :=
    (hshear_gen a b (b ^ 2)⁻¹
      (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.subset_closure rfl) 2))).trans hgen
  have ha'_cp : commPlus a' b = c :=
    hshear_cp a b (b ^ 2)⁻¹ (Commute.pow_left rfl 2).inv_left
  have hchanged : b ^ 2 * a' ^ 2 ∈ A := hsq_mem a' b ha'_gen ha'_cp
  let q := a⁻¹ * b * a
  have hbq2 : b ^ 2 * q ^ 2 ∈ A := by
    have heq : (b ^ 2 * a' ^ 2)⁻¹ * (b ^ 2 * a ^ 2) = b ^ 2 * q ^ 2 := by
      calc (b ^ 2 * a' ^ 2)⁻¹ * (b ^ 2 * a ^ 2)
          = (a' * a')⁻¹ * a ^ 2 := by rw [pow_two a']; group
        _ = b ^ 2 * a⁻¹ * (b ^ 2) * a := by dsimp [a']; group
        _ = b ^ 2 * a⁻¹ * (b * b) * a := by rw [pow_two b]
        _ = b ^ 2 * (q * q) := by dsimp [q]; group
        _ = b ^ 2 * q ^ 2 := by rw [← pow_two q]
    rw [← heq]
    exact A.mul_mem (A.inv_mem hchanged) hbase
  have hh0 : lawTupleStepWord a b ∈ A := hA a b hgen rfl
  have hq_mem : q ∈ A := by
    have heq : (lawTupleStepWord a b)⁻¹ * (b ^ 2 * q ^ 2) = q := by
      rw [pow_two q]; dsimp [lawTupleStepWord, q]; group
    rw [← heq]
    exact A.mul_mem (A.inv_mem hh0) hbq2
  have hb2_mem : b ^ 2 ∈ A := by
    have heq : lawTupleStepWord a b * q⁻¹ = b ^ 2 := by
      dsimp [lawTupleStepWord, q]; group
    rw [← heq]
    exact A.mul_mem hh0 (A.inv_mem hq_mem)
  have hcube : ∀ g : G, g ^ 2 ∈ A → g ∈ A := by
    intro g hg2
    have hg6 : (g ^ 2) ^ 3 ∈ A := A.pow_mem hg2 3
    have heq : (g ^ 2) ^ 3 = g := by
      rw [← pow_mul, show 2 * 3 = 5 + 1 from rfl, pow_add, h5 g, pow_one, one_mul]
    rwa [heq] at hg6
  have hb_mem : b ∈ A := hcube b hb2_mem
  have ha2_mem : a ^ 2 ∈ A := by
    have heq : (b ^ 2)⁻¹ * (b ^ 2 * a ^ 2) = a ^ 2 := by group
    rw [← heq]
    exact A.mul_mem (A.inv_mem hb2_mem) hbase
  have ha_mem : a ∈ A := hcube a ha2_mem
  rw [eq_top_iff, ← hgen, Subgroup.closure_le]
  exact Set.pair_subset_iff.mpr ⟨ha_mem, hb_mem⟩

/-- **Normality of `W = {s ∈ C_G(γ_3(G)) ∣ [[c, s], c] = 1}` (`CollisionAction.md` §1):**
For any `a, b : G` (`c = commPlus a b`), `collisionActionW a b` is a normal subgroup of `G`. -/
theorem collision_action_W_normal {G : Type*} [Group G] (a b : G) :
    (collisionActionW a b).Normal := by
  let c := commPlus a b
  have hc_γ2 : c ∈ gammaTerm G 2 := commPlus_mem_gamma2 a b
  have hcent_conj : ∀ {s : G}, (∀ t ∈ gammaTerm G 3, Commute t s) →
      ∀ (g : G) (t : G), t ∈ gammaTerm G 3 → Commute t (g * s * g⁻¹) := by
    intro s hs g t ht
    have hgt : g⁻¹ * t * g ∈ gammaTerm G 3 := by
      have h1 := (gammaTerm_normal G 3).conj_mem t ht g⁻¹
      simpa using h1
    have hc0 := (hs _ hgt).eq
    rw [commute_iff_eq]
    calc t * (g * s * g⁻¹) = g * ((g⁻¹ * t * g) * s) * g⁻¹ := by group
      _ = g * (s * (g⁻¹ * t * g)) * g⁻¹ := by rw [hc0]
      _ = g * s * g⁻¹ * t := by group
  refine ⟨fun s hs g ↦ ?_⟩
  rcases hs with ⟨hcs, hws⟩
  dsimp only [collisionActionW] at hcs hws ⊢
  refine ⟨hcent_conj hcs g, ?_⟩
  rw [paperComm_eq_one_iff_commute] at hws ⊢
  let z := paperComm c g
  have hz_γ3 : z ∈ gammaTerm G 3 := paperComm_mem_gamma_succ hc_γ2 g
  have hcs_γ3_cent : ∀ t ∈ gammaTerm G 3, Commute t (paperComm c s) := by
    intro t ht
    have hsinv : ∀ w ∈ gammaTerm G 3, Commute w s⁻¹ := fun w hw ↦ (hcs w hw).inv_right
    have hc1 : Commute t (c⁻¹ * s⁻¹ * c) := by
      simpa using hcent_conj hsinv c⁻¹ t ht
    have heq : paperComm c s = (c⁻¹ * s⁻¹ * c) * s := by dsimp [paperComm, paperConj]; group
    rw [heq]
    exact hc1.mul_right (hcs t ht)
  have hzs : Commute z s := hcs z hz_γ3
  have hz_cs : Commute z (paperComm c s) := hcs_γ3_cent z hz_γ3
  have hc'_eq : g⁻¹ * c * g = c * z := by dsimp [z, paperComm, paperConj]; group
  have hcomm_c' : paperComm (g⁻¹ * c * g) s = paperComm c s := by
    rw [hc'_eq]
    calc paperComm (c * z) s
        = z⁻¹ * c⁻¹ * s⁻¹ * c * (z * s) := by dsimp [paperComm, paperConj]; group
      _ = z⁻¹ * c⁻¹ * s⁻¹ * c * (s * z) := by rw [hzs.eq]
      _ = z⁻¹ * (paperComm c s * z) := by dsimp [paperComm, paperConj]; group
      _ = z⁻¹ * (z * paperComm c s) := by rw [hz_cs.symm.eq]
      _ = paperComm c s := by group
  have hcomm_in : Commute (paperComm (g⁻¹ * c * g) s) (g⁻¹ * c * g) := by
    rw [hcomm_c', hc'_eq]
    exact hws.mul_right hz_cs.symm
  have hconj_comm : g * paperComm (g⁻¹ * c * g) s * g⁻¹ = paperComm c (g * s * g⁻¹) := by
    dsimp [paperComm, paperConj]; group
  rw [← hconj_comm, commute_iff_eq]
  calc g * paperComm (g⁻¹ * c * g) s * g⁻¹ * c
      = g * (paperComm (g⁻¹ * c * g) s * (g⁻¹ * c * g)) * g⁻¹ := by group
    _ = g * ((g⁻¹ * c * g) * paperComm (g⁻¹ * c * g) s) * g⁻¹ := by rw [hcomm_in.eq]
    _ = c * (g * paperComm (g⁻¹ * c * g) s * g⁻¹) := by group

lemma comm_center_implies_gamma3_bot {Q : Type*} [Group Q] (a b : Q)
    (hgen : Subgroup.closure ({a, b} : Set Q) = ⊤)
    (hc_cent : ∀ q : Q, Commute (commPlus a b) q) :
    gammaTerm Q 3 = ⊥ := by
  let Z : Subgroup Q := Subgroup.center Q
  have hcZ : commPlus a b ∈ Z := Subgroup.mem_center_iff.mpr fun q ↦ (hc_cent q).symm.eq
  let πZ : Q →* Q ⧸ Z := QuotientGroup.mk' Z
  have hab_comm : Commute (πZ a) (πZ b) := by
    have h1 : πZ (commPlus a b) = 1 := (QuotientGroup.eq_one_iff _).mpr hcZ
    dsimp [commPlus] at h1
    simp only [map_mul, map_inv] at h1
    rw [commute_iff_eq]
    calc πZ a * πZ b = πZ a * πZ b * ((πZ a)⁻¹ * (πZ b)⁻¹ * (πZ b * πZ a)) := by group
      _ = (πZ a * πZ b * (πZ a)⁻¹ * (πZ b)⁻¹) * (πZ b * πZ a) := by group
      _ = πZ b * πZ a := by rw [h1, one_mul]
  have hQ_abel : ∀ u v : Q ⧸ Z, Commute u v := by
    have htopZ : Subgroup.closure ({πZ a, πZ b} : Set (Q ⧸ Z)) = ⊤ := by
      rw [← Set.image_pair, ← MonoidHom.map_closure, hgen, Subgroup.map_top]
      exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective Z)
    intro u v
    have hu : u ∈ Subgroup.closure ({πZ a, πZ b} : Set (Q ⧸ Z)) := by rw [htopZ]; trivial
    have hv : v ∈ Subgroup.closure ({πZ a, πZ b} : Set (Q ⧸ Z)) := by rw [htopZ]; trivial
    refine Subgroup.closure_induction
      (fun x hx ↦ by
        rcases Set.mem_insert_iff.mp hx with rfl | hx'
        · refine Subgroup.closure_induction
            (fun y hy ↦ by
              rcases Set.mem_insert_iff.mp hy with rfl | hy'
              · exact Commute.refl _
              · obtain rfl := Set.mem_singleton_iff.mp hy'
                exact hab_comm)
            (Commute.one_right _)
            (fun _ _ _ _ ih1 ih2 ↦ ih1.mul_right ih2)
            (fun _ _ ih ↦ ih.inv_right) hv
        · obtain rfl := Set.mem_singleton_iff.mp hx'
          refine Subgroup.closure_induction
            (fun y hy ↦ by
              rcases Set.mem_insert_iff.mp hy with rfl | hy'
              · exact hab_comm.symm
              · obtain rfl := Set.mem_singleton_iff.mp hy'
                exact Commute.refl _)
            (Commute.one_right _)
            (fun _ _ _ _ ih1 ih2 ↦ ih1.mul_right ih2)
            (fun _ _ ih ↦ ih.inv_right) hv)
      (Commute.one_left v)
      (fun _ _ _ _ ih1 ih2 ↦ ih1.mul_left ih2)
      (fun _ _ ih ↦ ih.inv_left) hu
  have hγ2_le_Z : gammaTerm Q 2 ≤ Z := by
    dsimp [gammaTerm]
    rw [Subgroup.commutator_le]
    intro x _ y _
    rw [← QuotientGroup.eq_one_iff]
    change πZ (x * y * x⁻¹ * y⁻¹) = 1
    simp only [map_mul, map_inv, (hQ_abel (πZ x) (πZ y)).eq]
    group
  rw [eq_bot_iff]
  dsimp [gammaTerm]
  rw [Subgroup.commutator_le]
  intro z hz q _
  have hzZ := Subgroup.mem_center_iff.mp (hγ2_le_Z hz) q
  rw [Subgroup.mem_bot]
  change z * q * z⁻¹ * q⁻¹ = 1
  calc z * q * z⁻¹ * q⁻¹ = (q * z) * z⁻¹ * q⁻¹ := by rw [← hzZ]
    _ = 1 := by group

lemma commPlus_mod_gamma3_pow {G : Type*} [Group G] (h5 : IsExponentFive G)
    (a b : G) (hgen : Subgroup.closure ({a, b} : Set G) = ⊤) (x y : G) :
    ∃ r : ℕ, ∃ t ∈ gammaTerm G 3, commPlus x y = (commPlus a b) ^ r * t := by
  let Γ₃ := gammaTerm G 3
  let π : G →* G ⧸ Γ₃ := QuotientGroup.mk' Γ₃
  let aQ := π a
  let bQ := π b
  let cQ := commPlus aQ bQ
  have hcQ_cent : ∀ q : G ⧸ Γ₃, Commute cQ q := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Γ₃ q
    have hmem : ⁅commPlus a b, g⁆ ∈ Γ₃ :=
      Subgroup.commutator_mem_commutator (commPlus_mem_gamma2 a b) (Subgroup.mem_top g)
    have h1 : π ⁅commPlus a b, g⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hmem
    change π (commPlus a b * g * (commPlus a b)⁻¹ * g⁻¹) = 1 at h1
    have hmap : π (commPlus a b) = cQ := by dsimp [cQ, commPlus, aQ, bQ]; simp
    simp only [map_mul, map_inv, hmap] at h1
    rw [commute_iff_eq]
    calc cQ * π g = (cQ * π g * cQ⁻¹ * (π g)⁻¹) * (π g * cQ) := by group
      _ = π g * cQ := by rw [h1, one_mul]
  have h5Q : ∀ q : G ⧸ Γ₃, q ^ 5 = 1 := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Γ₃ q
    rw [← map_pow, h5 g, map_one]
  -- Every element of `G ⧸ Γ₃` has the form `aQ ^ i * bQ ^ j * cQ ^ k`:
  have hba : ∀ m n : ℕ, ∃ l : ℕ, bQ ^ m * aQ ^ n = aQ ^ n * bQ ^ m * cQ ^ l := by
    have hba1 : bQ * aQ = aQ * bQ * cQ ^ 4 := by
      have hc4 : cQ ^ 4 = cQ⁻¹ := by
        apply mul_left_cancel (a := cQ)
        rw [← pow_succ', h5Q cQ, mul_inv_cancel]
      have hcomm_ab : aQ * bQ * cQ⁻¹ = cQ⁻¹ * (aQ * bQ) :=
        ((hcQ_cent (aQ * bQ)).inv_left).symm.eq
      rw [hc4, hcomm_ab]
      dsimp [cQ, commPlus]; group
    have h1n : ∀ n : ℕ, ∃ l : ℕ, bQ * aQ ^ n = aQ ^ n * bQ * cQ ^ l := by
      intro n
      induction n with
      | zero => exact ⟨0, by simp⟩
      | succ n ih =>
        obtain ⟨l, hl⟩ := ih
        refine ⟨l + 4, ?_⟩
        have hc_a : Commute (cQ ^ l) aQ := (hcQ_cent aQ).pow_left l
        calc bQ * aQ ^ (n + 1)
            = (bQ * aQ ^ n) * aQ := by rw [pow_succ, ← mul_assoc]
          _ = aQ ^ n * bQ * (cQ ^ l * aQ) := by rw [hl]; group
          _ = aQ ^ n * bQ * (aQ * cQ ^ l) := by rw [hc_a.eq]
          _ = aQ ^ n * (bQ * aQ) * cQ ^ l := by group
          _ = (aQ ^ n * aQ) * bQ * (cQ ^ 4 * cQ ^ l) := by rw [hba1]; group
          _ = aQ ^ (n + 1) * bQ * cQ ^ (l + 4) := by
              rw [← pow_succ aQ n, ← pow_add cQ 4 l, Nat.add_comm 4 l]
    intro m
    induction m with
    | zero => intro n; exact ⟨0, by simp⟩
    | succ m ih =>
      intro n
      obtain ⟨l₁, hl₁⟩ := h1n n
      obtain ⟨l₂, hl₂⟩ := ih n
      refine ⟨l₂ + l₁, ?_⟩
      have hc_b : Commute (cQ ^ l₂) bQ := (hcQ_cent bQ).pow_left l₂
      calc bQ ^ (m + 1) * aQ ^ n
          = bQ ^ m * (bQ * aQ ^ n) := by rw [pow_succ]; group
        _ = (bQ ^ m * aQ ^ n) * bQ * cQ ^ l₁ := by rw [hl₁]; group
        _ = aQ ^ n * bQ ^ m * (cQ ^ l₂ * bQ) * cQ ^ l₁ := by rw [hl₂]; group
        _ = aQ ^ n * bQ ^ m * (bQ * cQ ^ l₂) * cQ ^ l₁ := by rw [hc_b.eq]
        _ = aQ ^ n * bQ ^ (m + 1) * cQ ^ (l₂ + l₁) := by
            rw [pow_succ bQ m, pow_add cQ l₂ l₁]; group
  let S_form : Subgroup (G ⧸ Γ₃) :=
    { carrier := {q | ∃ i j k : ℕ, q = aQ ^ i * bQ ^ j * cQ ^ k}
      one_mem' := ⟨0, 0, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨i₁, j₁, k₁, rfl⟩ ⟨i₂, j₂, k₂, rfl⟩
        obtain ⟨l, hl⟩ := hba j₁ i₂
        refine ⟨i₁ + i₂, j₁ + j₂, k₁ + k₂ + l, ?_⟩
        have hc1_a : Commute (cQ ^ k₁) (aQ ^ i₂) := ((hcQ_cent aQ).pow_right i₂).pow_left k₁
        have hc1_b : Commute (cQ ^ k₁) (bQ ^ j₂) := ((hcQ_cent bQ).pow_right j₂).pow_left k₁
        have hcl_b : Commute (cQ ^ l) (bQ ^ j₂) := ((hcQ_cent bQ).pow_right j₂).pow_left l
        have hcomm_kl : cQ ^ l * (cQ ^ k₁ * cQ ^ k₂) = cQ ^ (k₁ + k₂ + l) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        calc aQ ^ i₁ * bQ ^ j₁ * cQ ^ k₁ * (aQ ^ i₂ * bQ ^ j₂ * cQ ^ k₂)
            = aQ ^ i₁ * bQ ^ j₁ * (cQ ^ k₁ * aQ ^ i₂) * bQ ^ j₂ * cQ ^ k₂ := by group
          _ = aQ ^ i₁ * bQ ^ j₁ * (aQ ^ i₂ * cQ ^ k₁) * bQ ^ j₂ * cQ ^ k₂ := by rw [hc1_a.eq]
          _ = aQ ^ i₁ * (bQ ^ j₁ * aQ ^ i₂) * (cQ ^ k₁ * bQ ^ j₂) * cQ ^ k₂ := by group
          _ = aQ ^ i₁ * (aQ ^ i₂ * bQ ^ j₁ * cQ ^ l) * (bQ ^ j₂ * cQ ^ k₁) * cQ ^ k₂ := by
              rw [hl, hc1_b.eq]
          _ = aQ ^ (i₁ + i₂) * bQ ^ j₁ * (cQ ^ l * bQ ^ j₂) * cQ ^ k₁ * cQ ^ k₂ := by
              rw [pow_add aQ i₁ i₂]; group
          _ = aQ ^ (i₁ + i₂) * bQ ^ j₁ * (bQ ^ j₂ * cQ ^ l) * cQ ^ k₁ * cQ ^ k₂ := by
              rw [hcl_b.eq]
          _ = aQ ^ (i₁ + i₂) * (bQ ^ j₁ * bQ ^ j₂) * (cQ ^ l * (cQ ^ k₁ * cQ ^ k₂)) := by group
          _ = aQ ^ (i₁ + i₂) * bQ ^ (j₁ + j₂) * cQ ^ (k₁ + k₂ + l) := by
              rw [← pow_add bQ j₁ j₂, hcomm_kl]
      inv_mem' := by
        rintro _ ⟨i, j, k, rfl⟩
        have hinv5 : ∀ g : G ⧸ Γ₃, ∀ m : ℕ, (g ^ m)⁻¹ = g ^ (4 * m) := by
          intro g m
          apply mul_left_cancel (a := g ^ m)
          rw [mul_inv_cancel, ← pow_add, show m + 4 * m = 5 * m from by omega,
            pow_mul, h5Q g, one_pow]
        obtain ⟨l, hl⟩ := hba (4 * j) (4 * i)
        refine ⟨4 * i, 4 * j, l + 4 * k, ?_⟩
        have hc_ba : Commute (cQ ^ (4 * k)) (aQ ^ (4 * i) * bQ ^ (4 * j) * cQ ^ l) :=
          (((hcQ_cent aQ).pow_right (4 * i)).mul_right
            ((hcQ_cent bQ).pow_right (4 * j))).mul_right
            (Commute.pow_right (Commute.refl cQ) l) |>.pow_left (4 * k)
        calc (aQ ^ i * bQ ^ j * cQ ^ k)⁻¹
            = (cQ ^ k)⁻¹ * (bQ ^ j)⁻¹ * (aQ ^ i)⁻¹ := by group
          _ = cQ ^ (4 * k) * (bQ ^ (4 * j) * aQ ^ (4 * i)) := by
              rw [hinv5 cQ k, hinv5 bQ j, hinv5 aQ i]; group
          _ = cQ ^ (4 * k) * (aQ ^ (4 * i) * bQ ^ (4 * j) * cQ ^ l) := by rw [hl]
          _ = (aQ ^ (4 * i) * bQ ^ (4 * j) * cQ ^ l) * cQ ^ (4 * k) := hc_ba.eq
          _ = aQ ^ (4 * i) * bQ ^ (4 * j) * cQ ^ (l + 4 * k) := by
              rw [pow_add cQ l (4 * k)]; group }
  have hS_top : S_form = ⊤ := by
    rw [eq_top_iff]
    have htopQ : Subgroup.closure ({aQ, bQ} : Set (G ⧸ Γ₃)) = ⊤ := by
      rw [← Set.image_pair, ← MonoidHom.map_closure, hgen, Subgroup.map_top]
      exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective Γ₃)
    rw [← htopQ, Subgroup.closure_le]
    exact Set.pair_subset_iff.mpr
      ⟨⟨1, 0, 0, by simp⟩, ⟨0, 1, 0, by simp⟩⟩
  have hxy_in : ∃ r : ℕ, cQ ^ r = π (commPlus x y) := by
    let Zc : Subgroup (G ⧸ Γ₃) :=
      { carrier := {q | ∃ r : ℕ, q = cQ ^ r}
        one_mem' := ⟨0, by simp⟩
        mul_mem' := by rintro _ _ ⟨r₁, rfl⟩ ⟨r₂, rfl⟩; exact ⟨r₁ + r₂, (pow_add cQ r₁ r₂).symm⟩
        inv_mem' := by
          rintro _ ⟨r, rfl⟩
          refine ⟨4 * r, ?_⟩
          apply mul_left_cancel (a := cQ ^ r)
          rw [mul_inv_cancel, ← pow_add, show r + 4 * r = 5 * r from by omega,
            pow_mul, h5Q cQ, one_pow] }
    have hZc_norm : Zc.Normal := by
      refine ⟨fun u ⟨r, hr⟩ g ↦ ⟨r, ?_⟩⟩
      rw [hr]
      have hc := ((hcQ_cent g).pow_left r).symm.eq
      calc g * cQ ^ r * g⁻¹ = (g * cQ ^ r) * g⁻¹ := by group
        _ = (cQ ^ r * g) * g⁻¹ := by rw [hc]
        _ = cQ ^ r := by group
    have _ : Zc.Normal := hZc_norm
    let πc : (G ⧸ Γ₃) →* ((G ⧸ Γ₃) ⧸ Zc) := QuotientGroup.mk' Zc
    have hπx : π x ∈ S_form := by rw [hS_top]; trivial
    have hπy : π y ∈ S_form := by rw [hS_top]; trivial
    rcases hπx with ⟨i₁, j₁, k₁, hx_eq⟩
    rcases hπy with ⟨i₂, j₂, k₂, hy_eq⟩
    have hc_zero : πc cQ = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨1, (pow_one cQ).symm⟩
    have hab_c : Commute (πc aQ) (πc bQ) := by
      have h1 : πc (commPlus aQ bQ) = 1 := hc_zero
      dsimp [commPlus] at h1
      simp only [map_mul, map_inv] at h1
      rw [commute_iff_eq]
      calc πc aQ * πc bQ
          = (πc aQ * πc bQ * (πc aQ)⁻¹ * (πc bQ)⁻¹) * (πc bQ * πc aQ) := by group
        _ = πc bQ * πc aQ := by rw [h1, one_mul]
    have hcomm_xy : Commute (πc (π x)) (πc (π y)) := by
      rw [hx_eq, hy_eq]
      simp only [map_mul, map_pow, hc_zero, one_pow, mul_one]
      exact ((Commute.pow_self (πc aQ) i₁).pow_right i₂ |>.mul_right
        ((hab_c.pow_left i₁).pow_right j₂)).mul_left
        (((hab_c.symm.pow_left j₁).pow_right i₂).mul_right
          ((Commute.pow_self (πc bQ) j₁).pow_right j₂))
    have hcp_one : πc (π (commPlus x y)) = 1 := by
      dsimp [commPlus]
      simp only [map_mul, map_inv, hcomm_xy.eq]
      group
    obtain ⟨r, hr⟩ := (QuotientGroup.eq_one_iff _).mp hcp_one
    exact ⟨r, hr.symm⟩
  obtain ⟨r, hk⟩ := hxy_in
  have hmap : π ((commPlus a b) ^ r) = cQ ^ r := by
    rw [map_pow]; dsimp [cQ, commPlus, aQ, bQ]; simp
  rw [← hmap] at hk
  have hmem_t : ((commPlus a b) ^ r)⁻¹ * commPlus x y ∈ Γ₃ := by
    have h1 : π (((commPlus a b) ^ r)⁻¹ * commPlus x y) = 1 := by
      rw [map_mul, map_inv, hk, inv_mul_cancel]
    exact (QuotientGroup.eq_one_iff _).mp h1
  exact ⟨r, ((commPlus a b) ^ r)⁻¹ * commPlus x y, hmem_t, by group⟩

/-- **`CollisionAction.md` §1 Theorem `(2) ↔ (3) ↔ (4)`:** In any group `G` of exponent dividing
`5` generated by `a, b : G` (`c = commPlus a b`), for any conjugation-invariant subset `V ⊆ G` with
`N = Subgroup.closure V` and any fixed distinct indices `i₀ ≠ j₀ : Fin 5`, the following are
equivalent:
1. All five modified pentagons agree (`modifiedPentagon x y p u = modifiedPentagon x y q u`) across
   all `x, y : G`, `u ∈ N`, and `p, q : Fin 5`;
2. Fixed collision `modifiedPentagon x y i₀ v = modifiedPentagon x y j₀ v` holds across all
   `x, y : G` and `v ∈ V`;
3. `(∀ t ∈ gammaTerm G 3, ∀ u ∈ N, Commute t u) ∧
    (∀ u ∈ N, paperComm (paperComm c u) c = 1)`. -/
theorem collision_action_fixed_iff {G : Type*} [Group G] (h5 : IsExponentFive G)
    (a b : G) (hgen : Subgroup.closure ({a, b} : Set G) = ⊤)
    (V : Set G) (hV_conj : ∀ v ∈ V, ∀ g : G, g⁻¹ * v * g ∈ V)
    (i₀ j₀ : Fin 5) (hij₀ : i₀ ≠ j₀) :
    let c := commPlus a b
    let N := Subgroup.closure V
    ((∀ x y : G, ∀ u ∈ N, ∀ p q : Fin 5,
        modifiedPentagon x y p u = modifiedPentagon x y q u) ↔
      (∀ x y : G, ∀ v ∈ V,
        modifiedPentagon x y i₀ v = modifiedPentagon x y j₀ v)) ∧
    ((∀ x y : G, ∀ v ∈ V,
        modifiedPentagon x y i₀ v = modifiedPentagon x y j₀ v) ↔
      ((∀ t ∈ gammaTerm G 3, ∀ u ∈ N, Commute t u) ∧
        (∀ u ∈ N, paperComm (paperComm c u) c = 1))) := by
  let c := commPlus a b
  let N := Subgroup.closure V
  have hN_norm : N.Normal := by
    refine ⟨fun u hu g ↦ ?_⟩
    refine Subgroup.closure_induction
      (fun v hv ↦ Subgroup.subset_closure (by simpa using hV_conj v hv g⁻¹))
      (by simp)
      (fun x y _ _ ihx ihy ↦ by
        rw [show g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) from by group]
        exact N.mul_mem ihx ihy)
      (fun x _ ihx ↦ by
        rw [show g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ from by group]
        exact N.inv_mem ihx)
      hu
  -- First prove `(3) → (1)`:
  have h3_to_1 :
      ((∀ t ∈ gammaTerm G 3, ∀ u ∈ N, Commute t u) ∧
        (∀ u ∈ N, paperComm (paperComm c u) c = 1)) →
      (∀ x y : G, ∀ u ∈ N, ∀ p q : Fin 5,
        modifiedPentagon x y p u = modifiedPentagon x y q u) := by
    rintro ⟨hγ3, hcc⟩ x y u hu
    obtain ⟨r, t₀, ht₀, hcp_xy⟩ := commPlus_mod_gamma3_pow h5 a b hgen x y
    have hcell_form : ∀ k : Fin 5, ∃ tk ∈ gammaTerm G 3, pentagonCell x y k = c ^ r * tk := by
      intro k
      let gk := pentagonConj x y k
      have hcomm_gk : ⁅gk, commPlus x y⁆ ∈ gammaTerm G 3 := by
        have hcp2 : commPlus x y ∈ gammaTerm G 2 := commPlus_mem_gamma2 x y
        have h1 : ⁅commPlus x y, gk⁆ ∈ gammaTerm G 3 :=
          Subgroup.commutator_mem_commutator hcp2 (Subgroup.mem_top gk)
        have hinv : ⁅gk, commPlus x y⁆ = ⁅commPlus x y, gk⁆⁻¹ := by
          change gk * commPlus x y * gk⁻¹ * (commPlus x y)⁻¹ =
            (commPlus x y * gk * (commPlus x y)⁻¹ * gk⁻¹)⁻¹
          group
        rw [hinv]
        exact (gammaTerm G 3).inv_mem h1
      refine ⟨t₀ * ((commPlus x y)⁻¹ * ⁅gk, commPlus x y⁆ * commPlus x y),
        (gammaTerm G 3).mul_mem ht₀
          (by simpa using (gammaTerm_normal G 3).conj_mem _ hcomm_gk (commPlus x y)⁻¹), ?_⟩
      dsimp [pentagonCell]
      calc gk * commPlus x y * gk⁻¹
          = commPlus x y * ((commPlus x y)⁻¹ * (gk * commPlus x y * gk⁻¹ * (commPlus x y)⁻¹) *
              commPlus x y) := by group
        _ = (c ^ r * t₀) * ((commPlus x y)⁻¹ * ⁅gk, commPlus x y⁆ * commPlus x y) := by
            rw [← hcp_xy]; rfl
        _ = c ^ r * (t₀ * ((commPlus x y)⁻¹ * ⁅gk, commPlus x y⁆ * commPlus x y)) := by group
    have hcu_comm_c : Commute (paperComm c u) c :=
      (paperComm_eq_one_iff_commute _ _).mp (hcc u hu)
    have hcu_mem_N : paperComm c u ∈ N := by
      have heq : paperComm c u = (c⁻¹ * u⁻¹ * c) * u := by dsimp [paperComm, paperConj]; group
      rw [heq]
      exact N.mul_mem (by simpa using hN_norm.conj_mem _ (N.inv_mem hu) c⁻¹) hu
    have hcr_pow : ∀ m : ℕ, paperComm (c ^ m) u = (paperComm c u) ^ m := by
      intro m
      induction m with
      | zero => simp [paperComm, paperConj]
      | succ m ih =>
        have hstep : paperComm (c ^ m * c) u =
            paperConj (paperComm (c ^ m) u) c * paperComm c u := by
          dsimp [paperComm, paperConj]; group
        rw [pow_succ, hstep, ih, pow_succ]
        congr 1
        have hc_m := (hcu_comm_c.pow_left m).eq
        calc c⁻¹ * (paperComm c u) ^ m * c
            = c⁻¹ * ((paperComm c u) ^ m * c) := by group
          _ = c⁻¹ * (c * (paperComm c u) ^ m) := by rw [hc_m]
          _ = (paperComm c u) ^ m := by group
    have hcu_comm_cell : ∀ k : Fin 5, Commute ((paperComm c u) ^ r) (pentagonCell x y k) := by
      intro k
      obtain ⟨tk, htk, hk_eq⟩ := hcell_form k
      rw [hk_eq]
      have hcomm_cr : Commute ((paperComm c u) ^ r) (c ^ r) :=
        (hcu_comm_c.pow_left r).pow_right r
      have hcomm_tk : Commute ((paperComm c u) ^ r) tk :=
        (hγ3 tk htk _ (N.pow_mem hcu_mem_N r)).symm
      exact hcomm_cr.mul_right hcomm_tk
    have hdiff_const : ∀ k : Fin 5,
        (j2Pentagon x y)⁻¹ * modifiedPentagon x y k u = (paperComm c u) ^ r := by
      intro k
      rw [modifiedPentagon_diff_eq]
      obtain ⟨tk, htk, hk_eq⟩ := hcell_form k
      have hPk_comm : paperComm (pentagonCell x y k) u = (paperComm c u) ^ r := by
        rw [hk_eq]
        have htk_u : Commute tk u := hγ3 tk htk u hu
        have hcr_u_tk : Commute (paperComm (c ^ r) u) tk := by
          rw [hcr_pow r]
          exact (hγ3 tk htk _ (N.pow_mem hcu_mem_N r)).symm
        calc paperComm (c ^ r * tk) u
            = tk⁻¹ * (c ^ r)⁻¹ * u⁻¹ * c ^ r * (tk * u) := by
              dsimp [paperComm, paperConj]; group
          _ = tk⁻¹ * (c ^ r)⁻¹ * u⁻¹ * c ^ r * (u * tk) := by rw [htk_u.eq]
          _ = tk⁻¹ * (paperComm (c ^ r) u * tk) := by dsimp [paperComm, paperConj]; group
          _ = tk⁻¹ * (tk * paperComm (c ^ r) u) := by rw [hcr_u_tk.eq]
          _ = paperComm (c ^ r) u := by group
          _ = (paperComm c u) ^ r := hcr_pow r
      rw [hPk_comm]
      have hsuf_comm : Commute ((paperComm c u) ^ r) (pentagonSuffix x y k) := by
        fin_cases k
        · dsimp [pentagonSuffix]
          exact (((hcu_comm_cell 1).mul_right (hcu_comm_cell 2)).mul_right
            (hcu_comm_cell 3)).mul_right (hcu_comm_cell 4)
        · dsimp [pentagonSuffix]
          exact ((hcu_comm_cell 2).mul_right (hcu_comm_cell 3)).mul_right (hcu_comm_cell 4)
        · dsimp [pentagonSuffix]
          exact (hcu_comm_cell 3).mul_right (hcu_comm_cell 4)
        · dsimp [pentagonSuffix]; exact hcu_comm_cell 4
        · dsimp [pentagonSuffix]; exact Commute.one_right _
      calc (pentagonSuffix x y k)⁻¹ * (paperComm c u) ^ r * pentagonSuffix x y k
          = (pentagonSuffix x y k)⁻¹ * ((paperComm c u) ^ r * pentagonSuffix x y k) := by group
        _ = (pentagonSuffix x y k)⁻¹ * (pentagonSuffix x y k * (paperComm c u) ^ r) := by
            rw [hsuf_comm.eq]
        _ = (paperComm c u) ^ r := by group
    intro p q
    apply mul_left_cancel (a := (j2Pentagon x y)⁻¹)
    rw [hdiff_const p, hdiff_const q]
  -- Next prove `(2) → (3)`:
  have h2_to_3 :
      (∀ x y : G, ∀ v ∈ V, modifiedPentagon x y i₀ v = modifiedPentagon x y j₀ v) →
      ((∀ t ∈ gammaTerm G 3, ∀ u ∈ N, Commute t u) ∧
        (∀ u ∈ N, paperComm (paperComm c u) c = 1)) := by
    intro hfixed
    -- Arrange `i < j` in `Fin 5`:
    have hij_ord : ∃ i j : Fin 5, i.1 < j.1 ∧
        ∀ x y : G, ∀ v ∈ V, modifiedPentagon x y i v = modifiedPentagon x y j v := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij₀) with hlt | hgt
      · exact ⟨i₀, j₀, hlt, hfixed⟩
      · exact ⟨j₀, i₀, hgt, fun x y v hv ↦ (hfixed x y v hv).symm⟩
    obtain ⟨i, j, hij_lt, hfix⟩ := hij_ord
    let d : Fin 5 := j - i
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr (ne_of_gt hij_lt)
    have hd_val : d.1 = j.1 - i.1 := by
      change ((5 - i.1) + j.1) % 5 = j.1 - i.1
      have hi5 := i.2; have hj5 := j.2; omega
    -- Deduce `[P_k(x, y), v] = ([P_{k+1}(x, y)⁻¹, v])⁻¹` for all `x, y : G`, `k : Fin 5`, `v ∈ V`:
    have hstep1 : ∀ (x y : G) (k : Fin 5) (v : G), v ∈ V →
        paperComm (pentagonCell x y k) v = (paperComm (pentagonCell x y (k + 1))⁻¹ v)⁻¹ := by
      intro x y k v hv
      have hdiff_ij : ∀ (x' y' : G) (u : G), u ∈ V →
          paperComm (pentagonCell x' y' j) u =
            paperConj (paperComm (pentagonCell x' y' i) u)
              (cycleStepProd (pentagonCell x' y') i d.1) := by
        intro x' y' u hu
        have hm := congrArg ((j2Pentagon x' y')⁻¹ * ·) (hfix x' y' u hu)
        rw [modifiedPentagon_diff_eq, modifiedPentagon_diff_eq] at hm
        -- Verify `pentagonSuffix x' y' i = cycleStepProd (pentagonCell x' y') i d.1 *
        -- pentagonSuffix x' y' j` for all `0 ≤ i < j < 5`:
        have hsuf : pentagonSuffix x' y' i =
            cycleStepProd (pentagonCell x' y') i d.1 * pentagonSuffix x' y' j := by
          revert hij_lt hd_val
          dsimp only [d]
          fin_cases i <;> fin_cases j <;> intro hij_lt hd_val
          all_goals
            first
            | exact absurd hij_lt (by decide)
            | (rw [hd_val]; dsimp [pentagonSuffix, cycleStepProd]; group)
        rw [hsuf, ← paperConj_mul] at hm
        dsimp only [paperConj] at hm ⊢
        calc paperComm (pentagonCell x' y' j) u
            = pentagonSuffix x' y' j *
                ((pentagonSuffix x' y' j)⁻¹ * paperComm (pentagonCell x' y' j) u *
                  pentagonSuffix x' y' j) * (pentagonSuffix x' y' j)⁻¹ := by group
          _ = pentagonSuffix x' y' j *
                ((pentagonSuffix x' y' j)⁻¹ *
                  ((cycleStepProd (pentagonCell x' y') i d.1)⁻¹ *
                    paperComm (pentagonCell x' y' i) u *
                    cycleStepProd (pentagonCell x' y') i d.1) *
                  pentagonSuffix x' y' j) * (pentagonSuffix x' y' j)⁻¹ := by rw [← hm]
          _ = (cycleStepProd (pentagonCell x' y') i d.1)⁻¹ *
                paperComm (pentagonCell x' y' i) u *
                cycleStepProd (pentagonCell x' y') i d.1 := by group
      -- Shift from `i` to arbitrary `k` using `(x * y ^ (3 * h.1), y)` with `h = k - i`:
      have hstep_all : ∀ (m : Fin 5) (u : G), u ∈ V →
          paperComm (pentagonCell x y (m + d)) u =
            paperConj (paperComm (pentagonCell x y m) u)
              (cycleStepProd (pentagonCell x y) m d.1) := by
        intro m u hu
        let h : Fin 5 := m - i
        have hih : i + h = m := add_sub_cancel i m
        have hjh : j + h = m + d := by dsimp [h, d]; abel
        let yh := y ^ h.1
        have hu' : yh * u * yh⁻¹ ∈ V := by simpa using hV_conj u hu yh⁻¹
        have hsh := hdiff_ij (x * y ^ (3 * h.1)) y (yh * u * yh⁻¹) hu'
        rw [pentagonCell_shear_shift x y (h5 y) j h,
          pentagonCell_shear_shift x y (h5 y) i h, hih, hjh] at hsh
        have hprod_sh :
            cycleStepProd (pentagonCell (x * y ^ (3 * h.1)) y) i d.1 =
              yh * cycleStepProd (pentagonCell x y) m d.1 * yh⁻¹ := by
          have hgen_sh : ∀ r : ℕ,
              cycleStepProd (pentagonCell (x * y ^ (3 * h.1)) y) i r =
                yh * cycleStepProd (pentagonCell x y) m r * yh⁻¹ := by
            intro r
            induction r with
            | zero => dsimp [cycleStepProd]; group
            | succ r ihr =>
              dsimp [cycleStepProd]
              rw [ihr, pentagonCell_shear_shift x y (h5 y) _ h]
              have hidx : i + ⟨(r + 1) % 5, Nat.mod_lt _ (by decide)⟩ + h =
                  m + ⟨(r + 1) % 5, Nat.mod_lt _ (by decide)⟩ := by
                rw [← hih]; abel
              rw [hidx]; dsimp only [yh]; group
          exact hgen_sh d.1
        rw [hprod_sh] at hsh
        have hcomm_conj : ∀ w : G,
            paperComm (yh * w * yh⁻¹) (yh * u * yh⁻¹) = yh * paperComm w u * yh⁻¹ := by
          intro w; dsimp [paperComm, paperConj]; group
        rw [hcomm_conj, hcomm_conj] at hsh
        have hrhs : paperConj (yh * paperComm (pentagonCell x y m) u * yh⁻¹)
            (yh * cycleStepProd (pentagonCell x y) m d.1 * yh⁻¹) =
              yh * paperConj (paperComm (pentagonCell x y m) u)
                (cycleStepProd (pentagonCell x y) m d.1) * yh⁻¹ := by
          dsimp [paperConj]; group
        rw [hrhs] at hsh
        have hinj := congrArg (fun z ↦ yh⁻¹ * z * yh) hsh
        calc paperComm (pentagonCell x y (m + d)) u
            = yh⁻¹ * (yh * paperComm (pentagonCell x y (m + d)) u * yh⁻¹) * yh := by group
          _ = yh⁻¹ * (yh * paperConj (paperComm (pentagonCell x y m) u)
                (cycleStepProd (pentagonCell x y) m d.1) * yh⁻¹) * yh := by rw [hinj]
          _ = paperConj (paperComm (pentagonCell x y m) u)
                (cycleStepProd (pentagonCell x y) m d.1) := by group
      exact (defect_step_one_of_step_d h5 (pentagonCell x y) v d hd_ne
        (fun m ↦ hstep_all m v hv) k).2
    -- Form `C = Subgroup.centralizer V`, normal in `G`:
    let C : Subgroup G := Subgroup.centralizer V
    have hC_norm : C.Normal := by
      refine ⟨fun s hs g ↦ ?_⟩
      rw [Subgroup.mem_centralizer_iff] at hs ⊢
      intro v hv
      have hgv : g⁻¹ * v * g ∈ V := hV_conj v hv g
      have h1 := hs (g⁻¹ * v * g) hgv
      calc v * (g * s * g⁻¹) = g * ((g⁻¹ * v * g) * s) * g⁻¹ := by group
        _ = g * (s * (g⁻¹ * v * g)) * g⁻¹ := by rw [h1]
        _ = g * s * g⁻¹ * v := by group
    have _ : C.Normal := hC_norm
    let π : G →* G ⧸ C := QuotientGroup.mk' C
    have hπ_eq_iff : ∀ s t : G, π s = π t ↔ ∀ v ∈ V, paperComm s v = paperComm t v := by
      intro s t
      have hπ_iff : π s = π t ↔ s⁻¹ * t ∈ C := by
        constructor
        · intro h
          apply (QuotientGroup.eq_one_iff _).mp
          change π (s⁻¹ * t) = 1
          rw [map_mul, map_inv, h, inv_mul_cancel]
        · intro h
          have h1 : π (s⁻¹ * t) = 1 := (QuotientGroup.eq_one_iff _).mpr h
          rw [map_mul, map_inv, inv_mul_eq_one] at h1
          exact h1
      rw [hπ_iff]
      have hnorm_iff : s⁻¹ * t ∈ C ↔ t * s⁻¹ ∈ C := by
        constructor
        · intro h
          have hc := hC_norm.conj_mem _ h s
          simpa [mul_assoc] using hc
        · intro h
          have hc := hC_norm.conj_mem _ h s⁻¹
          simpa [mul_assoc] using hc
      rw [hnorm_iff, Subgroup.mem_centralizer_iff]
      constructor
      · intro h v hv
        have hv1 := h v hv
        have hv_inv : v⁻¹ * (t * s⁻¹) = (t * s⁻¹) * v⁻¹ := by
          calc v⁻¹ * (t * s⁻¹) = v⁻¹ * ((t * s⁻¹) * v) * v⁻¹ := by group
            _ = v⁻¹ * (v * (t * s⁻¹)) * v⁻¹ := by rw [hv1]
            _ = (t * s⁻¹) * v⁻¹ := by group
        dsimp [paperComm, paperConj]
        calc s⁻¹ * (v⁻¹ * s * v)
            = t⁻¹ * ((t * s⁻¹) * v⁻¹) * s * v := by group
          _ = t⁻¹ * (v⁻¹ * (t * s⁻¹)) * s * v := by rw [hv_inv]
          _ = t⁻¹ * (v⁻¹ * t * v) := by group
      · intro h v hv
        have hv1 := h v hv
        dsimp [paperComm, paperConj] at hv1
        have hv_inv : (t * s⁻¹) * v⁻¹ = v⁻¹ * (t * s⁻¹) := by
          calc (t * s⁻¹) * v⁻¹ = t * (s⁻¹ * (v⁻¹ * s * v)) * v⁻¹ * s⁻¹ := by group
            _ = t * (t⁻¹ * (v⁻¹ * t * v)) * v⁻¹ * s⁻¹ := by rw [hv1]
            _ = v⁻¹ * (t * s⁻¹) := by group
        calc v * (t * s⁻¹) = v * ((t * s⁻¹) * v⁻¹) * v := by group
          _ = v * (v⁻¹ * (t * s⁻¹)) * v := by rw [hv_inv]
          _ = (t * s⁻¹) * v := by group
    -- Define the successor relation on `G ⧸ C` and its `5`-cycle `z_k = π(a⁻¹ P_k(a, b) a)`:
    let SuccRel : (G ⧸ C) → (G ⧸ C) → Prop := fun u w ↦
      ∃ u₀ w₀ : G, π u₀ = u ∧ π w₀ = w ∧ ∀ v ∈ V, paperComm u₀ v = (paperComm w₀⁻¹ v)⁻¹
    have hSucc_unique : ∀ {u w₁ w₂ : G ⧸ C}, SuccRel u w₁ → SuccRel u w₂ → w₁ = w₂ := by
      rintro u w₁ w₂ ⟨u₁, x₁, rfl, rfl, h1⟩ ⟨u₂, x₂, hu_eq, rfl, h2⟩
      have hu12 : ∀ v ∈ V, paperComm u₁ v = paperComm u₂ v := (hπ_eq_iff u₁ u₂).mp hu_eq.symm
      have hx12 : ∀ v ∈ V, paperComm x₁⁻¹ v = paperComm x₂⁻¹ v := by
        intro v hv
        have heq : (paperComm x₁⁻¹ v)⁻¹ = (paperComm x₂⁻¹ v)⁻¹ :=
          (h1 v hv).symm.trans ((hu12 v hv).trans (h2 v hv))
        exact inv_injective heq
      have hπ_inv : π x₁⁻¹ = π x₂⁻¹ := (hπ_eq_iff x₁⁻¹ x₂⁻¹).mpr hx12
      simp only [map_inv] at hπ_inv
      exact inv_injective hπ_inv
    have hSucc_conj : ∀ {u w : G ⧸ C}, SuccRel u w → ∀ g : G,
        SuccRel ((π g)⁻¹ * u * π g) ((π g)⁻¹ * w * π g) := by
      rintro u w ⟨u₀, w₀, rfl, rfl, h0⟩ g
      refine ⟨g⁻¹ * u₀ * g, g⁻¹ * w₀ * g, by simp, by simp, ?_⟩
      intro v hv
      have hgv : g * v * g⁻¹ ∈ V := by simpa using hV_conj v hv g⁻¹
      have h1 := h0 (g * v * g⁻¹) hgv
      have hl : paperComm (g⁻¹ * u₀ * g) v = g⁻¹ * paperComm u₀ (g * v * g⁻¹) * g := by
        dsimp [paperComm, paperConj]; group
      have hr : (paperComm (g⁻¹ * w₀ * g)⁻¹ v)⁻¹ =
          g⁻¹ * (paperComm w₀⁻¹ (g * v * g⁻¹))⁻¹ * g := by
        dsimp [paperComm, paperConj]; group
      rw [hl, hr, h1]
    let z : Fin 5 → G ⧸ C := fun k ↦ π (a⁻¹ * pentagonCell a b k * a)
    have hz0 : z 0 = π c := by
      dsimp [z, pentagonCell, pentagonConj, c]
      congr 1; simp; group
    have hz_succ : ∀ k : Fin 5, SuccRel (z k) (z (k + 1)) := by
      intro k
      refine ⟨a⁻¹ * pentagonCell a b k * a, a⁻¹ * pentagonCell a b (k + 1) * a, rfl, rfl, ?_⟩
      intro v hv
      have hav : a * v * a⁻¹ ∈ V := by simpa using hV_conj v hv a⁻¹
      have h1 := hstep1 a b k (a * v * a⁻¹) hav
      calc paperComm (a⁻¹ * pentagonCell a b k * a) v
          = a⁻¹ * paperComm (pentagonCell a b k) (a * v * a⁻¹) * a := by
            dsimp [paperComm, paperConj]; group
        _ = a⁻¹ * (paperComm (pentagonCell a b (k + 1))⁻¹ (a * v * a⁻¹))⁻¹ * a := by rw [h1]
        _ = (paperComm (a⁻¹ * pentagonCell a b (k + 1) * a)⁻¹ v)⁻¹ := by
            dsimp [paperComm, paperConj]; group
    -- For every pair `(x, y)` with `commPlus x y = c`, `lawTupleStepWord x y` shifts `z k` by `+1`:
    have hstep_z0 : ∀ x y : G, commPlus x y = c →
        SuccRel (z 0) ((π (lawTupleStepWord x y))⁻¹ * z 0 * π (lawTupleStepWord x y)) := by
      intro x y hcp
      have hP0 : x⁻¹ * pentagonCell x y 0 * x = c := by
        dsimp [pentagonCell, pentagonConj]
        rw [hcp]; simp; group
      have hP1 : x⁻¹ * pentagonCell x y 1 * x =
          (lawTupleStepWord x y)⁻¹ * c * lawTupleStepWord x y := by
        dsimp [pentagonCell, pentagonConj, lawTupleStepWord]
        rw [hcp]
        have hy3 : y ^ (3 * 1) = (y ^ 2)⁻¹ := by
          apply mul_left_cancel (a := y ^ 2)
          rw [mul_inv_cancel, ← pow_add, show 2 + 3 * 1 = 5 from rfl, h5 y]
        rw [pow_one, hy3]; group
      refine ⟨c, (lawTupleStepWord x y)⁻¹ * c * lawTupleStepWord x y,
        hz0.symm, by rw [hz0]; simp, ?_⟩
      intro v hv
      have hxv : x * v * x⁻¹ ∈ V := by simpa using hV_conj v hv x⁻¹
      have h1 := hstep1 x y 0 (x * v * x⁻¹) hxv
      rw [show (0 : Fin 5) + 1 = 1 from rfl] at h1
      calc paperComm c v
          = paperComm (x⁻¹ * pentagonCell x y 0 * x) v := by rw [← hP0]
        _ = x⁻¹ * paperComm (pentagonCell x y 0) (x * v * x⁻¹) * x := by
            dsimp [paperComm, paperConj]; group
        _ = x⁻¹ * (paperComm (pentagonCell x y 1)⁻¹ (x * v * x⁻¹))⁻¹ * x := by rw [h1]
        _ = (paperComm (x⁻¹ * pentagonCell x y 1 * x)⁻¹ v)⁻¹ := by
            dsimp [paperComm, paperConj]; group
        _ = (paperComm ((lawTupleStepWord x y)⁻¹ * c * lawTupleStepWord x y)⁻¹ v)⁻¹ := by
            rw [hP1]
    have hstep_all_z : ∀ x y : G, commPlus x y = c → ∀ k : Fin 5,
        (π (lawTupleStepWord x y))⁻¹ * z k * π (lawTupleStepWord x y) = z (k + 1) := by
      intro x y hcp
      let h := lawTupleStepWord x y
      have hstep_next : ∀ k : Fin 5,
          (π h)⁻¹ * z k * π h = z (k + 1) → (π h)⁻¹ * z (k + 1) * π h = z (k + 1 + 1) := by
        intro k hk
        have hrel := hSucc_conj (hz_succ k) h
        rw [hk] at hrel
        exact (hSucc_unique (hz_succ (k + 1)) hrel).symm
      have h0 : (π h)⁻¹ * z 0 * π h = z (0 + 1) :=
        (hSucc_unique (hz_succ 0) (hstep_z0 x y hcp)).symm
      have h1 : (π h)⁻¹ * z 1 * π h = z (1 + 1) := hstep_next 0 h0
      have h2 : (π h)⁻¹ * z 2 * π h = z (2 + 1) := hstep_next 1 h1
      have h3 : (π h)⁻¹ * z 3 * π h = z (3 + 1) := hstep_next 2 h2
      have h4 : (π h)⁻¹ * z 4 * π h = z (4 + 1) := hstep_next 3 h3
      intro k
      fin_cases k
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
    -- Build the cyclic-translation subgroup `A_shift ≤ G`, which equals `⊤` by Theorem 4:
    let A_shift : Subgroup G :=
      { carrier := {g : G | ∃ s : Fin 5, ∀ k : Fin 5, (π g)⁻¹ * z k * π g = z (k + s)}
        one_mem' := ⟨0, fun k ↦ by simp⟩
        mul_mem' := by
          rintro g₁ g₂ ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
          refine ⟨s₁ + s₂, fun k ↦ ?_⟩
          calc (π (g₁ * g₂))⁻¹ * z k * π (g₁ * g₂)
              = (π g₂)⁻¹ * ((π g₁)⁻¹ * z k * π g₁) * π g₂ := by simp [mul_assoc]
            _ = (π g₂)⁻¹ * z (k + s₁) * π g₂ := by rw [hs₁ k]
            _ = z (k + (s₁ + s₂)) := by rw [hs₂ (k + s₁), add_assoc]
        inv_mem' := by
          rintro g ⟨s, hs⟩
          refine ⟨-s, fun k ↦ ?_⟩
          have h1 := hs (k - s)
          rw [sub_add_cancel] at h1
          calc (π g⁻¹)⁻¹ * z k * π g⁻¹
              = π g * ((π g)⁻¹ * z (k - s) * π g) * (π g)⁻¹ := by rw [h1]; simp
            _ = z (k + -s) := by
                rw [← sub_eq_add_neg]; group }
    have hA_shift_top : A_shift = ⊤ :=
      law_tuples_step_words_generate h5 a b hgen A_shift
        (fun x y _ hcp ↦ ⟨1, hstep_all_z x y hcp⟩)
    -- Show `z 0 = z 1` (if `z 0 ≠ z 1`, all `5` points `z k` are distinct, giving an impossible
    -- `ZMod 5` translation step on `(a, b)`, `(a b a⁻¹, a⁻¹)`, and `((a b) b (a b)⁻¹, (a b)⁻¹)`):
    have hz01 : z 0 = z 1 := by
      by_contra hne01
      have hdist : Function.Injective z := by
        have hstep_det : ∀ p q : Fin 5, z p = z q → z (p + 1) = z (q + 1) := by
          intro p q hpq
          have hr : SuccRel (z p) (z (q + 1)) := hpq ▸ hz_succ q
          exact hSucc_unique (hz_succ p) hr
        have hne40 : z 4 ≠ z 0 := fun h ↦ hne01 (hstep_det 4 0 h)
        have hne34 : z 3 ≠ z 4 := fun h ↦ hne40 (hstep_det 3 4 h)
        have hne23 : z 2 ≠ z 3 := fun h ↦ hne34 (hstep_det 2 3 h)
        have hne12 : z 1 ≠ z 2 := fun h ↦ hne23 (hstep_det 1 2 h)
        have hstep2_det : ∀ p q : Fin 5, z p = z q → z (p + 2) = z (q + 2) := by
          intro p q hpq
          have h1 := hstep_det (p + 1) (q + 1) (hstep_det p q hpq)
          rwa [show p + 1 + 1 = p + 2 from by abel, show q + 1 + 1 = q + 2 from by abel] at h1
        have hne_step1 : ∀ p : Fin 5, z p ≠ z (p + 1) := by
          intro p
          fin_cases p
          · exact hne01
          · exact hne12
          · exact hne23
          · exact hne34
          · exact hne40
        have hne_step2 : ∀ p : Fin 5, z p ≠ z (p + 2) := by
          intro p hp
          have hp2 : z (p + 2) = z (p + 2 + 2) := hstep2_det p (p + 2) hp
          have hp4 : z (p + 2 + 2) = z (p + 2 + 2 + 2) := hstep2_det (p + 2) (p + 2 + 2) hp2
          have h6 : p + 2 + 2 + 2 = p + 1 := by
            fin_cases p <;> rfl
          rw [h6] at hp4
          exact hne_step1 p (hp.trans (hp2.trans hp4))
        intro p q hpq
        fin_cases p <;> fin_cases q <;> first
          | rfl
          | exact (hne_step1 _ hpq).elim
          | exact (hne_step1 _ hpq.symm).elim
          | exact (hne_step2 _ hpq).elim
          | exact (hne_step2 _ hpq.symm).elim
      -- Extract unique shift `sh g : Fin 5` for every `g : G`:
      have hex_sh : ∀ g : G, ∃ s : Fin 5, ∀ k : Fin 5, (π g)⁻¹ * z k * π g = z (k + s) := by
        intro g
        have hgA : g ∈ A_shift := by rw [hA_shift_top]; trivial
        exact hgA
      obtain ⟨α, hα⟩ := hex_sh a
      obtain ⟨β, hβ⟩ := hex_sh b
      have hsh_of : ∀ {g : G} {s : Fin 5},
          (∀ k, (π g)⁻¹ * z k * π g = z (k + s)) →
          (∀ k, (π g⁻¹)⁻¹ * z k * π g⁻¹ = z (k + (-s))) := by
        intro g s hs k
        have h1 := hs (k - s)
        rw [sub_add_cancel] at h1
        calc (π g⁻¹)⁻¹ * z k * π g⁻¹
            = π g * ((π g)⁻¹ * z (k - s) * π g) * (π g)⁻¹ := by rw [h1]; simp
          _ = z (k + -s) := by rw [← sub_eq_add_neg]; group
      have hsh_mul : ∀ {g₁ g₂ : G} {s₁ s₂ : Fin 5},
          (∀ k, (π g₁)⁻¹ * z k * π g₁ = z (k + s₁)) →
          (∀ k, (π g₂)⁻¹ * z k * π g₂ = z (k + s₂)) →
          (∀ k, (π (g₁ * g₂))⁻¹ * z k * π (g₁ * g₂) = z (k + (s₁ + s₂))) := by
        intro g₁ g₂ s₁ s₂ h1 h2 k
        calc (π (g₁ * g₂))⁻¹ * z k * π (g₁ * g₂)
            = (π g₂)⁻¹ * ((π g₁)⁻¹ * z k * π g₁) * π g₂ := by simp [mul_assoc]
          _ = (π g₂)⁻¹ * z (k + s₁) * π g₂ := by rw [h1 k]
          _ = z (k + (s₁ + s₂)) := by rw [h2 (k + s₁), add_assoc]
      -- Pair 1: `(a, b)` gives `3 * β = 1` in `Fin 5`:
      have h1_pair : β + β + (-α) + β + α = (1 : Fin 5) := by
        have hw1 : ∀ k, (π (lawTupleStepWord a b))⁻¹ * z k * π (lawTupleStepWord a b) =
            z (k + (β + β + (-α) + β + α)) := by
          dsimp [lawTupleStepWord]; rw [sq]
          exact hsh_mul (hsh_mul (hsh_mul (hsh_mul hβ hβ) (hsh_of hα)) hβ) hα
        have heq := (hw1 0).symm.trans (hstep_all_z a b rfl 0)
        simpa using hdist heq
      -- Pair 2: `(a * b * a⁻¹, a⁻¹)` has `commPlus = c` and `stepWord = a⁻¹ * b⁻¹ * a⁻¹ * b * a⁻¹`,
      -- giving `-α - β - α + β - α = 1`:
      have hcp2 : commPlus (a * b * a⁻¹) a⁻¹ = c := by dsimp [commPlus, c]; group
      have hw2_eq : lawTupleStepWord (a * b * a⁻¹) a⁻¹ = a⁻¹ * b⁻¹ * a⁻¹ * b * a⁻¹ := by
        dsimp [lawTupleStepWord]; rw [sq]; group
      have h2_pair : (-α) + (-β) + (-α) + β + (-α) = (1 : Fin 5) := by
        have hw2 : ∀ k,
            (π (lawTupleStepWord (a * b * a⁻¹) a⁻¹))⁻¹ * z k *
              π (lawTupleStepWord (a * b * a⁻¹) a⁻¹) =
              z (k + ((-α) + (-β) + (-α) + β + (-α))) := by
          rw [hw2_eq]
          exact hsh_mul (hsh_mul (hsh_mul (hsh_mul (hsh_of hα) (hsh_of hβ)) (hsh_of hα)) hβ)
            (hsh_of hα)
        have heq := (hw2 0).symm.trans (hstep_all_z (a * b * a⁻¹) a⁻¹ hcp2 0)
        simpa using hdist heq
      -- Pair 3: `(u * b * u⁻¹, u⁻¹)` for `u = a * b` has `commPlus = c` and
      -- `stepWord = u⁻¹ * b⁻¹ * u⁻¹ * b * u⁻¹`, giving `-3 * (α + β) = 1`:
      let u := a * b
      have hcp3 : commPlus (u * b * u⁻¹) u⁻¹ = c := by dsimp [commPlus, u, c]; group
      have hw3_eq : lawTupleStepWord (u * b * u⁻¹) u⁻¹ = u⁻¹ * b⁻¹ * u⁻¹ * b * u⁻¹ := by
        dsimp [lawTupleStepWord]; rw [sq]; group
      have hu_sh : ∀ k, (π u)⁻¹ * z k * π u = z (k + (α + β)) :=
        hsh_mul hα hβ
      have h3_pair : (-(α + β)) + (-β) + (-(α + β)) + β + (-(α + β)) = (1 : Fin 5) := by
        have hw3 : ∀ k,
            (π (lawTupleStepWord (u * b * u⁻¹) u⁻¹))⁻¹ * z k *
              π (lawTupleStepWord (u * b * u⁻¹) u⁻¹) =
              z (k + ((-(α + β)) + (-β) + (-(α + β)) + β + (-(α + β)))) := by
          rw [hw3_eq]
          exact hsh_mul (hsh_mul (hsh_mul (hsh_mul (hsh_of hu_sh) (hsh_of hβ))
            (hsh_of hu_sh)) hβ) (hsh_of hu_sh)
        have heq := (hw3 0).symm.trans (hstep_all_z (u * b * u⁻¹) u⁻¹ hcp3 0)
        simpa using hdist heq
      -- Arithmetic contradiction in `Fin 5`: `3 β = 1`, `-3 α = 1`, `-3(α + β) = 1`:
      revert h1_pair h2_pair h3_pair
      fin_cases α <;> fin_cases β <;> decide
    -- From `z 0 = z 1`, all `z k` equal `z 0 = π c`, so `π c` is central in `G ⧸ C`:
    have hz_const : ∀ k : Fin 5, z k = z 0 := by
      have h0rel : SuccRel (z 0) (z 0) := by
        have hr := hz_succ 0
        rwa [show (0 : Fin 5) + 1 = 1 from rfl, ← hz01] at hr
      have hz1 : z 1 = z 0 := hz01.symm
      have hz2 : z 2 = z 0 := hSucc_unique (hz1 ▸ hz_succ 1) h0rel
      have hz3 : z 3 = z 0 := hSucc_unique (hz2 ▸ hz_succ 2) h0rel
      have hz4 : z 4 = z 0 := hSucc_unique (hz3 ▸ hz_succ 3) h0rel
      intro k
      fin_cases k
      · rfl
      · exact hz1
      · exact hz2
      · exact hz3
      · exact hz4
    have hc_cent_Q : ∀ q : G ⧸ C, Commute (π c) q := by
      intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective C q
      have hgA : g ∈ A_shift := by rw [hA_shift_top]; trivial
      rcases hgA with ⟨s, hs⟩
      have h0 := hs 0
      rw [hz_const (0 + s), hz0] at h0
      rw [commute_iff_eq]
      calc π c * π g = π g * ((π g)⁻¹ * π c * π g) := by group
        _ = π g * π c := by rw [h0]
    have hγ3_Q : gammaTerm (G ⧸ C) 3 = ⊥ := by
      have htopQ : Subgroup.closure ({π a, π b} : Set (G ⧸ C)) = ⊤ := by
        rw [← Set.image_pair, ← MonoidHom.map_closure, hgen, Subgroup.map_top]
        exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective C)
      have hc_map : commPlus (π a) (π b) = π c := by dsimp [c, commPlus]; simp
      exact comm_center_implies_gamma3_bot (π a) (π b) htopQ (fun q ↦ hc_map ▸ hc_cent_Q q)
    have hγ3_le_C : gammaTerm G 3 ≤ C := by
      intro t ht
      have hmap_γ3 : π t ∈ gammaTerm (G ⧸ C) 3 := by
        rw [← map_gammaTerm_surjective π (QuotientGroup.mk'_surjective C) 3]
        exact ⟨t, ht, rfl⟩
      rw [hγ3_Q, Subgroup.mem_bot] at hmap_γ3
      exact (QuotientGroup.eq_one_iff _).mp hmap_γ3
    have hγ3_comm_V : ∀ t ∈ gammaTerm G 3, ∀ v ∈ V, Commute t v := by
      intro t ht v hv
      exact ((Subgroup.mem_centralizer_iff.mp (hγ3_le_C ht)) v hv).symm
    have hγ3_comm_N : ∀ t ∈ gammaTerm G 3, ∀ u ∈ N, Commute t u := by
      intro t ht u hu
      refine Subgroup.closure_induction
        (fun v hv ↦ hγ3_comm_V t ht v hv)
        (Commute.one_right t)
        (fun _ _ _ _ ih1 ih2 ↦ ih1.mul_right ih2)
        (fun _ _ ih ↦ ih.inv_right) hu
    -- Now `z 0 = z 1` says `π c = π (a⁻¹ P_1(a, b) a)`, so `(z 0, z 0) ∈ SuccRel`, giving
    -- `paperComm c v = (paperComm c⁻¹ v)⁻¹`, i.e. `[[c, v], c] = 1` for all `v ∈ V`:
    have hV_in_W : V ⊆ (collisionActionW a b : Set G) := by
      intro v hv
      refine ⟨fun t ht ↦ hγ3_comm_V t ht v hv, ?_⟩
      have h00 : SuccRel (π c) (π c) := by
        have hr := hz_succ 0
        rwa [show (0 : Fin 5) + 1 = 1 from rfl, ← hz01, hz0] at hr
      rcases h00 with ⟨u₀, w₀, hu₀, hw₀, hrel₀⟩
      have hu_c : paperComm c v = paperComm u₀ v := ((hπ_eq_iff c u₀).mp hu₀.symm) v hv
      have hw_c : paperComm c⁻¹ v = paperComm w₀⁻¹ v := by
        have hinv : π c⁻¹ = π w₀⁻¹ := by simp [hw₀]
        exact ((hπ_eq_iff c⁻¹ w₀⁻¹).mp hinv) v hv
      have hcv_eq : paperComm c v = (paperComm c⁻¹ v)⁻¹ := by
        rw [hu_c, hw_c, hrel₀ v hv]
      rw [paperComm_eq_one_iff_commute, commute_iff_eq]
      calc paperComm c v * c
          = (paperComm c⁻¹ v)⁻¹ * c := by rw [hcv_eq]
        _ = c * paperComm c v := by dsimp [paperComm, paperConj]; group
    have hN_le_W : N ≤ collisionActionW a b := by
      dsimp [N]
      rw [Subgroup.closure_le]
      exact hV_in_W
    exact ⟨hγ3_comm_N, fun u hu ↦ (hN_le_W hu).2⟩
  refine ⟨⟨fun h1 x y v hv ↦ h1 x y v (Subgroup.subset_closure hv) i₀ j₀,
    fun h2 ↦ h3_to_1 (h2_to_3 h2)⟩,
    ⟨h2_to_3, fun h3 x y v hv ↦ h3_to_1 h3 x y v (Subgroup.subset_closure hv) i₀ j₀⟩⟩

end PentagonAndCollisionAction


/-! ## Section 2: `SingleInput.md` §§1 & 3 — 18-Base-Pair Descent & 4-Coordinate Refinement -/

/-- Three `(x, y) ↦ (commPlus x y, y)` iterates starting from `(x, y)`. -/
def threeIterates {G : Type*} [Group G] (x y : G) : List (G × G) :=
  [(x, y), (commPlus x y, y), (commPlus (commPlus x y) y, y)]

/-- Sharpened `12` base pairs (`3` mark pairs + `3 × 3` iterate chains on `(c, a)`, `(c, b)`,
`(c, a * b)`), omitting `threeIterates a c` and `threeIterates b c` from `SingleInput.md` §1. -/
def twelveBasePairs {G : Type*} [Group G] (a b : G) : List (G × G) :=
  let c := commPlus a b
  [(a, b), (a⁻¹, b), (b, a)] ++
    threeIterates c a ++
    threeIterates c b ++
    threeIterates c (a * b)

/-- Explicit `18` base pairs of `SingleInput.md` §1 (`3` mark pairs + `5 × 3` iterate chains). -/
def eighteenBasePairs {G : Type*} [Group G] (a b : G) : List (G × G) :=
  let c := commPlus a b
  [(a, b), (a⁻¹, b), (b, a)] ++
    threeIterates a c ++
    threeIterates b c ++
    threeIterates c a ++
    threeIterates c b ++
    threeIterates c (a * b)

/-- Defect normal subgroup `D = ⟨[γ_3(G), N], [[c, u], c] (u ∈ N)⟩^G` of `SingleInput.md`. -/
def singleInputDefect {G : Type*} [Group G] (a b : G) (N : Subgroup G) : Subgroup G :=
  let c := commPlus a b
  Subgroup.normalClosure
    ({z : G | ∃ t ∈ gammaTerm G 3, ∃ u ∈ N, z = paperComm t u} ∪
      {z : G | ∃ u ∈ N, z = paperComm (paperComm c u) c})

instance singleInputDefect_normal {G : Type*} [Group G] (a b : G) (N : Subgroup G) :
    (singleInputDefect a b N).Normal := by
  unfold singleInputDefect
  infer_instance

/-- Wrapper equipping a central subgroup `D ≤ G` with a global `CommGroup` instance. -/
structure CentralSubgroupElem {G : Type*} [Group G] (D : Subgroup G)
    (_hcent : ∀ d ∈ D, ∀ g : G, Commute d g) where
  val : ↥D

instance centralSubgroupElem_commGroup {G : Type*} [Group G] (D : Subgroup G)
    (hcent : ∀ d ∈ D, ∀ g : G, Commute d g) :
    CommGroup (CentralSubgroupElem D hcent) where
  mul a b := ⟨a.val * b.val⟩
  one := ⟨1⟩
  inv a := ⟨a.val⁻¹⟩
  mul_assoc a b c := congrArg CentralSubgroupElem.mk (mul_assoc a.val b.val c.val)
  one_mul a := congrArg CentralSubgroupElem.mk (one_mul a.val)
  mul_one a := congrArg CentralSubgroupElem.mk (mul_one a.val)
  inv_mul_cancel a := congrArg CentralSubgroupElem.mk (inv_mul_cancel a.val)
  mul_comm a b :=
    congrArg CentralSubgroupElem.mk (Subtype.ext (hcent a.val.1 a.val.2 b.val.1).eq)

section SingleInputFormalization

private lemma nat_card_lt_of_surjective_not_injective {A B : Type*} [Finite A] [Finite B]
    (f : A → B) (hsurj : Function.Surjective f) (hninj : ¬ Function.Injective f) :
    Nat.card B < Nat.card A := by
  have _ : Fintype A := Fintype.ofFinite A
  have _ : Fintype B := Fintype.ofFinite B
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hle : Fintype.card B ≤ Fintype.card A := Fintype.card_le_of_surjective f hsurj
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, heq.symm⟩
  exact hninj hbij.1

private lemma eq_one_of_sq_eq_one_exp_five {G : Type*} [Group G] (h5 : IsExponentFive G)
    {g : G} (h2 : g ^ 2 = 1) :
    g = 1 := by
  calc g = (g ^ 2) ^ 3 * (g ^ 5)⁻¹ := by
        rw [← pow_mul, show 2 * 3 = 5 + 1 from rfl, pow_add, pow_one]; group
    _ = 1 := by rw [h2, h5 g]; group

private lemma gammaTerm_succ_le {G : Type*} [Group G] (n : ℕ) :
    gammaTerm G (n + 2) ≤ gammaTerm G (n + 1) := by
  dsimp [gammaTerm]
  rw [Subgroup.commutator_le]
  intro t ht g _
  have hc : g * t⁻¹ * g⁻¹ ∈ gammaTerm G (n + 1) :=
    (gammaTerm_normal G (n + 1)).conj_mem _ ((gammaTerm G (n + 1)).inv_mem ht) g
  simpa [commutatorElement_def, mul_assoc] using (gammaTerm G (n + 1)).mul_mem ht hc

/-- **Kostrikin-Free Finite `5`-Group Commutator Collapse:** In any group `G` of exponent dividing
`5`, every finite normal subgroup `M ≤ G` satisfying `⁅M, (⊤ : Subgroup G)⁆ = M` equals `⊥`. -/
theorem finite_normal_eq_commutator_top_eq_bot {G : Type*} [Group G] (h5 : IsExponentFive G)
    (M : Subgroup G) [hM_norm : M.Normal] [hM_fin : Finite ↥M]
    (hcomm : ⁅M, (⊤ : Subgroup G)⁆ = M) :
    M = ⊥ := by
  have haux :
      ∀ (n : ℕ) {H : Type _} [Group H], IsExponentFive H →
        ∀ (K : Subgroup H), K.Normal → Finite ↥K → Nat.card ↥K ≤ n →
          ⁅K, (⊤ : Subgroup H)⁆ = K → K = ⊥ := by
    intro n
    induction n with
    | zero =>
      intro H _ _ K _ hK_fin hle _
      have hpos : 0 < Nat.card ↥K := @Nat.card_pos ↥K _ hK_fin
      omega
    | succ n ih =>
      intro H _ h5H K hK_norm hK_fin hle hK_comm
      have _ : K.Normal := hK_norm
      have _ : Finite ↥K := hK_fin
      by_cases hK_bot : K = ⊥
      · exact hK_bot
      · exfalso
        have hex_ne : ∃ k ∈ K, k ≠ 1 := by
          by_contra hall
          push Not at hall
          apply hK_bot
          rw [eq_bot_iff]
          intro k hk
          exact Subgroup.mem_bot.mpr (hall k hk)
        obtain ⟨k₀, hk₀, hk₀_ne⟩ := hex_ne
        have _ : Nontrivial ↥K :=
          ⟨⟨1, ⟨k₀, hk₀⟩, fun h ↦ hk₀_ne (congrArg Subtype.val h.symm)⟩⟩
        have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
        let φ : H →* MulAut ↥K := MulAut.conjNormal
        have hAut_fin : Finite (MulAut ↥K) :=
          Finite.of_injective (fun α : MulAut ↥K ↦ (α : ↥K → ↥K))
            (fun _ _ h ↦ MulEquiv.ext (congrFun h))
        let P₀ := H ⧸ φ.ker
        have _ : Finite P₀ :=
          @Finite.of_injective _ _ hAut_fin (QuotientGroup.kerLift φ)
            (QuotientGroup.kerLift_injective φ)
        have pP₀ : IsPGroup 5 P₀ := by
          intro q
          obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective φ.ker q
          refine ⟨1, ?_⟩
          rw [pow_one, ← map_pow, h5H g, map_one]
        have pK : IsPGroup 5 ↥K := fun x ↦
          ⟨1, by rw [pow_one]; exact Subtype.ext (h5H x.1)⟩
        have hdvd : 5 ∣ Nat.card ↥K := by
          obtain ⟨m, hm, heq⟩ := pK.nontrivial_iff_card.mp inferInstance
          rw [heq]
          exact dvd_pow_self 5 hm.ne'
        let actHom : P₀ →* MulAut ↥K := QuotientGroup.kerLift φ
        let pAct : MulAction P₀ ↥K := MulAction.compHom ↥K actHom
        have hfix1 : (1 : ↥K) ∈ @MulAction.fixedPoints P₀ ↥K _ pAct :=
          fun q ↦ map_one (actHom q)
        obtain ⟨z, hz_fix, hz_ne_symm⟩ :=
          @IsPGroup.exists_fixed_point_of_prime_dvd_card_of_fixed_point
            5 P₀ _ pP₀ ⟨Nat.prime_five⟩ ↥K pAct hK_fin hdvd (1 : ↥K) hfix1
        have hz_ne : z ≠ 1 := hz_ne_symm.symm
        have hz_cent : ∀ g : H, Commute g z.1 := by
          intro g
          have h1 := hz_fix (QuotientGroup.mk' φ.ker g)
          have h2 : g * z.1 * g⁻¹ = z.1 := congrArg Subtype.val h1
          rw [commute_iff_eq]
          calc g * z.1 = (g * z.1 * g⁻¹) * g := by group
            _ = z.1 * g := by rw [h2]
        let Z₁ : Subgroup H :=
          { carrier := {u : H | u ∈ K ∧ ∀ g : H, Commute g u}
            one_mem' := ⟨K.one_mem, fun g ↦ Commute.one_right g⟩
            mul_mem' := fun ⟨h1, c1⟩ ⟨h2, c2⟩ ↦
              ⟨K.mul_mem h1 h2, fun g ↦ (c1 g).mul_right (c2 g)⟩
            inv_mem' := fun ⟨h1, c1⟩ ↦
              ⟨K.inv_mem h1, fun g ↦ (c1 g).inv_right⟩ }
        have hZ₁_norm : Z₁.Normal := by
          refine ⟨fun u ⟨huK, hcu⟩ g ↦ ?_⟩
          have hgu : g * u * g⁻¹ = u := by
            calc g * u * g⁻¹ = (g * u) * g⁻¹ := by group
              _ = (u * g) * g⁻¹ := by rw [(hcu g).eq]
              _ = u := by group
          rw [hgu]
          exact ⟨huK, hcu⟩
        have _ : Z₁.Normal := hZ₁_norm
        let H' := H ⧸ Z₁
        let π₁ : H →* H' := QuotientGroup.mk' Z₁
        have hπ₁_surj : Function.Surjective π₁ := QuotientGroup.mk'_surjective Z₁
        have h5H' : IsExponentFive H' := by
          intro q
          obtain ⟨g, rfl⟩ := hπ₁_surj q
          rw [← map_pow, h5H g, map_one]
        let K' : Subgroup H' := K.map π₁
        have hK'_norm : K'.Normal := by
          refine ⟨?_⟩
          rintro _ ⟨x, hx, rfl⟩ q
          obtain ⟨g, rfl⟩ := hπ₁_surj q
          exact ⟨g * x * g⁻¹, hK_norm.conj_mem x hx g, by simp⟩
        let fK : ↥K → ↥K' := fun x ↦ ⟨π₁ x.1, x.1, x.2, rfl⟩
        have hfK_surj : Function.Surjective fK := by
          rintro ⟨_, x, hxK, rfl⟩
          exact ⟨⟨x, hxK⟩, rfl⟩
        have hK'_fin : Finite ↥K' := Finite.of_surjective fK hfK_surj
        have hfK_ninj : ¬ Function.Injective fK := by
          intro hinj
          have hz_Z₁ : z.1 ∈ Z₁ := ⟨z.2, hz_cent⟩
          have hfz : fK z = fK 1 := by
            apply Subtype.ext
            change π₁ z.1 = π₁ 1
            rw [map_one]
            exact (QuotientGroup.eq_one_iff _).mpr hz_Z₁
          exact hz_ne (hinj hfz)
        have hcard_lt : Nat.card ↥K' < Nat.card ↥K :=
          @nat_card_lt_of_surjective_not_injective ↥K ↥K' hK_fin hK'_fin fK hfK_surj hfK_ninj
        have hK'_comm : ⁅K', (⊤ : Subgroup H')⁆ = K' := by
          have htop_map : (⊤ : Subgroup H).map π₁ = (⊤ : Subgroup H') := by
            rw [Subgroup.map_top]
            exact MonoidHom.range_eq_top.mpr hπ₁_surj
          calc ⁅K', (⊤ : Subgroup H')⁆
              = ⁅K.map π₁, (⊤ : Subgroup H).map π₁⁆ := by rw [htop_map]
            _ = (⁅K, (⊤ : Subgroup H)⁆).map π₁ := (Subgroup.map_commutator K ⊤ π₁).symm
            _ = K' := by rw [hK_comm]
        have hK'_bot : K' = ⊥ :=
          ih h5H' K' hK'_norm hK'_fin (by omega) hK'_comm
        have hK_le_Z₁ : K ≤ Z₁ := by
          intro x hx
          have hmem : π₁ x ∈ K' := ⟨x, hx, rfl⟩
          rw [hK'_bot, Subgroup.mem_bot] at hmem
          exact (QuotientGroup.eq_one_iff _).mp hmem
        have hcomm_bot : ⁅K, (⊤ : Subgroup H)⁆ = ⊥ := by
          rw [eq_bot_iff, Subgroup.commutator_le]
          intro x hx g _
          have hgx := (hK_le_Z₁ hx).2 g
          rw [Subgroup.mem_bot]
          change x * g * x⁻¹ * g⁻¹ = 1
          calc x * g * x⁻¹ * g⁻¹ = (x * g) * x⁻¹ * g⁻¹ := by group
            _ = (g * x) * x⁻¹ * g⁻¹ := by rw [hgx.symm.eq]
            _ = 1 := by group
        rw [hK_comm] at hcomm_bot
        exact hK_bot hcomm_bot
  exact haux (Nat.card ↥M) h5 M hM_norm hM_fin le_rfl hcomm

private lemma five_torsion_norm_sq_zero_sep {A : Type*} [AddCommGroup A]
    (h5A : ∀ z : A, z + z + z + z + z = 0)
    (f : A →+ A) (hf5 : ∀ z : A, f (f (f (f (f z)))) = z)
    (w : A) (_hnorm : w + f w + f (f w) + f (f (f w)) + f (f (f (f w))) = 0)
    (hdd : (w - f w) - f (w - f w) = 0) :
    ∀ i j : Fin 5, i ≠ j →
      homIter f (2 * i.1) w - homIter f (2 * j.1) w =
        ((2 * (j.1 : ℤ) - 2 * (i.1 : ℤ)) • (w - f w)) := by
  let d₁ := w - f w
  have hfw : f w = w - d₁ := by dsimp [d₁]; abel
  have hfd₁ : f d₁ = d₁ := (sub_eq_zero.mp hdd).symm
  have hf2 : f (f w) = w - (d₁ + d₁) := by
    rw [hfw, map_sub, hfw, hfd₁]; abel
  have hf3 : f (f (f w)) = w - (d₁ + d₁ + d₁) := by
    rw [hf2, map_sub, map_add, hfw, hfd₁]; abel
  have h5d : d₁ + d₁ + d₁ + d₁ + d₁ = 0 := h5A d₁
  have hf4 : f (f (f (f w))) = w - (d₁ + d₁ + d₁ + d₁) := by
    rw [hf3, map_sub, map_add, map_add, hfw, hfd₁]; abel
  have hf6 : homIter f 6 w = w - d₁ := by
    change f (f (f (f (f (f w))))) = w - d₁
    rw [hf5 (f w), hfw]
  have hf8 : homIter f 8 w = w - (d₁ + d₁ + d₁) := by
    change f (f (f (f (f (f (f (f w))))))) = w - (d₁ + d₁ + d₁)
    rw [hf5 (f (f (f w))), hf3]
  have heven : ∀ k : Fin 5, homIter f (2 * k.1) w = w - (2 * (k.1 : ℤ)) • d₁ := by
    intro k
    fin_cases k
    · change w = w - (2 * (0 : ℤ)) • d₁
      simp
    · change f (f w) = w - ((2 : ℕ) : ℤ) • d₁
      rw [natCast_zsmul, hf2]
      simp [succ_nsmul]
    · change f (f (f (f w))) = w - ((4 : ℕ) : ℤ) • d₁
      rw [natCast_zsmul, hf4]
      simp [succ_nsmul, add_assoc]
    · change homIter f 6 w = w - ((6 : ℕ) : ℤ) • d₁
      rw [natCast_zsmul, hf6]
      have h6 : (6 : ℕ) • d₁ = (d₁ + d₁ + d₁ + d₁ + d₁) + d₁ := by
        simp [succ_nsmul, add_assoc]
      rw [h6, h5d, zero_add]
    · change homIter f 8 w = w - ((8 : ℕ) : ℤ) • d₁
      rw [natCast_zsmul, hf8]
      have h8 : (8 : ℕ) • d₁ = (d₁ + d₁ + d₁ + d₁ + d₁) + (d₁ + d₁ + d₁) := by
        simp [succ_nsmul, add_assoc]
      rw [h8, h5d, zero_add]
  intro i j _
  rw [heven i, heven j]
  calc (w - (2 * (i.1 : ℤ)) • d₁) - (w - (2 * (j.1 : ℤ)) • d₁)
      = (2 * (j.1 : ℤ)) • d₁ - (2 * (i.1 : ℤ)) • d₁ := by abel
    _ = (2 * (j.1 : ℤ) - 2 * (i.1 : ℤ)) • d₁ := (sub_smul _ _ d₁).symm

private lemma zsmul_unit_mod_five_eq_zero {B : Type*} [AddCommGroup B]
    (h5B : ∀ z : B, z + z + z + z + z = 0)
    (b : B) (i j : Fin 5) (hij : i ≠ j)
    (hz : (2 * (j.1 : ℤ) - 2 * (i.1 : ℤ)) • b = 0) :
    b = 0 := by
  have h5b : (5 : ℤ) • b = 0 := by
    rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, natCast_zsmul]
    simpa [succ_nsmul, add_assoc] using h5B b
  have hex_inv : ∃ m q : ℤ, m * (2 * (j.1 : ℤ) - 2 * (i.1 : ℤ)) = 5 * q + 1 := by
    revert hij
    fin_cases i <;> fin_cases j <;> intro hij
    all_goals
      first
      | exact (hij rfl).elim
      | exact ⟨3, 1, by decide⟩
      | exact ⟨4, 3, by decide⟩
      | exact ⟨1, 1, by decide⟩
      | exact ⟨2, 3, by decide⟩
      | exact ⟨-3, 1, by decide⟩
      | exact ⟨-4, 3, by decide⟩
      | exact ⟨-1, 1, by decide⟩
      | exact ⟨-2, 3, by decide⟩
  obtain ⟨m, q, hmq⟩ := hex_inv
  have hm : m • ((2 * (j.1 : ℤ) - 2 * (i.1 : ℤ)) • b) = m • (0 : B) :=
    congrArg (m • ·) hz
  rw [smul_zero, smul_smul, hmq, add_smul, one_smul, mul_comm 5 q, ← smul_smul, h5b, smul_zero,
    zero_add] at hm
  exact hm

private lemma ep_centralizes_gamma3 {G : Type*} [Group G]
    (D : Subgroup G) (hD_cent : ∀ d ∈ D, ∀ g : G, Commute d g)
    (u : G) (hγ3_D : ∀ t ∈ gammaTerm G 3, paperComm t u ∈ D)
    (hγ4_u : ∀ w ∈ gammaTerm G 4, Commute w u)
    (p : G) :
    ∀ t ∈ gammaTerm G 3, Commute (paperComm p u) t := by
  let Ep := paperComm p u
  have huE_cent : ∀ t' ∈ gammaTerm G 3, Commute (u * Ep * u⁻¹) t' := by
    intro t' ht'
    let w := t'⁻¹ * (p * t' * p⁻¹)
    have hw4 : w ∈ gammaTerm G 4 := by
      have hcm : ⁅t'⁻¹, p⁆ ∈ gammaTerm G 4 :=
        Subgroup.commutator_mem_commutator ((gammaTerm G 3).inv_mem ht') (Subgroup.mem_top p)
      simpa [w, commutatorElement_def, mul_assoc] using hcm
    have hwu : paperComm w u = 1 := (paperComm_eq_one_iff_commute w u).mpr (hγ4_u w hw4)
    have htw : p * t' * p⁻¹ = t' * w := by dsimp [w]; group
    have htu_cent : Commute (paperComm t' u) w := hD_cent _ (hγ3_D t' ht') w
    have htu_p : Commute (paperComm t' u) p := hD_cent _ (hγ3_D t' ht') p
    have hpt_u : paperComm (p * t' * p⁻¹) u = paperComm t' u := by
      rw [htw]
      calc paperComm (t' * w) u
          = (w⁻¹ * (paperComm t' u * w)) * paperComm w u := by
            dsimp [paperComm, paperConj]; group
        _ = (w⁻¹ * (w * paperComm t' u)) * 1 := by rw [htu_cent.eq, hwu]
        _ = paperComm t' u := by group
    have hconj_eq : paperComm t' (p⁻¹ * u * p) = paperComm t' u := by
      calc paperComm t' (p⁻¹ * u * p)
          = p⁻¹ * (paperComm (p * t' * p⁻¹) u * p) := by dsimp [paperComm, paperConj]; group
        _ = p⁻¹ * (paperComm t' u * p) := by rw [hpt_u]
        _ = p⁻¹ * (p * paperComm t' u) := by rw [htu_p.eq]
        _ = paperComm t' u := by group
    dsimp [paperComm, paperConj] at hconj_eq
    have hconj_t : (p⁻¹ * u * p)⁻¹ * t' * (p⁻¹ * u * p) = u⁻¹ * t' * u :=
      mul_left_cancel hconj_eq
    rw [commute_iff_eq]
    calc (u * Ep * u⁻¹) * t'
        = u * ((p⁻¹ * u * p)⁻¹ * t' * (p⁻¹ * u * p)) * (p⁻¹ * u⁻¹ * p) := by
          dsimp [Ep, paperComm, paperConj]; group
      _ = u * (u⁻¹ * t' * u) * (p⁻¹ * u⁻¹ * p) := by rw [hconj_t]
      _ = t' * (u * Ep * u⁻¹) := by dsimp [Ep, paperComm, paperConj]; group
  intro t ht
  have hut : u * t * u⁻¹ ∈ gammaTerm G 3 := (gammaTerm_normal G 3).conj_mem t ht u
  have hc := huE_cent (u * t * u⁻¹) hut
  rw [commute_iff_eq] at hc ⊢
  calc Ep * t = u⁻¹ * ((u * Ep * u⁻¹) * (u * t * u⁻¹)) * u := by group
    _ = u⁻¹ * ((u * t * u⁻¹) * (u * Ep * u⁻¹)) * u := by rw [hc]
    _ = t * Ep := by group

/-- Helper lemma (`CollisionAction.md` §2 eq. (2), `SingleInput.md` §1 eq. (128)): In any group `G`
of exponent dividing `5` with central subgroup `D ≤ G` such that `[γ_3(G), u] ⊆ D` and
`[γ_4(G), u] = 1`, for any pair `(x, y)` whose `p = commPlus x y` satisfies
`Y_p = paperComm (paperComm p u) p ∈ D`, a modified pentagon collision
`modifiedPentagon x y i u = modifiedPentagon x y j u` (`i ≠ j`) forces
`(paperComm (paperComm p y) u) ^ 2 * paperComm (paperComm p u) p = 1`. -/
private lemma central_defect_collision_eq {G : Type*} [Group G] (h5 : IsExponentFive G)
    (D : Subgroup G) (hD_cent : ∀ d ∈ D, ∀ g : G, Commute d g)
    (u : G) (hγ3_D : ∀ t ∈ gammaTerm G 3, paperComm t u ∈ D)
    (hγ4_u : ∀ w ∈ gammaTerm G 4, Commute w u)
    (x y : G) (hY_D : paperComm (paperComm (commPlus x y) u) (commPlus x y) ∈ D)
    (i j : Fin 5) (hij : i ≠ j)
    (hcoll : modifiedPentagon x y i u = modifiedPentagon x y j u) :
    (paperComm (paperComm (commPlus x y) y) u) ^ 2 *
      paperComm (paperComm (commPlus x y) u) (commPlus x y) = 1 := by
  let p := commPlus x y
  have hp2 : p ∈ gammaTerm G 2 := commPlus_mem_gamma2 x y
  let Ep := paperComm p u
  let Yp := paperComm Ep p
  have hYp_cent : ∀ g : G, Commute Yp g := hD_cent Yp hY_D
  have hEp_cent_γ3 : ∀ t ∈ gammaTerm G 3, Commute Ep t :=
    ep_centralizes_gamma3 D hD_cent u hγ3_D hγ4_u p
  let tx := paperComm p x
  let ty := paperComm p y
  have htx3 : tx ∈ gammaTerm G 3 := paperComm_mem_gamma_succ hp2 x
  have hty3 : ty ∈ gammaTerm G 3 := paperComm_mem_gamma_succ hp2 y
  let Xx := paperComm tx u
  let Xy := paperComm ty u
  have hXx_D : Xx ∈ D := hγ3_D tx htx3
  have hXy_D : Xy ∈ D := hγ3_D ty hty3
  have hXx_cent : ∀ g : G, Commute Xx g := hD_cent Xx hXx_D
  have hXy_cent : ∀ g : G, Commute Xy g := hD_cent Xy hXy_D
  -- Compute `pentagonCell x y k` modulo `γ_4(G)` via `G4 = G ⧸ γ_4(G)`:
  have hcell_mod4 : ∀ k : Fin 5, ∃ wk ∈ gammaTerm G 4,
      pentagonCell x y k = p * tx⁻¹ * (ty⁻¹) ^ (2 * k.1) * wk := by
    let G4 := G ⧸ gammaTerm G 4
    let π4 : G →* G4 := QuotientGroup.mk' (gammaTerm G 4)
    have hγ3_cent4 : ∀ t ∈ gammaTerm G 3, ∀ q : G4, Commute (π4 t) q := by
      intro t ht q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (gammaTerm G 4) q
      have hcm : ⁅t, g⁆ ∈ gammaTerm G 4 :=
        Subgroup.commutator_mem_commutator ht (Subgroup.mem_top g)
      have h1 : π4 ⁅t, g⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hcm
      change π4 (t * g * t⁻¹ * g⁻¹) = 1 at h1
      simp only [map_mul, map_inv] at h1
      rw [commute_iff_eq]
      calc π4 t * π4 g = (π4 t * π4 g * (π4 t)⁻¹ * (π4 g)⁻¹) * (π4 g * π4 t) := by group
        _ = π4 g * π4 t := by rw [h1, one_mul]
    have hconj_right4 : ∀ g : G, (π4 g)⁻¹ * π4 p * π4 g = π4 p * π4 (paperComm p g) := by
      intro g
      rw [← map_inv, ← map_mul, ← map_mul, ← map_mul]
      congr 1; dsimp [paperComm, paperConj]; group
    have hconj_left4 : ∀ g : G, π4 (g * p * g⁻¹) = π4 p * (π4 (paperComm p g))⁻¹ := by
      intro g
      have htg3 : paperComm p g ∈ gammaTerm G 3 := paperComm_mem_gamma_succ hp2 g
      have hc := hγ3_cent4 _ htg3 (π4 g)
      have h1 := hconj_right4 g
      have h2 : π4 p = π4 (g * p * g⁻¹) * π4 (paperComm p g) := by
        calc π4 p
            = π4 g * ((π4 g)⁻¹ * π4 p * π4 g) * (π4 g)⁻¹ := by group
          _ = π4 g * (π4 p * π4 (paperComm p g)) * (π4 g)⁻¹ := by rw [h1]
          _ = (π4 g * π4 p * (π4 g)⁻¹) * (π4 g * π4 (paperComm p g) * (π4 g)⁻¹) := by group
          _ = π4 (g * p * g⁻¹) * (π4 (paperComm p g) * π4 g * (π4 g)⁻¹) := by
              rw [hc.symm.eq]; simp only [map_mul, map_inv]
          _ = π4 (g * p * g⁻¹) * π4 (paperComm p g) := by group
      calc π4 (g * p * g⁻¹)
          = (π4 (g * p * g⁻¹) * π4 (paperComm p g)) * (π4 (paperComm p g))⁻¹ := by group
        _ = π4 p * (π4 (paperComm p g))⁻¹ := by rw [← h2]
    have hypow_left4 : ∀ m : ℕ,
        π4 (y ^ m * p * (y ^ m)⁻¹) = π4 p * ((π4 ty)⁻¹) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep : y ^ (m + 1) * p * (y ^ (m + 1))⁻¹ =
            y * (y ^ m * p * (y ^ m)⁻¹) * y⁻¹ := by rw [pow_succ']; group
        rw [hstep, map_mul, map_mul, map_inv, ih]
        have hc := ((hγ3_cent4 ty hty3 (π4 y)).inv_left).pow_left m
        calc π4 y * (π4 p * ((π4 ty)⁻¹) ^ m) * (π4 y)⁻¹
            = (π4 y * π4 p * (π4 y)⁻¹) * (π4 y * ((π4 ty)⁻¹) ^ m * (π4 y)⁻¹) := by group
          _ = π4 (y * p * y⁻¹) * (((π4 ty)⁻¹) ^ m * π4 y * (π4 y)⁻¹) := by
              rw [hc.symm.eq]; simp only [map_mul, map_inv]
          _ = (π4 p * (π4 ty)⁻¹) * ((π4 ty)⁻¹) ^ m := by
              rw [hconj_left4 y]; dsimp only [ty]; group
          _ = π4 p * ((π4 ty)⁻¹) ^ (m + 1) := by rw [pow_succ']; group
    have hypow_right4 : ∀ m : ℕ,
        π4 ((y ^ m)⁻¹ * p * y ^ m) = π4 p * (π4 ty) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep : (y ^ (m + 1))⁻¹ * p * y ^ (m + 1) =
            y⁻¹ * ((y ^ m)⁻¹ * p * y ^ m) * y := by rw [pow_succ']; group
        rw [hstep, map_mul, map_mul, map_inv, ih]
        have hc := (hγ3_cent4 ty hty3 (π4 y)⁻¹).pow_left m
        calc (π4 y)⁻¹ * (π4 p * (π4 ty) ^ m) * π4 y
            = ((π4 y)⁻¹ * π4 p * π4 y) * ((π4 y)⁻¹ * (π4 ty) ^ m * π4 y) := by group
          _ = (π4 p * π4 ty) * ((π4 ty) ^ m * (π4 y)⁻¹ * π4 y) := by
              rw [hconj_right4 y, hc.symm.eq]
          _ = π4 p * (π4 ty) ^ (m + 1) := by rw [pow_succ']; group
    intro k
    let wk := (p * tx⁻¹ * (ty⁻¹) ^ (2 * k.1))⁻¹ * pentagonCell x y k
    refine ⟨wk, ?_, by dsimp [wk]; group⟩
    apply (QuotientGroup.eq_one_iff _).mp
    change π4 wk = 1
    have hcell4 : π4 (pentagonCell x y k) =
        π4 (p * tx⁻¹ * (ty⁻¹) ^ (2 * k.1)) := by
      have hassoc : pentagonCell x y k =
          (y ^ k.1)⁻¹ * (x * (y ^ (3 * k.1) * p * (y ^ (3 * k.1))⁻¹) * x⁻¹) * y ^ k.1 := by
        dsimp [pentagonCell, pentagonConj, p]; group
      rw [hassoc, map_mul, map_mul, map_inv, map_pow]
      have hx_in : π4 (x * (y ^ (3 * k.1) * p * (y ^ (3 * k.1))⁻¹) * x⁻¹) =
          π4 p * (π4 tx)⁻¹ * ((π4 ty)⁻¹) ^ (3 * k.1) := by
        rw [map_mul, map_mul, map_inv, hypow_left4 (3 * k.1)]
        have hc := ((hγ3_cent4 ty hty3 (π4 x)).inv_left).pow_left (3 * k.1)
        calc π4 x * (π4 p * ((π4 ty)⁻¹) ^ (3 * k.1)) * (π4 x)⁻¹
            = (π4 x * π4 p * (π4 x)⁻¹) *
                (π4 x * ((π4 ty)⁻¹) ^ (3 * k.1) * (π4 x)⁻¹) := by group
          _ = π4 (x * p * x⁻¹) * (((π4 ty)⁻¹) ^ (3 * k.1) * π4 x * (π4 x)⁻¹) := by
              rw [hc.symm.eq]; simp only [map_mul, map_inv]
          _ = π4 p * (π4 tx)⁻¹ * ((π4 ty)⁻¹) ^ (3 * k.1) := by
              rw [hconj_left4 x]; dsimp only [tx]; group
      rw [hx_in]
      have hcx_y := ((hγ3_cent4 tx htx3 ((π4 y) ^ k.1)).inv_left)
      have hcy_y := (((hγ3_cent4 ty hty3 ((π4 y) ^ k.1)).inv_left).pow_left (3 * k.1))
      have hcomm_xy : Commute ((π4 tx)⁻¹) ((π4 ty) ^ k.1) :=
        ((hγ3_cent4 tx htx3 (π4 ty)).inv_left).pow_right k.1
      have hpow_cancel : (π4 ty) ^ k.1 * ((π4 ty)⁻¹) ^ (3 * k.1) = ((π4 ty)⁻¹) ^ (2 * k.1) := by
        rw [show 3 * k.1 = k.1 + 2 * k.1 from by omega, pow_add, ← mul_assoc, inv_pow,
          mul_inv_cancel, one_mul]
      calc ((π4 y) ^ k.1)⁻¹ * (π4 p * (π4 tx)⁻¹ * ((π4 ty)⁻¹) ^ (3 * k.1)) * (π4 y) ^ k.1
          = (((π4 y) ^ k.1)⁻¹ * π4 p * (π4 y) ^ k.1) *
              (((π4 y) ^ k.1)⁻¹ * (π4 tx)⁻¹ * (π4 y) ^ k.1) *
              (((π4 y) ^ k.1)⁻¹ * ((π4 ty)⁻¹) ^ (3 * k.1) * (π4 y) ^ k.1) := by group
        _ = (π4 ((y ^ k.1)⁻¹ * p * y ^ k.1)) *
              ((π4 tx)⁻¹ * ((π4 y) ^ k.1)⁻¹ * (π4 y) ^ k.1) *
              (((π4 ty)⁻¹) ^ (3 * k.1) * ((π4 y) ^ k.1)⁻¹ * (π4 y) ^ k.1) := by
            rw [hcx_y.inv_right.symm.eq, hcy_y.inv_right.symm.eq]
            simp only [map_mul, map_inv, map_pow]
        _ = π4 p * ((π4 ty) ^ k.1 * (π4 tx)⁻¹) * ((π4 ty)⁻¹) ^ (3 * k.1) := by
            rw [hypow_right4 k.1]; group
        _ = π4 p * (π4 tx)⁻¹ * ((π4 ty) ^ k.1 * ((π4 ty)⁻¹) ^ (3 * k.1)) := by
            rw [hcomm_xy.symm.eq]; group
        _ = π4 (p * tx⁻¹ * (ty⁻¹) ^ (2 * k.1)) := by
            rw [hpow_cancel]; simp only [map_mul, map_inv, map_pow]
    dsimp [wk]
    rw [map_mul, map_inv, hcell4, inv_mul_cancel]
  -- Deduce `paperComm (pentagonCell x y k) u = Ep * Xx⁻¹ * (Xy⁻¹) ^ (2 * k.1)`:
  have hcomm_mul3 : ∀ t₁ ∈ gammaTerm G 3, ∀ t₂ ∈ gammaTerm G 3,
      paperComm (t₁ * t₂) u = paperComm t₁ u * paperComm t₂ u := by
    intro t₁ ht₁ t₂ _
    have hc : Commute (paperComm t₁ u) t₂ := hD_cent _ (hγ3_D t₁ ht₁) t₂
    calc paperComm (t₁ * t₂) u
        = (t₂⁻¹ * (paperComm t₁ u * t₂)) * paperComm t₂ u := by
          dsimp [paperComm, paperConj]; group
      _ = (t₂⁻¹ * (t₂ * paperComm t₁ u)) * paperComm t₂ u := by rw [hc.eq]
      _ = paperComm t₁ u * paperComm t₂ u := by group
  have hcomm_inv3 : ∀ t ∈ gammaTerm G 3, paperComm t⁻¹ u = (paperComm t u)⁻¹ := by
    intro t ht
    apply mul_left_cancel (a := paperComm t u)
    rw [mul_inv_cancel, ← hcomm_mul3 t ht t⁻¹ ((gammaTerm G 3).inv_mem ht), mul_inv_cancel]
    dsimp [paperComm, paperConj]; group
  have hcomm_pow3 : ∀ t ∈ gammaTerm G 3, ∀ m : ℕ, paperComm (t ^ m) u = (paperComm t u) ^ m := by
    intro t ht m
    induction m with
    | zero => dsimp [paperComm, paperConj]; group
    | succ m ih =>
      rw [pow_succ, hcomm_mul3 _ ((gammaTerm G 3).pow_mem ht m) t ht, ih, pow_succ]
  have hcell_comm : ∀ k : Fin 5,
      paperComm (pentagonCell x y k) u = Ep * Xx⁻¹ * (Xy⁻¹) ^ (2 * k.1) := by
    intro k
    obtain ⟨wk, hwk4, hk_eq⟩ := hcell_mod4 k
    have hwk3 : wk ∈ gammaTerm G 3 := gammaTerm_succ_le 2 hwk4
    let zk := tx⁻¹ * (ty⁻¹) ^ (2 * k.1) * wk
    have hzk3 : zk ∈ gammaTerm G 3 :=
      (gammaTerm G 3).mul_mem
        ((gammaTerm G 3).mul_mem ((gammaTerm G 3).inv_mem htx3)
          ((gammaTerm G 3).pow_mem ((gammaTerm G 3).inv_mem hty3) (2 * k.1))) hwk3
    have hpk_zk : pentagonCell x y k = p * zk := by rw [hk_eq]; dsimp [zk]; group
    have hzk_u : paperComm zk u = Xx⁻¹ * (Xy⁻¹) ^ (2 * k.1) := by
      dsimp [zk]
      rw [hcomm_mul3 _
        ((gammaTerm G 3).mul_mem ((gammaTerm G 3).inv_mem htx3)
          ((gammaTerm G 3).pow_mem ((gammaTerm G 3).inv_mem hty3) (2 * k.1)))
        wk hwk3,
        (paperComm_eq_one_iff_commute wk u).mpr (hγ4_u wk hwk4), mul_one,
        hcomm_mul3 _ ((gammaTerm G 3).inv_mem htx3) _
          ((gammaTerm G 3).pow_mem ((gammaTerm G 3).inv_mem hty3) (2 * k.1)),
        hcomm_inv3 tx htx3,
        hcomm_pow3 ty⁻¹ ((gammaTerm G 3).inv_mem hty3) (2 * k.1),
        hcomm_inv3 ty hty3]
    rw [hpk_zk]
    have hEp_zk : Commute Ep zk := hEp_cent_γ3 zk hzk3
    calc paperComm (p * zk) u
        = (zk⁻¹ * (Ep * zk)) * paperComm zk u := by dsimp [Ep, paperComm, paperConj]; group
      _ = (zk⁻¹ * (zk * Ep)) * (Xx⁻¹ * (Xy⁻¹) ^ (2 * k.1)) := by rw [hEp_zk.eq, hzk_u]
      _ = Ep * Xx⁻¹ * (Xy⁻¹) ^ (2 * k.1) := by group
  -- Each cell `P_m` conjugates `Ep` to `Ep * Yp`:
  have hcell_conj_Ep : ∀ m : Fin 5, paperConj Ep (pentagonCell x y m) = Ep * Yp := by
    intro m
    obtain ⟨wm, hwm4, hm_eq⟩ := hcell_mod4 m
    have hwm3 : wm ∈ gammaTerm G 3 := gammaTerm_succ_le 2 hwm4
    let zm := tx⁻¹ * (ty⁻¹) ^ (2 * m.1) * wm
    have hzm3 : zm ∈ gammaTerm G 3 :=
      (gammaTerm G 3).mul_mem
        ((gammaTerm G 3).mul_mem ((gammaTerm G 3).inv_mem htx3)
          ((gammaTerm G 3).pow_mem ((gammaTerm G 3).inv_mem hty3) (2 * m.1))) hwm3
    have hpm_zm : pentagonCell x y m = p * zm := by rw [hm_eq]; dsimp [zm]; group
    have hEp_zm : Commute Ep zm := hEp_cent_γ3 zm hzm3
    have hYp_zm : Commute Yp zm := hYp_cent zm
    rw [hpm_zm]
    calc paperConj Ep (p * zm)
        = zm⁻¹ * (Ep * Yp * zm) := by dsimp [Yp, paperComm, paperConj]; group
      _ = zm⁻¹ * (zm * (Ep * Yp)) := by rw [(hEp_zm.mul_left hYp_zm).eq]
      _ = Ep * Yp := by group
  have hsuf_conj_Ep : ∀ k : Fin 5, paperConj Ep (pentagonSuffix x y k) = Ep * Yp ^ (4 - k.1) := by
    have hstep_Yp : ∀ (m : Fin 5) (r : ℕ),
        paperConj (Ep * Yp ^ r) (pentagonCell x y m) = Ep * Yp ^ (r + 1) := by
      intro m r
      have hc := ((hYp_cent (pentagonCell x y m)).pow_left r).eq
      calc paperConj (Ep * Yp ^ r) (pentagonCell x y m)
          = paperConj Ep (pentagonCell x y m) *
              ((pentagonCell x y m)⁻¹ * (Yp ^ r * pentagonCell x y m)) := by
            dsimp [paperConj]; group
        _ = (Ep * Yp) * ((pentagonCell x y m)⁻¹ * (pentagonCell x y m * Yp ^ r)) := by
            rw [hcell_conj_Ep m, hc]
        _ = Ep * Yp ^ (r + 1) := by rw [pow_succ']; group
    intro k
    fin_cases k
    · dsimp [pentagonSuffix]
      rw [← paperConj_mul, ← paperConj_mul, ← paperConj_mul,
        hcell_conj_Ep 1, show Ep * Yp = Ep * Yp ^ 1 from by rw [pow_one],
        hstep_Yp 2 1, hstep_Yp 3 2, hstep_Yp 4 3]
    · dsimp [pentagonSuffix]
      rw [← paperConj_mul, ← paperConj_mul,
        hcell_conj_Ep 2, show Ep * Yp = Ep * Yp ^ 1 from by rw [pow_one],
        hstep_Yp 3 1, hstep_Yp 4 2]
    · dsimp [pentagonSuffix]
      rw [← paperConj_mul, hcell_conj_Ep 3, show Ep * Yp = Ep * Yp ^ 1 from by rw [pow_one],
        hstep_Yp 4 1]
    · dsimp [pentagonSuffix]; rw [hcell_conj_Ep 4, pow_one]
    · dsimp [pentagonSuffix, paperConj]; simp
  have hmod_formula : ∀ k : Fin 5,
      (j2Pentagon x y)⁻¹ * modifiedPentagon x y k u =
        Ep * Xx⁻¹ * ((Xy⁻¹) ^ (2 * k.1) * Yp ^ (4 - k.1)) := by
    intro k
    rw [modifiedPentagon_diff_eq, hcell_comm k]
    let S := pentagonSuffix x y k
    have hc_cent : Commute (Xx⁻¹ * (Xy⁻¹) ^ (2 * k.1)) S :=
      ((hXx_cent S).inv_left).mul_left (((hXy_cent S).inv_left).pow_left (2 * k.1))
    have hc_Yp : Commute (Xx⁻¹ * (Xy⁻¹) ^ (2 * k.1)) (Yp ^ (4 - k.1)) :=
      (((hXx_cent Yp).inv_left).mul_left
        (((hXy_cent Yp).inv_left).pow_left (2 * k.1))).pow_right (4 - k.1)
    calc paperConj (Ep * Xx⁻¹ * (Xy⁻¹) ^ (2 * k.1)) S
        = paperConj Ep S * (S⁻¹ * ((Xx⁻¹ * (Xy⁻¹) ^ (2 * k.1)) * S)) := by
          dsimp [paperConj]; group
      _ = (Ep * Yp ^ (4 - k.1)) * (S⁻¹ * (S * (Xx⁻¹ * (Xy⁻¹) ^ (2 * k.1)))) := by
          rw [hsuf_conj_Ep k, hc_cent.eq]
      _ = Ep * (Yp ^ (4 - k.1) * (Xx⁻¹ * (Xy⁻¹) ^ (2 * k.1))) := by group
      _ = Ep * ((Xx⁻¹ * (Xy⁻¹) ^ (2 * k.1)) * Yp ^ (4 - k.1)) := by rw [hc_Yp.symm.eq]
      _ = Ep * Xx⁻¹ * ((Xy⁻¹) ^ (2 * k.1) * Yp ^ (4 - k.1)) := by group
  -- Arrange `i₀.1 < j₀.1` and solve `(Xy⁻¹)^(2 i₀) * Yp^(4 - i₀) = (Xy⁻¹)^(2 j₀) * Yp^(4 - j₀)`:
  have hij_ord : ∃ i₀ j₀ : Fin 5, i₀.1 < j₀.1 ∧
      modifiedPentagon x y i₀ u = modifiedPentagon x y j₀ u := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact ⟨i, j, hlt, hcoll⟩
    · exact ⟨j, i, hgt, hcoll.symm⟩
  obtain ⟨i₀, j₀, hlt, hcoll₀⟩ := hij_ord
  have hdiff := congrArg ((j2Pentagon x y)⁻¹ * ·) hcoll₀
  rw [hmod_formula i₀, hmod_formula j₀] at hdiff
  have htail : (Xy⁻¹) ^ (2 * i₀.1) * Yp ^ (4 - i₀.1) =
      (Xy⁻¹) ^ (2 * j₀.1) * Yp ^ (4 - j₀.1) :=
    mul_left_cancel hdiff
  let d : ℕ := j₀.1 - i₀.1
  have hd_pos : 0 < d ∧ d < 5 := by have := j₀.2; dsimp [d]; omega
  have hj_eq : 2 * j₀.1 = 2 * i₀.1 + 2 * d := by dsimp [d]; omega
  have hi_eq : 4 - i₀.1 = (4 - j₀.1) + d := by have := j₀.2; dsimp [d]; omega
  rw [hj_eq, hi_eq, pow_add, pow_add] at htail
  -- Cancel `(Xy⁻¹)^(2 i₀)` on the left and `Yp^(4 - j₀)` in the middle using centrality:
  have hpow_d : Yp ^ d = (Xy⁻¹) ^ (2 * d) := by
    have h1 : (Xy⁻¹) ^ (2 * i₀.1) * Yp ^ (4 - j₀.1) * Yp ^ d =
        (Xy⁻¹) ^ (2 * i₀.1) * Yp ^ (4 - j₀.1) * (Xy⁻¹) ^ (2 * d) := by
      calc (Xy⁻¹) ^ (2 * i₀.1) * Yp ^ (4 - j₀.1) * Yp ^ d
          = (Xy⁻¹) ^ (2 * i₀.1) * (Yp ^ (4 - j₀.1) * Yp ^ d) := by group
        _ = (Xy⁻¹) ^ (2 * i₀.1) * (Xy⁻¹) ^ (2 * d) * Yp ^ (4 - j₀.1) := htail
        _ = (Xy⁻¹) ^ (2 * i₀.1) * ((Xy⁻¹) ^ (2 * d) * Yp ^ (4 - j₀.1)) := by group
        _ = (Xy⁻¹) ^ (2 * i₀.1) * (Yp ^ (4 - j₀.1) * (Xy⁻¹) ^ (2 * d)) := by
            rw [(((hXy_cent Yp).inv_left).pow_left (2 * d) |>.pow_right (4 - j₀.1)).eq]
        _ = (Xy⁻¹) ^ (2 * i₀.1) * Yp ^ (4 - j₀.1) * (Xy⁻¹) ^ (2 * d) := by group
    exact mul_left_cancel h1
  let Z := Xy ^ 2 * Yp
  have hZ5 : Z ^ 5 = 1 := h5 Z
  have hZd : Z ^ d = 1 := by
    have hc_xy_yp : Commute (Xy ^ 2) Yp := (hXy_cent Yp).pow_left 2
    rw [hc_xy_yp.mul_pow, hpow_d, ← pow_mul, inv_pow, mul_inv_cancel]
  -- Invert `d ∈ {1, 2, 3, 4}` mod `5`:
  have hinv_d : ∃ s q : ℕ, s * d = 5 * q + 1 := by
    have hd14 : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases hd14 with hd | hd | hd | hd
    · exact ⟨1, 0, by rw [hd]⟩
    · exact ⟨3, 1, by rw [hd]⟩
    · exact ⟨2, 1, by rw [hd]⟩
    · exact ⟨4, 3, by rw [hd]⟩
  obtain ⟨s, q, hsq⟩ := hinv_d
  calc Z = Z ^ 1 := (pow_one Z).symm
    _ = (Z ^ 5) ^ q * Z ^ 1 := by rw [hZ5, one_pow, one_mul]
    _ = Z ^ (5 * q + 1) := by rw [← pow_mul, ← pow_add]
    _ = (Z ^ d) ^ s := by rw [← hsq, Nat.mul_comm s d, pow_mul]
    _ = 1 := by rw [hZd, one_pow]

/-- Helper lemma: if `Q` is generated by `aQ, bQ` of exponent dividing `5`, `γ_3(Q)` is abelian,
and `commPlus cQ aQ`, `commPlus cQ bQ`, `commPlus cQ (aQ * bQ)` each commute with their second
entry (`cQ = commPlus aQ bQ`), then `gammaTerm Q 4 = gammaTerm Q 5`. -/
private lemma gamma4_eq_gamma5_of_three_c_chains {Q : Type*} [Group Q] (h5Q : IsExponentFive Q)
    (aQ bQ : Q) (hgen_Q : Subgroup.closure ({aQ, bQ} : Set Q) = ⊤)
    (hγ3Q_abel : ∀ x ∈ gammaTerm Q 3, ∀ y ∈ gammaTerm Q 3, Commute x y)
    (hca_one : commPlus (commPlus (commPlus aQ bQ) aQ) aQ = 1)
    (hcb_one : commPlus (commPlus (commPlus aQ bQ) bQ) bQ = 1)
    (hcab_one : commPlus (commPlus (commPlus aQ bQ) (aQ * bQ)) (aQ * bQ) = 1) :
    gammaTerm Q 4 = gammaTerm Q 5 := by
  apply le_antisymm
  · let Q5 := Q ⧸ gammaTerm Q 5
    let π5 : Q →* Q5 := QuotientGroup.mk' (gammaTerm Q 5)
    have hπ5_surj : Function.Surjective π5 := QuotientGroup.mk'_surjective (gammaTerm Q 5)
    have h5Q5 : IsExponentFive Q5 := by
      intro q; obtain ⟨g, rfl⟩ := hπ5_surj q; rw [← map_pow, h5Q g, map_one]
    let a5 := π5 aQ
    let b5 := π5 bQ
    let c5 := commPlus a5 b5
    have hc5_map : π5 (commPlus aQ bQ) = c5 := by dsimp [c5, commPlus, a5, b5]; simp
    have hgen5 : Subgroup.closure ({a5, b5} : Set Q5) = ⊤ := by
      rw [← Set.image_pair, ← MonoidHom.map_closure, hgen_Q, Subgroup.map_top]
      exact MonoidHom.range_eq_top.mpr hπ5_surj
    have hγ4_cent5 : ∀ z ∈ gammaTerm Q5 4, ∀ q : Q5, Commute z q := by
      intro z hz q
      have hcm : ⁅z, q⁆ ∈ gammaTerm Q5 5 :=
        Subgroup.commutator_mem_commutator hz (Subgroup.mem_top q)
      have h5_bot : gammaTerm Q5 5 = ⊥ := by
        rw [← map_gammaTerm_surjective π5 hπ5_surj 5, eq_bot_iff]
        rintro _ ⟨x, hx, rfl⟩
        exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff _).mpr hx)
      rw [h5_bot, Subgroup.mem_bot] at hcm
      change z * q * z⁻¹ * q⁻¹ = 1 at hcm
      rw [commute_iff_eq]
      calc z * q = (z * q * z⁻¹ * q⁻¹) * (q * z) := by group
        _ = q * z := by rw [hcm, one_mul]
    have hγ3_abel5 : ∀ x ∈ gammaTerm Q5 3, ∀ y ∈ gammaTerm Q5 3, Commute x y := by
      rw [← map_gammaTerm_surjective π5 hπ5_surj 3]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact (hγ3Q_abel x hx y hy).map π5
    let ua := commPlus c5 a5
    let ub := commPlus c5 b5
    have hua3 : ua ∈ gammaTerm Q5 3 :=
      Subgroup.commutator_mem_commutator (commPlus_mem_gamma2 a5 b5) (Subgroup.mem_top a5)
    have hub3 : ub ∈ gammaTerm Q5 3 :=
      Subgroup.commutator_mem_commutator (commPlus_mem_gamma2 a5 b5) (Subgroup.mem_top b5)
    have hua_a : Commute ua a5 := by
      have h2 := congrArg π5 hca_one
      rw [map_one] at h2
      have hmap : π5 (commPlus (commPlus (commPlus aQ bQ) aQ) aQ) = commPlus ua a5 := by
        dsimp [ua, c5, commPlus, a5, b5]; simp only [map_mul, map_inv]
      rw [hmap] at h2
      dsimp [commPlus] at h2
      rw [commute_iff_eq]
      calc ua * a5 = (ua * a5 * ua⁻¹ * a5⁻¹) * (a5 * ua) := by group
        _ = a5 * ua := by rw [h2, one_mul]
    have hub_b : Commute ub b5 := by
      have h2 := congrArg π5 hcb_one
      rw [map_one] at h2
      have hmap : π5 (commPlus (commPlus (commPlus aQ bQ) bQ) bQ) = commPlus ub b5 := by
        dsimp [ub, c5, commPlus, a5, b5]; simp only [map_mul, map_inv]
      rw [hmap] at h2
      dsimp [commPlus] at h2
      rw [commute_iff_eq]
      calc ub * b5 = (ub * b5 * ub⁻¹ * b5⁻¹) * (b5 * ub) := by group
        _ = b5 * ub := by rw [h2, one_mul]
    let zab := commPlus ua b5
    let zba := commPlus ub a5
    have hzab4 : zab ∈ gammaTerm Q5 4 :=
      Subgroup.commutator_mem_commutator hua3 (Subgroup.mem_top b5)
    have hzba4 : zba ∈ gammaTerm Q5 4 :=
      Subgroup.commutator_mem_commutator hub3 (Subgroup.mem_top a5)
    have ha_c : a5 * c5 * a5⁻¹ = ua⁻¹ * c5 := by dsimp [ua, commPlus]; group
    have hb_c : b5 * c5 * b5⁻¹ = ub⁻¹ * c5 := by dsimp [ub, commPlus]; group
    have ha_inv_c : a5⁻¹ * c5 * a5 = ua * c5 := by
      have h1 : a5 * (ua * c5) * a5⁻¹ = c5 := by
        calc a5 * (ua * c5) * a5⁻¹ = (a5 * ua) * c5 * a5⁻¹ := by group
          _ = (ua * a5) * c5 * a5⁻¹ := by rw [hua_a.symm.eq]
          _ = ua * (a5 * c5 * a5⁻¹) := by group
          _ = c5 := by rw [ha_c]; group
      calc a5⁻¹ * c5 * a5 = a5⁻¹ * (a5 * (ua * c5) * a5⁻¹) * a5 := by rw [h1]
        _ = ua * c5 := by group
    have hb_inv_c : b5⁻¹ * c5 * b5 = ub * c5 := by
      have h1 : b5 * (ub * c5) * b5⁻¹ = c5 := by
        calc b5 * (ub * c5) * b5⁻¹ = (b5 * ub) * c5 * b5⁻¹ := by group
          _ = (ub * b5) * c5 * b5⁻¹ := by rw [hub_b.symm.eq]
          _ = ub * (b5 * c5 * b5⁻¹) := by group
          _ = c5 := by rw [hb_c]; group
      calc b5⁻¹ * c5 * b5 = b5⁻¹ * (b5 * (ub * c5) * b5⁻¹) * b5 := by rw [h1]
        _ = ub * c5 := by group
    have hb_ua : b5 * ua * b5⁻¹ = zab⁻¹ * ua := by dsimp [zab, commPlus]; group
    have ha_ub : a5 * ub * a5⁻¹ = zba⁻¹ * ub := by dsimp [zba, commPlus]; group
    have ha_inv_ub : a5⁻¹ * ub * a5 = zba * ub := by
      have hc := hγ4_cent5 zba hzba4 a5
      have h1 : a5 * (zba * ub) * a5⁻¹ = ub := by
        calc a5 * (zba * ub) * a5⁻¹ = (a5 * zba) * ub * a5⁻¹ := by group
          _ = zba * (a5 * ub * a5⁻¹) := by rw [hc.symm.eq]; group
          _ = ub := by rw [ha_ub]; group
      calc a5⁻¹ * ub * a5 = a5⁻¹ * (a5 * (zba * ub) * a5⁻¹) * a5 := by rw [h1]
        _ = zba * ub := by group
    have ha_ua : a5 * ua * a5⁻¹ = ua := by
      calc a5 * ua * a5⁻¹ = (ua * a5) * a5⁻¹ := by rw [hua_a.symm.eq]
        _ = ua := by group
    have hb_ub : b5 * ub * b5⁻¹ = ub := by
      calc b5 * ub * b5⁻¹ = (ub * b5) * b5⁻¹ := by rw [hub_b.symm.eq]
        _ = ub := by group
    have hjacobi : zba * zab⁻¹ = 1 := by
      have hub_ua : Commute ub ua := hγ3_abel5 ub hub3 ua hua3
      have hc_zba_b : Commute zba b5 := hγ4_cent5 zba hzba4 b5
      have hc_zba_a : Commute zba a5 := hγ4_cent5 zba hzba4 a5
      have hc_zab_ub : Commute zab⁻¹ ub := (hγ4_cent5 zab hzab4 ub).inv_left
      have hc_zab_a : Commute zab⁻¹ a5 := (hγ4_cent5 zab hzab4 a5).inv_left
      have hstep_b : b5 * ((zba * ub) * (ua * c5)) * b5⁻¹ = zba * zab⁻¹ * ua * c5 := by
        calc b5 * ((zba * ub) * (ua * c5)) * b5⁻¹
            = (b5 * zba * b5⁻¹) * (b5 * ub * b5⁻¹) * (b5 * ua * b5⁻¹) *
                (b5 * c5 * b5⁻¹) := by group
          _ = (zba * b5 * b5⁻¹) * ub * (zab⁻¹ * ua) * (ub⁻¹ * c5) := by
              rw [hc_zba_b.symm.eq, hb_ub, hb_ua, hb_c]
          _ = zba * ((ub * zab⁻¹) * ua * ub⁻¹) * c5 := by group
          _ = zba * (zab⁻¹ * (ub * ua) * ub⁻¹) * c5 := by rw [hc_zab_ub.symm.eq]; group
          _ = zba * zab⁻¹ * ua * c5 := by rw [hub_ua.eq]; group
      have hconj_c5 : c5 * c5 * c5⁻¹ = zba * zab⁻¹ * c5 := by
        calc c5 * c5 * c5⁻¹
            = a5 * (b5 * (a5⁻¹ * (b5⁻¹ * c5 * b5) * a5) * b5⁻¹) * a5⁻¹ := by
              dsimp [c5, commPlus]; group
          _ = a5 * (b5 * ((a5⁻¹ * ub * a5) * (a5⁻¹ * c5 * a5)) * b5⁻¹) * a5⁻¹ := by
              rw [hb_inv_c]; group
          _ = a5 * (b5 * ((zba * ub) * (ua * c5)) * b5⁻¹) * a5⁻¹ := by
              rw [ha_inv_ub, ha_inv_c]
          _ = (a5 * zba * a5⁻¹) * (a5 * zab⁻¹ * a5⁻¹) * (a5 * ua * a5⁻¹) *
                (a5 * c5 * a5⁻¹) := by rw [hstep_b]; group
          _ = (zba * a5 * a5⁻¹) * (zab⁻¹ * a5 * a5⁻¹) * ua * (ua⁻¹ * c5) := by
              rw [hc_zba_a.symm.eq, hc_zab_a.symm.eq, ha_ua, ha_c]
          _ = zba * zab⁻¹ * c5 := by group
      have hlhs : c5 * c5 * c5⁻¹ = c5 := by group
      rw [hlhs] at hconj_c5
      calc zba * zab⁻¹ = (zba * zab⁻¹ * c5) * c5⁻¹ := by group
        _ = c5 * c5⁻¹ := by rw [← hconj_c5]
        _ = 1 := by group
    have hcab_eq : zab⁻¹ * zba⁻¹ = 1 := by
      let uab := commPlus c5 (a5 * b5)
      have huab_comm : (a5 * b5) * uab * (a5 * b5)⁻¹ = uab := by
        have h2 := congrArg π5 hcab_one
        rw [map_one] at h2
        have hmap : π5 (commPlus (commPlus (commPlus aQ bQ) (aQ * bQ)) (aQ * bQ)) =
            commPlus uab (a5 * b5) := by
          dsimp [uab, c5, commPlus, a5, b5]; simp only [map_mul, map_inv]
        rw [hmap] at h2
        dsimp [commPlus] at h2
        calc (a5 * b5) * uab * (a5 * b5)⁻¹
            = (uab * (a5 * b5) * uab⁻¹ * (a5 * b5)⁻¹)⁻¹ * uab := by group
          _ = uab := by rw [h2, inv_one, one_mul]
      have hab_c : (a5 * b5) * c5 * (a5 * b5)⁻¹ = zba * ub⁻¹ * ua⁻¹ * c5 := by
        have hc_zba_ub : Commute zba ub⁻¹ := (hγ4_cent5 zba hzba4 ub).inv_right
        calc (a5 * b5) * c5 * (a5 * b5)⁻¹
            = a5 * (b5 * c5 * b5⁻¹) * a5⁻¹ := by group
          _ = (a5 * ub * a5⁻¹)⁻¹ * (a5 * c5 * a5⁻¹) := by rw [hb_c]; group
          _ = (zba⁻¹ * ub)⁻¹ * (ua⁻¹ * c5) := by rw [ha_ub, ha_c]
          _ = (ub⁻¹ * zba) * (ua⁻¹ * c5) := by group
          _ = zba * ub⁻¹ * ua⁻¹ * c5 := by rw [hc_zba_ub.symm.eq]; group
      have huab_val : uab = zba⁻¹ * ua * ub := by
        have hc_zba_ua : Commute zba⁻¹ ua := (hγ4_cent5 zba hzba4 ua).inv_left
        calc uab = c5 * ((a5 * b5) * c5 * (a5 * b5)⁻¹)⁻¹ := by dsimp [uab, commPlus]; group
          _ = c5 * (c5⁻¹ * ua * ub * zba⁻¹) := by rw [hab_c]; group
          _ = ua * (ub * zba⁻¹) := by group
          _ = (ua * zba⁻¹) * ub := by
              rw [(hγ4_cent5 zba hzba4 ub).inv_left.symm.eq]; group
          _ = zba⁻¹ * ua * ub := by rw [hc_zba_ua.symm.eq]
      have hab_uab : (a5 * b5) * uab * (a5 * b5)⁻¹ = zba⁻¹ * (zab⁻¹ * zba⁻¹) * ua * ub := by
        have hc1 : Commute zba⁻¹ b5 := (hγ4_cent5 zba hzba4 b5).inv_left
        have hc2 : Commute zba⁻¹ a5 := (hγ4_cent5 zba hzba4 a5).inv_left
        have hc3 : Commute zab⁻¹ a5 := (hγ4_cent5 zab hzab4 a5).inv_left
        have hc4 : Commute zba⁻¹ ua := (hγ4_cent5 zba hzba4 ua).inv_left
        have hb_step : b5 * uab * b5⁻¹ = zba⁻¹ * zab⁻¹ * ua * ub := by
          rw [huab_val]
          calc b5 * (zba⁻¹ * ua * ub) * b5⁻¹
              = (b5 * zba⁻¹ * b5⁻¹) * (b5 * ua * b5⁻¹) * (b5 * ub * b5⁻¹) := by group
            _ = (zba⁻¹ * b5 * b5⁻¹) * (zab⁻¹ * ua) * ub := by
                rw [hc1.symm.eq, hb_ua, hb_ub]
            _ = zba⁻¹ * zab⁻¹ * ua * ub := by group
        calc (a5 * b5) * uab * (a5 * b5)⁻¹
            = a5 * (b5 * uab * b5⁻¹) * a5⁻¹ := by group
          _ = (a5 * zba⁻¹ * a5⁻¹) * (a5 * zab⁻¹ * a5⁻¹) * (a5 * ua * a5⁻¹) *
                (a5 * ub * a5⁻¹) := by rw [hb_step]; group
          _ = (zba⁻¹ * a5 * a5⁻¹) * (zab⁻¹ * a5 * a5⁻¹) * ua * (zba⁻¹ * ub) := by
              rw [hc2.symm.eq, hc3.symm.eq, ha_ua, ha_ub]
          _ = zba⁻¹ * zab⁻¹ * (ua * zba⁻¹) * ub := by group
          _ = zba⁻¹ * (zab⁻¹ * zba⁻¹) * ua * ub := by rw [hc4.symm.eq]; group
      rw [hab_uab, huab_val] at huab_comm
      calc zab⁻¹ * zba⁻¹
          = zba * (zba⁻¹ * (zab⁻¹ * zba⁻¹) * ua * ub) * (ua * ub)⁻¹ := by group
        _ = zba * (zba⁻¹ * ua * ub) * (ua * ub)⁻¹ := by rw [huab_comm]
        _ = 1 := by group
    have hzab_eq_zba : zab = zba := by
      calc zab = (zba * zab⁻¹)⁻¹ * zba := by group
        _ = zba := by rw [hjacobi]; group
    have hzab_one : zab = 1 := by
      have hsq : (zab⁻¹) ^ 2 = 1 := by
        rw [pow_two]
        rwa [← hzab_eq_zba] at hcab_eq
      exact inv_eq_one.mp (eq_one_of_sq_eq_one_exp_five h5Q5 hsq)
    have hzba_one : zba = 1 := hzab_eq_zba.symm.trans hzab_one
    let Z5 : Subgroup Q5 := Subgroup.center Q5
    have hua_b : Commute ua b5 := by
      dsimp [zab, commPlus] at hzab_one
      rw [commute_iff_eq]
      calc ua * b5 = (ua * b5 * ua⁻¹ * b5⁻¹) * (b5 * ua) := by group
        _ = b5 * ua := by rw [hzab_one, one_mul]
    have hub_a : Commute ub a5 := by
      dsimp [zba, commPlus] at hzba_one
      rw [commute_iff_eq]
      calc ub * a5 = (ub * a5 * ub⁻¹ * a5⁻¹) * (a5 * ub) := by group
        _ = a5 * ub := by rw [hzba_one, one_mul]
    have hua_Z5 : ua ∈ Z5 := by
      rw [Subgroup.mem_center_iff]
      intro q
      have hq : q ∈ Subgroup.closure ({a5, b5} : Set Q5) := by rw [hgen5]; trivial
      have hcm : Commute ua q := Subgroup.closure_induction
        (fun z hz ↦ by
          rcases Set.mem_insert_iff.mp hz with rfl | hz'
          · exact hua_a
          · obtain rfl := Set.mem_singleton_iff.mp hz'; exact hua_b)
        (Commute.one_right ua) (fun _ _ _ _ h1 h2 ↦ h1.mul_right h2)
        (fun _ _ h1 ↦ h1.inv_right) hq
      exact hcm.symm.eq
    have hub_Z5 : ub ∈ Z5 := by
      rw [Subgroup.mem_center_iff]
      intro q
      have hq : q ∈ Subgroup.closure ({a5, b5} : Set Q5) := by rw [hgen5]; trivial
      have hcm : Commute ub q := Subgroup.closure_induction
        (fun z hz ↦ by
          rcases Set.mem_insert_iff.mp hz with rfl | hz'
          · exact hub_a
          · obtain rfl := Set.mem_singleton_iff.mp hz'; exact hub_b)
        (Commute.one_right ub) (fun _ _ _ _ h1 h2 ↦ h1.mul_right h2)
        (fun _ _ h1 ↦ h1.inv_right) hq
      exact hcm.symm.eq
    let πZ5 : Q5 →* (Q5 ⧸ Z5) := QuotientGroup.mk' Z5
    have hc5_a_Z5 : Commute (πZ5 c5) (πZ5 a5) := by
      have h1 : πZ5 ua = 1 := (QuotientGroup.eq_one_iff _).mpr hua_Z5
      dsimp [ua, commPlus] at h1; simp only [map_mul, map_inv] at h1
      rw [commute_iff_eq]
      calc πZ5 c5 * πZ5 a5
          = (πZ5 c5 * πZ5 a5 * (πZ5 c5)⁻¹ * (πZ5 a5)⁻¹) * (πZ5 a5 * πZ5 c5) := by group
        _ = πZ5 a5 * πZ5 c5 := by rw [h1, one_mul]
    have hc5_b_Z5 : Commute (πZ5 c5) (πZ5 b5) := by
      have h1 : πZ5 ub = 1 := (QuotientGroup.eq_one_iff _).mpr hub_Z5
      dsimp [ub, commPlus] at h1; simp only [map_mul, map_inv] at h1
      rw [commute_iff_eq]
      calc πZ5 c5 * πZ5 b5
          = (πZ5 c5 * πZ5 b5 * (πZ5 c5)⁻¹ * (πZ5 b5)⁻¹) * (πZ5 b5 * πZ5 c5) := by group
        _ = πZ5 b5 * πZ5 c5 := by rw [h1, one_mul]
    have htopZ5 : Subgroup.closure ({πZ5 a5, πZ5 b5} : Set (Q5 ⧸ Z5)) = ⊤ := by
      rw [← Set.image_pair, ← MonoidHom.map_closure, hgen5, Subgroup.map_top]
      exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective Z5)
    let Z5' : Subgroup (Q5 ⧸ Z5) := Subgroup.center (Q5 ⧸ Z5)
    have hc5_Z5' : πZ5 c5 ∈ Z5' := by
      rw [Subgroup.mem_center_iff]
      intro q
      have hq : q ∈ Subgroup.closure ({πZ5 a5, πZ5 b5} : Set (Q5 ⧸ Z5)) := by rw [htopZ5]; trivial
      have hcm : Commute (πZ5 c5) q := Subgroup.closure_induction
        (fun z hz ↦ by
          rcases Set.mem_insert_iff.mp hz with rfl | hz'
          · exact hc5_a_Z5
          · obtain rfl := Set.mem_singleton_iff.mp hz'; exact hc5_b_Z5)
        (Commute.one_right _) (fun _ _ _ _ h1 h2 ↦ h1.mul_right h2)
        (fun _ _ h1 ↦ h1.inv_right) hq
      exact hcm.symm.eq
    let πZ5' : (Q5 ⧸ Z5) →* ((Q5 ⧸ Z5) ⧸ Z5') := QuotientGroup.mk' Z5'
    have hab_Z5' : Commute (πZ5' (πZ5 a5)) (πZ5' (πZ5 b5)) := by
      have h1 : πZ5' (πZ5 c5) = 1 := (QuotientGroup.eq_one_iff _).mpr hc5_Z5'
      dsimp [c5, commPlus] at h1; simp only [map_mul, map_inv] at h1
      rw [commute_iff_eq]
      calc πZ5' (πZ5 a5) * πZ5' (πZ5 b5)
          = (πZ5' (πZ5 a5) * πZ5' (πZ5 b5) * (πZ5' (πZ5 a5))⁻¹ * (πZ5' (πZ5 b5))⁻¹) *
              (πZ5' (πZ5 b5) * πZ5' (πZ5 a5)) := by group
        _ = πZ5' (πZ5 b5) * πZ5' (πZ5 a5) := by rw [h1, one_mul]
    have htopZ5' :
        Subgroup.closure ({πZ5' (πZ5 a5), πZ5' (πZ5 b5)} : Set ((Q5 ⧸ Z5) ⧸ Z5')) = ⊤ := by
      rw [← Set.image_pair, ← MonoidHom.map_closure, htopZ5, Subgroup.map_top]
      exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective Z5')
    have habelZ5' : ∀ q₁ q₂ : (Q5 ⧸ Z5) ⧸ Z5', Commute q₁ q₂ := by
      intro q₁ q₂
      have hq₁ : q₁ ∈ Subgroup.closure ({πZ5' (πZ5 a5), πZ5' (πZ5 b5)} : Set _) := by
        rw [htopZ5']; trivial
      have hq₂ : q₂ ∈ Subgroup.closure ({πZ5' (πZ5 a5), πZ5' (πZ5 b5)} : Set _) := by
        rw [htopZ5']; trivial
      refine Subgroup.closure_induction
        (fun x hx ↦ by
          rcases Set.mem_insert_iff.mp hx with rfl | hx'
          · refine Subgroup.closure_induction
              (fun y hy ↦ by
                rcases Set.mem_insert_iff.mp hy with rfl | hy'
                · exact Commute.refl _
                · obtain rfl := Set.mem_singleton_iff.mp hy'; exact hab_Z5')
              (Commute.one_right _) (fun _ _ _ _ h1 h2 ↦ h1.mul_right h2)
              (fun _ _ h1 ↦ h1.inv_right) hq₂
          · obtain rfl := Set.mem_singleton_iff.mp hx'
            refine Subgroup.closure_induction
              (fun y hy ↦ by
                rcases Set.mem_insert_iff.mp hy with rfl | hy'
                · exact hab_Z5'.symm
                · obtain rfl := Set.mem_singleton_iff.mp hy'; exact Commute.refl _)
              (Commute.one_right _) (fun _ _ _ _ h1 h2 ↦ h1.mul_right h2)
              (fun _ _ h1 ↦ h1.inv_right) hq₂)
        (Commute.one_left q₂) (fun _ _ _ _ h1 h2 ↦ h1.mul_left h2)
        (fun _ _ h1 ↦ h1.inv_left) hq₁
    have hγ2_Z5' : gammaTerm (Q5 ⧸ Z5) 2 ≤ Z5' := by
      dsimp [gammaTerm]; rw [Subgroup.commutator_le]
      intro x _ y _
      apply (QuotientGroup.eq_one_iff _).mp
      change πZ5' (x * y * x⁻¹ * y⁻¹) = 1
      simp only [map_mul, map_inv, (habelZ5' (πZ5' x) (πZ5' y)).eq]; group
    have hγ3_Z5 : gammaTerm Q5 3 ≤ Z5 := by
      intro w hw
      have hw_map : πZ5 w ∈ gammaTerm (Q5 ⧸ Z5) 3 := by
        rw [← map_gammaTerm_surjective πZ5 (QuotientGroup.mk'_surjective Z5) 3]
        exact ⟨w, hw, rfl⟩
      have hγ3_bot : gammaTerm (Q5 ⧸ Z5) 3 = ⊥ := by
        rw [eq_bot_iff]; dsimp [gammaTerm]; rw [Subgroup.commutator_le]
        intro z hz q _
        have hzZ := Subgroup.mem_center_iff.mp (hγ2_Z5' hz) q
        rw [Subgroup.mem_bot]; change z * q * z⁻¹ * q⁻¹ = 1
        calc z * q * z⁻¹ * q⁻¹ = (q * z) * z⁻¹ * q⁻¹ := by rw [← hzZ]
          _ = 1 := by group
      rw [hγ3_bot, Subgroup.mem_bot] at hw_map
      exact (QuotientGroup.eq_one_iff _).mp hw_map
    have hγ4_Q5_bot : gammaTerm Q5 4 = ⊥ := by
      rw [eq_bot_iff]; dsimp [gammaTerm]; rw [Subgroup.commutator_le]
      intro z hz q _
      have hzZ := Subgroup.mem_center_iff.mp (hγ3_Z5 hz) q
      rw [Subgroup.mem_bot]; change z * q * z⁻¹ * q⁻¹ = 1
      calc z * q * z⁻¹ * q⁻¹ = (q * z) * z⁻¹ * q⁻¹ := by rw [← hzZ]
        _ = 1 := by group
    intro w hw
    have hw5 : π5 w ∈ gammaTerm Q5 4 := by
      rw [← map_gammaTerm_surjective π5 hπ5_surj 4]
      exact ⟨w, hw, rfl⟩
    rw [hγ4_Q5_bot, Subgroup.mem_bot] at hw5
    exact (QuotientGroup.eq_one_iff _).mp hw5
  · exact gammaTerm_succ_le 3

/-- Helper lemma: once `[γ_4(Gbar), Vbar] = 1` and `Dbar` is central in `Gbar = ⟨abar, bbar⟩`,
modified pentagon collisions on the `3` mark pairs `(abar, bbar)`, `(abar⁻¹, bbar)`, `(bbar, abar)`
across `Vbar` force `Dbar = ⊥`. -/
private lemma three_mark_pairs_kill_defect {Gbar : Type*} [Group Gbar]
    (h5bar : IsExponentFive Gbar) (abar bbar : Gbar)
    (hgen_bar : Subgroup.closure ({abar, bbar} : Set Gbar) = ⊤)
    (Vbar : Set Gbar) (hVbar_conj : ∀ u ∈ Vbar, ∀ q : Gbar, q⁻¹ * u * q ∈ Vbar)
    (Dbar : Subgroup Gbar) (hDbar_cent : ∀ d ∈ Dbar, ∀ q : Gbar, Commute d q)
    (hdefect_le_Dbar : singleInputDefect abar bbar (Subgroup.closure Vbar) ≤ Dbar)
    (hDbar_le_defect : Dbar ≤ singleInputDefect abar bbar (Subgroup.closure Vbar))
    (hγ4_Vbar : ∀ w ∈ gammaTerm Gbar 4, ∀ u ∈ Vbar, Commute w u)
    (hR1 : ∀ u ∈ Vbar, ∃ i j : Fin 5, i ≠ j ∧
      modifiedPentagon abar bbar i u = modifiedPentagon abar bbar j u)
    (hR2 : ∀ u ∈ Vbar, ∃ i j : Fin 5, i ≠ j ∧
      modifiedPentagon abar⁻¹ bbar i u = modifiedPentagon abar⁻¹ bbar j u)
    (hR3 : ∀ u ∈ Vbar, ∃ i j : Fin 5, i ≠ j ∧
      modifiedPentagon bbar abar i u = modifiedPentagon bbar abar j u) :
    Dbar = ⊥ := by
  let cbar := commPlus abar bbar
  let Nbar := Subgroup.closure Vbar
  have hcomm_in_Dbar : ∀ t ∈ gammaTerm Gbar 3, ∀ u ∈ Nbar, paperComm t u ∈ Dbar :=
    fun t ht u hu ↦ hdefect_le_Dbar (Subgroup.subset_normalClosure (Or.inl ⟨t, ht, u, hu, rfl⟩))
  have hVbar_kills : ∀ u ∈ Vbar,
      paperComm (paperComm cbar u) cbar = 1 ∧
      paperComm (paperComm cbar bbar) u = 1 ∧
      paperComm (paperComm cbar abar) u = 1 := by
    intro u hu
    have huN : u ∈ Nbar := Subgroup.subset_closure hu
    have hγ3_D : ∀ t ∈ gammaTerm Gbar 3, paperComm t u ∈ Dbar :=
      fun t ht ↦ hcomm_in_Dbar t ht u huN
    have hγ4_u : ∀ w ∈ gammaTerm Gbar 4, Commute w u := fun w hw ↦ hγ4_Vbar w hw u hu
    let E := paperComm cbar u
    let Y₀ := paperComm E cbar
    have hY₀_D : Y₀ ∈ Dbar :=
      hdefect_le_Dbar (Subgroup.subset_normalClosure (Or.inr ⟨u, huN, rfl⟩))
    have hY₀_cent : ∀ g : Gbar, Commute Y₀ g := hDbar_cent Y₀ hY₀_D
    let X₀ := paperComm (paperComm cbar bbar) u
    let Xa := paperComm (paperComm cbar abar) u
    have hX₀_D : X₀ ∈ Dbar :=
      hγ3_D _ (paperComm_mem_gamma_succ (commPlus_mem_gamma2 abar bbar) bbar)
    obtain ⟨i1, j1, hij1, hcoll1⟩ := hR1 u hu
    have heq1 : X₀ ^ 2 * Y₀ = 1 :=
      central_defect_collision_eq h5bar Dbar hDbar_cent u hγ3_D hγ4_u
        abar bbar hY₀_D i1 j1 hij1 hcoll1
    have hcE_left : cbar * E * cbar⁻¹ = E * Y₀⁻¹ := by
      have hcY : Commute Y₀ cbar := hY₀_cent cbar
      have hEY : cbar⁻¹ * E * cbar = E * Y₀ := by dsimp [Y₀, paperComm, paperConj]; group
      calc cbar * E * cbar⁻¹
          = (cbar * (cbar⁻¹ * E * cbar) * cbar⁻¹) * (cbar * Y₀⁻¹ * cbar⁻¹) := by
            rw [hEY]; group
        _ = E * (Y₀⁻¹ * cbar * cbar⁻¹) := by rw [hcY.inv_left.symm.eq]; group
        _ = E * Y₀⁻¹ := by group
    have hE_cinv : paperComm cbar⁻¹ u = E⁻¹ * Y₀ := by
      have hprod : (cbar * E * cbar⁻¹) * paperComm cbar⁻¹ u = 1 := by
        calc (cbar * E * cbar⁻¹) * paperComm cbar⁻¹ u
            = paperComm (cbar * cbar⁻¹) u := by dsimp [E, paperComm, paperConj]; group
          _ = 1 := by rw [mul_inv_cancel]; dsimp [paperComm, paperConj]; group
      rw [hcE_left] at hprod
      calc paperComm cbar⁻¹ u
          = (E * Y₀⁻¹)⁻¹ * ((E * Y₀⁻¹) * paperComm cbar⁻¹ u) := by group
        _ = Y₀ * E⁻¹ := by rw [hprod]; group
        _ = E⁻¹ * Y₀ := (hY₀_cent E⁻¹).eq
    have hcEinv_left : cbar * E⁻¹ * cbar⁻¹ = Y₀ * E⁻¹ := by
      calc cbar * E⁻¹ * cbar⁻¹ = (cbar * E * cbar⁻¹)⁻¹ := by group
        _ = (E * Y₀⁻¹)⁻¹ := by rw [hcE_left]
        _ = Y₀ * E⁻¹ := by group
    have hY_cinv : paperComm (paperComm cbar⁻¹ u) cbar⁻¹ = Y₀ := by
      rw [hE_cinv]
      calc paperComm (E⁻¹ * Y₀) cbar⁻¹
          = Y₀⁻¹ * E * (cbar * E⁻¹ * cbar⁻¹) * (cbar * Y₀ * cbar⁻¹) := by
            dsimp [paperComm, paperConj]; group
        _ = Y₀⁻¹ * E * (Y₀ * E⁻¹) * (Y₀ * cbar * cbar⁻¹) := by
            rw [hcEinv_left, (hY₀_cent cbar).symm.eq]
        _ = (Y₀⁻¹ * (E * Y₀) * E⁻¹) * Y₀ := by group
        _ = (Y₀⁻¹ * (Y₀ * E) * E⁻¹) * Y₀ := by rw [(hY₀_cent E).symm.eq]
        _ = Y₀ := by group
    let p2 := commPlus abar⁻¹ bbar
    let ta := cbar * (abar⁻¹ * cbar⁻¹ * abar)
    have hp2_eq : p2 = cbar⁻¹ * ta := by dsimp [p2, ta, cbar, commPlus]; group
    have hta3 : ta ∈ gammaTerm Gbar 3 := by
      have h1 : ta = paperComm cbar⁻¹ abar := by
        dsimp [ta, paperComm, paperConj]; group
      rw [h1]
      exact paperComm_mem_gamma_succ ((gammaTerm Gbar 2).inv_mem (commPlus_mem_gamma2 abar bbar))
        abar
    have hE_cent_γ3 : ∀ t ∈ gammaTerm Gbar 3, Commute E t :=
      ep_centralizes_gamma3 Dbar hDbar_cent u hγ3_D hγ4_u cbar
    have hEp2 : paperComm p2 u = E⁻¹ * (Y₀ * paperComm ta u) := by
      rw [hp2_eq]
      have hE_ta : Commute E⁻¹ ta := (hE_cent_γ3 ta hta3).inv_left
      have hY_ta : Commute Y₀ ta := hY₀_cent ta
      calc paperComm (cbar⁻¹ * ta) u
          = (ta⁻¹ * (paperComm cbar⁻¹ u * ta)) * paperComm ta u := by
            dsimp [paperComm, paperConj]; group
        _ = (ta⁻¹ * ((E⁻¹ * Y₀) * ta)) * paperComm ta u := by rw [hE_cinv]
        _ = (ta⁻¹ * (ta * (E⁻¹ * Y₀))) * paperComm ta u := by rw [(hE_ta.mul_left hY_ta).eq]
        _ = E⁻¹ * (Y₀ * paperComm ta u) := by group
    have hYp2 : paperComm (paperComm p2 u) p2 = Y₀ := by
      let zt := Y₀ * paperComm ta u
      have hzt_D : zt ∈ Dbar := Dbar.mul_mem hY₀_D (hγ3_D ta hta3)
      have hzt_cent : ∀ g : Gbar, Commute zt g := hDbar_cent zt hzt_D
      have hE_ta : Commute E⁻¹ ta := (hE_cent_γ3 ta hta3).inv_left
      rw [hEp2, hp2_eq]
      change paperComm (E⁻¹ * zt) (cbar⁻¹ * ta) = Y₀
      calc paperComm (E⁻¹ * zt) (cbar⁻¹ * ta)
          = zt⁻¹ * E * (ta⁻¹ * (cbar * E⁻¹ * cbar⁻¹) * ta) *
              ((cbar⁻¹ * ta)⁻¹ * (zt * (cbar⁻¹ * ta))) := by
            dsimp [paperComm, paperConj]; group
        _ = zt⁻¹ * E * (ta⁻¹ * ((Y₀ * E⁻¹) * ta)) *
              ((cbar⁻¹ * ta)⁻¹ * ((cbar⁻¹ * ta) * zt)) := by
            rw [hcEinv_left, (hzt_cent (cbar⁻¹ * ta)).eq]; group
        _ = zt⁻¹ * E * (ta⁻¹ * (ta * (Y₀ * E⁻¹))) * zt := by
            rw [((hY₀_cent ta).mul_left hE_ta).eq]; group
        _ = zt⁻¹ * ((E * Y₀) * E⁻¹ * zt) := by group
        _ = zt⁻¹ * ((Y₀ * E) * E⁻¹ * zt) := by rw [(hY₀_cent E).symm.eq]
        _ = zt⁻¹ * (Y₀ * zt) := by group
        _ = Y₀ := by rw [(hzt_cent Y₀).symm.eq]; group
    have hcinv_comm_u : ∀ (g : Gbar) (t : Gbar), t ∈ gammaTerm Gbar 3 →
        paperComm (paperComm (cbar⁻¹ * t) g) u = (paperComm (paperComm cbar g) u)⁻¹ := by
      intro g t ht3
      let G4 := Gbar ⧸ gammaTerm Gbar 4
      let π4 : Gbar →* G4 := QuotientGroup.mk' (gammaTerm Gbar 4)
      have hγ3_cent4 : ∀ s ∈ gammaTerm Gbar 3, ∀ q : G4, Commute (π4 s) q := by
        intro s hs q
        obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective (gammaTerm Gbar 4) q
        have hcm : ⁅s, k⁆ ∈ gammaTerm Gbar 4 :=
          Subgroup.commutator_mem_commutator hs (Subgroup.mem_top k)
        have h1 : π4 ⁅s, k⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hcm
        change π4 (s * k * s⁻¹ * k⁻¹) = 1 at h1; simp only [map_mul, map_inv] at h1
        rw [commute_iff_eq]
        calc π4 s * π4 k = (π4 s * π4 k * (π4 s)⁻¹ * (π4 k)⁻¹) * (π4 k * π4 s) := by group
          _ = π4 k * π4 s := by rw [h1, one_mul]
      have hcg3 : paperComm cbar g ∈ gammaTerm Gbar 3 :=
        paperComm_mem_gamma_succ (commPlus_mem_gamma2 abar bbar) g
      let w4 := paperComm cbar g * paperComm (cbar⁻¹ * t) g
      have hw4 : w4 ∈ gammaTerm Gbar 4 := by
        apply (QuotientGroup.eq_one_iff _).mp
        change π4 w4 = 1
        have ht_g : Commute (π4 t) (π4 g) := hγ3_cent4 t ht3 (π4 g)
        have hcg_c : Commute (π4 (paperComm cbar g)) (π4 cbar) := hγ3_cent4 _ hcg3 (π4 cbar)
        have h1 : π4 (paperComm (cbar⁻¹ * t) g) = π4 (paperComm cbar⁻¹ g) := by
          dsimp [paperComm, paperConj]
          simp only [map_mul, map_inv]
          calc ((π4 cbar)⁻¹ * π4 t)⁻¹ * ((π4 g)⁻¹ * ((π4 cbar)⁻¹ * π4 t) * π4 g)
              = (π4 t)⁻¹ * π4 cbar * ((π4 g)⁻¹ * (π4 cbar)⁻¹ * (π4 t * π4 g)) := by group
            _ = (π4 t)⁻¹ * π4 cbar * ((π4 g)⁻¹ * (π4 cbar)⁻¹ * (π4 g * π4 t)) := by rw [ht_g.eq]
            _ = (π4 t)⁻¹ * ((π4 cbar * (π4 g)⁻¹ * (π4 cbar)⁻¹ * π4 g) * π4 t) := by group
            _ = (π4 t)⁻¹ * (π4 t * (π4 cbar * (π4 g)⁻¹ * (π4 cbar)⁻¹ * π4 g)) := by
                rw [(hγ3_cent4 t ht3 _).symm.eq]
            _ = ((π4 cbar)⁻¹)⁻¹ * ((π4 g)⁻¹ * (π4 cbar)⁻¹ * π4 g) := by group
        have h2 : π4 (paperComm cbar g) * π4 (paperComm cbar⁻¹ g) = 1 := by
          have hprod : paperComm (cbar * cbar⁻¹) g =
              (cbar * paperComm cbar g * cbar⁻¹) * paperComm cbar⁻¹ g := by
            dsimp [paperComm, paperConj]; group
          have h0 : π4 (paperComm (cbar * cbar⁻¹) g) = 1 := by
            rw [mul_inv_cancel]; dsimp [paperComm, paperConj]; simp
          rw [hprod, map_mul, map_mul, map_mul, map_inv] at h0
          calc π4 (paperComm cbar g) * π4 (paperComm cbar⁻¹ g)
              = (π4 (paperComm cbar g) * π4 cbar * (π4 cbar)⁻¹) *
                  π4 (paperComm cbar⁻¹ g) := by group
            _ = (π4 cbar * π4 (paperComm cbar g) * (π4 cbar)⁻¹) *
                  π4 (paperComm cbar⁻¹ g) := by rw [hcg_c.eq]
            _ = 1 := h0
        dsimp [w4]; rw [map_mul, h1, h2]
      have hwu : paperComm w4 u = 1 := (paperComm_eq_one_iff_commute w4 u).mpr (hγ4_u w4 hw4)
      have hc_cent : Commute (paperComm (paperComm cbar g) u) (paperComm (cbar⁻¹ * t) g) :=
        hDbar_cent _ (hγ3_D _ hcg3) _
      have hmul_u : paperComm w4 u =
          paperComm (paperComm cbar g) u * paperComm (paperComm (cbar⁻¹ * t) g) u := by
        dsimp [w4]
        calc paperComm (paperComm cbar g * paperComm (cbar⁻¹ * t) g) u
            = ((paperComm (cbar⁻¹ * t) g)⁻¹ *
                (paperComm (paperComm cbar g) u * paperComm (cbar⁻¹ * t) g)) *
                paperComm (paperComm (cbar⁻¹ * t) g) u := by
              dsimp [paperComm, paperConj]; group
          _ = paperComm (paperComm cbar g) u * paperComm (paperComm (cbar⁻¹ * t) g) u := by
              rw [hc_cent.eq]; group
      rw [hwu] at hmul_u
      exact eq_inv_of_mul_eq_one_right hmul_u.symm
    obtain ⟨i2, j2, hij2, hcoll2⟩ := hR2 u hu
    have hYp2_D : paperComm (paperComm p2 u) p2 ∈ Dbar := by rw [hYp2]; exact hY₀_D
    have heq2_raw :=
      central_defect_collision_eq h5bar Dbar hDbar_cent u hγ3_D hγ4_u
        abar⁻¹ bbar hYp2_D i2 j2 hij2 hcoll2
    have hXp2 : paperComm (paperComm p2 bbar) u = X₀⁻¹ := by
      rw [hp2_eq]; exact hcinv_comm_u bbar ta hta3
    rw [hYp2, hXp2] at heq2_raw
    have hY₀_sq : Y₀ ^ 2 = 1 := by
      have hcX : Commute (X₀ ^ 2) Y₀ := (hDbar_cent X₀ hX₀_D Y₀).pow_left 2
      calc Y₀ ^ 2
          = (X₀ ^ 2 * Y₀) * ((X₀⁻¹) ^ 2 * Y₀) := by
            rw [pow_two Y₀, inv_pow]
            calc Y₀ * Y₀ = X₀ ^ 2 * (Y₀ * (X₀ ^ 2)⁻¹) * Y₀ := by
                  rw [hcX.inv_left.symm.eq]; group
              _ = (X₀ ^ 2 * Y₀) * ((X₀ ^ 2)⁻¹ * Y₀) := by group
        _ = 1 := by rw [heq1, heq2_raw, one_mul]
    have hY₀_one : Y₀ = 1 := eq_one_of_sq_eq_one_exp_five h5bar hY₀_sq
    rw [hY₀_one, mul_one] at heq1
    have hX₀_one : X₀ = 1 := eq_one_of_sq_eq_one_exp_five h5bar heq1
    obtain ⟨i3, j3, hij3, hcoll3⟩ := hR3 u hu
    have hcp_ba : commPlus bbar abar = cbar⁻¹ := by dsimp [cbar, commPlus]; group
    have hY3_D : paperComm (paperComm (commPlus bbar abar) u) (commPlus bbar abar) ∈ Dbar := by
      rw [hcp_ba, hY_cinv]; exact hY₀_D
    have heq3_raw :=
      central_defect_collision_eq h5bar Dbar hDbar_cent u hγ3_D hγ4_u
        bbar abar hY3_D i3 j3 hij3 hcoll3
    have hX3 : paperComm (paperComm (commPlus bbar abar) abar) u = Xa⁻¹ := by
      rw [hcp_ba, show cbar⁻¹ = cbar⁻¹ * 1 from (mul_one _).symm]
      exact hcinv_comm_u abar 1 (gammaTerm Gbar 3).one_mem
    rw [hcp_ba, hY_cinv, hY₀_one, mul_one] at heq3_raw
    have hX3' : paperComm (paperComm cbar⁻¹ abar) u = Xa⁻¹ := by rw [← hcp_ba]; exact hX3
    rw [hX3'] at heq3_raw
    have hXa_one : Xa = 1 := inv_eq_one.mp (eq_one_of_sq_eq_one_exp_five h5bar heq3_raw)
    exact ⟨hY₀_one, hX₀_one, hXa_one⟩
  let CV : Subgroup Gbar := Subgroup.centralizer Vbar
  have hCV_norm : CV.Normal := by
    refine ⟨fun s hs g ↦ ?_⟩
    rw [Subgroup.mem_centralizer_iff] at hs ⊢
    intro u hu
    have h1 := hs _ (hVbar_conj u hu g)
    calc u * (g * s * g⁻¹) = g * ((g⁻¹ * u * g) * s) * g⁻¹ := by group
      _ = g * (s * (g⁻¹ * u * g)) * g⁻¹ := by rw [h1]
      _ = g * s * g⁻¹ * u := by group
  have _ : CV.Normal := hCV_norm
  have hca_CV : paperComm cbar abar ∈ CV := by
    rw [Subgroup.mem_centralizer_iff]
    intro u hu
    exact ((paperComm_eq_one_iff_commute _ u).mp (hVbar_kills u hu).2.2).symm.eq
  have hcb_CV : paperComm cbar bbar ∈ CV := by
    rw [Subgroup.mem_centralizer_iff]
    intro u hu
    exact ((paperComm_eq_one_iff_commute _ u).mp (hVbar_kills u hu).2.1).symm.eq
  have hγ3_le_CV : gammaTerm Gbar 3 ≤ CV := by
    let πV : Gbar →* Gbar ⧸ CV := QuotientGroup.mk' CV
    have hca_1 : πV (paperComm cbar abar) = 1 := (QuotientGroup.eq_one_iff _).mpr hca_CV
    have hcb_1 : πV (paperComm cbar bbar) = 1 := (QuotientGroup.eq_one_iff _).mpr hcb_CV
    have hc_a : Commute (πV cbar) (πV abar) := by
      dsimp [paperComm, paperConj] at hca_1; simp only [map_mul, map_inv] at hca_1
      rw [commute_iff_eq]
      calc πV cbar * πV abar
          = πV abar * πV cbar * ((πV cbar)⁻¹ * ((πV abar)⁻¹ * πV cbar * πV abar)) := by group
        _ = πV abar * πV cbar := by rw [hca_1, mul_one]
    have hc_b : Commute (πV cbar) (πV bbar) := by
      dsimp [paperComm, paperConj] at hcb_1; simp only [map_mul, map_inv] at hcb_1
      rw [commute_iff_eq]
      calc πV cbar * πV bbar
          = πV bbar * πV cbar * ((πV cbar)⁻¹ * ((πV bbar)⁻¹ * πV cbar * πV bbar)) := by group
        _ = πV bbar * πV cbar := by rw [hcb_1, mul_one]
    have htopV : Subgroup.closure ({πV abar, πV bbar} : Set (Gbar ⧸ CV)) = ⊤ := by
      rw [← Set.image_pair, ← MonoidHom.map_closure, hgen_bar, Subgroup.map_top]
      exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective CV)
    let ZV : Subgroup (Gbar ⧸ CV) := Subgroup.center (Gbar ⧸ CV)
    have hc_ZV : πV cbar ∈ ZV := by
      rw [Subgroup.mem_center_iff]
      intro q
      have hq : q ∈ Subgroup.closure ({πV abar, πV bbar} : Set _) := by rw [htopV]; trivial
      have hcm : Commute (πV cbar) q := Subgroup.closure_induction
        (fun z hz ↦ by
          rcases Set.mem_insert_iff.mp hz with rfl | hz'
          · exact hc_a
          · obtain rfl := Set.mem_singleton_iff.mp hz'; exact hc_b)
        (Commute.one_right _) (fun _ _ _ _ h1 h2 ↦ h1.mul_right h2)
        (fun _ _ h1 ↦ h1.inv_right) hq
      exact hcm.symm.eq
    let πZV : (Gbar ⧸ CV) →* ((Gbar ⧸ CV) ⧸ ZV) := QuotientGroup.mk' ZV
    have hab_ZV : Commute (πZV (πV abar)) (πZV (πV bbar)) := by
      have h1 : πZV (πV cbar) = 1 := (QuotientGroup.eq_one_iff _).mpr hc_ZV
      dsimp [cbar, commPlus] at h1; simp only [map_mul, map_inv] at h1
      rw [commute_iff_eq]
      calc πZV (πV abar) * πZV (πV bbar)
          = (πZV (πV abar) * πZV (πV bbar) * (πZV (πV abar))⁻¹ * (πZV (πV bbar))⁻¹) *
              (πZV (πV bbar) * πZV (πV abar)) := by group
        _ = πZV (πV bbar) * πZV (πV abar) := by rw [h1, one_mul]
    have htopZV :
        Subgroup.closure ({πZV (πV abar), πZV (πV bbar)} : Set ((Gbar ⧸ CV) ⧸ ZV)) = ⊤ := by
      rw [← Set.image_pair, ← MonoidHom.map_closure, htopV, Subgroup.map_top]
      exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective ZV)
    have habelZV : ∀ q₁ q₂ : (Gbar ⧸ CV) ⧸ ZV, Commute q₁ q₂ := by
      intro q₁ q₂
      have hq₁ : q₁ ∈ Subgroup.closure ({πZV (πV abar), πZV (πV bbar)} : Set _) := by
        rw [htopZV]; trivial
      have hq₂ : q₂ ∈ Subgroup.closure ({πZV (πV abar), πZV (πV bbar)} : Set _) := by
        rw [htopZV]; trivial
      refine Subgroup.closure_induction
        (fun x hx ↦ by
          rcases Set.mem_insert_iff.mp hx with rfl | hx'
          · refine Subgroup.closure_induction
              (fun y hy ↦ by
                rcases Set.mem_insert_iff.mp hy with rfl | hy'
                · exact Commute.refl _
                · obtain rfl := Set.mem_singleton_iff.mp hy'; exact hab_ZV)
              (Commute.one_right _) (fun _ _ _ _ h1 h2 ↦ h1.mul_right h2)
              (fun _ _ h1 ↦ h1.inv_right) hq₂
          · obtain rfl := Set.mem_singleton_iff.mp hx'
            refine Subgroup.closure_induction
              (fun y hy ↦ by
                rcases Set.mem_insert_iff.mp hy with rfl | hy'
                · exact hab_ZV.symm
                · obtain rfl := Set.mem_singleton_iff.mp hy'; exact Commute.refl _)
              (Commute.one_right _) (fun _ _ _ _ h1 h2 ↦ h1.mul_right h2)
              (fun _ _ h1 ↦ h1.inv_right) hq₂)
        (Commute.one_left q₂) (fun _ _ _ _ h1 h2 ↦ h1.mul_left h2)
        (fun _ _ h1 ↦ h1.inv_left) hq₁
    have hγ2_ZV : gammaTerm (Gbar ⧸ CV) 2 ≤ ZV := by
      dsimp [gammaTerm]; rw [Subgroup.commutator_le]
      intro x _ y _
      apply (QuotientGroup.eq_one_iff _).mp
      change πZV (x * y * x⁻¹ * y⁻¹) = 1
      simp only [map_mul, map_inv, (habelZV (πZV x) (πZV y)).eq]; group
    have hγ3_bot : gammaTerm (Gbar ⧸ CV) 3 = ⊥ := by
      rw [eq_bot_iff]; dsimp [gammaTerm]; rw [Subgroup.commutator_le]
      intro z hz q _
      have hzZ := Subgroup.mem_center_iff.mp (hγ2_ZV hz) q
      rw [Subgroup.mem_bot]; change z * q * z⁻¹ * q⁻¹ = 1
      calc z * q * z⁻¹ * q⁻¹ = (q * z) * z⁻¹ * q⁻¹ := by rw [← hzZ]
        _ = 1 := by group
    intro t ht
    have htV : πV t ∈ gammaTerm (Gbar ⧸ CV) 3 := by
      rw [← map_gammaTerm_surjective πV (QuotientGroup.mk'_surjective CV) 3]
      exact ⟨t, ht, rfl⟩
    rw [hγ3_bot, Subgroup.mem_bot] at htV
    exact (QuotientGroup.eq_one_iff _).mp htV
  have hVbar_in_W : Vbar ⊆ (collisionActionW abar bbar : Set Gbar) := fun u hu ↦
    ⟨fun t ht ↦ ((Subgroup.mem_centralizer_iff.mp (hγ3_le_CV ht)) u hu).symm,
      (hVbar_kills u hu).1⟩
  have hNbar_le_W : Nbar ≤ collisionActionW abar bbar := by
    dsimp [Nbar]; rw [Subgroup.closure_le]; exact hVbar_in_W
  rw [eq_bot_iff]
  refine hDbar_le_defect.trans ?_
  rw [← eq_bot_iff]; unfold singleInputDefect; rw [eq_bot_iff]
  apply Subgroup.normalClosure_le_normal
  rintro z (⟨t, ht, u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
  · change paperComm t u = 1
    rw [paperComm_eq_one_iff_commute]
    exact (hNbar_le_W hu).1 t ht
  · change paperComm (paperComm cbar u) cbar = 1
    exact (hNbar_le_W hu).2

/-- **Sharpened 12-Base-Pair Finite-Class Descent (`SingleInput.md` §1 sharpened, Kostrikin-free):**
In any group `G` of exponent dividing `5` generated by `a, b : G`, if `v : G` has finite conjugacy
class `V = {u : G ∣ ∃ g : G, u = g⁻¹ * v * g}` (`Finite V`) and on every one of the `12` base pairs
`(x, y) ∈ twelveBasePairs a b` (omitting `threeIterates a c` and `threeIterates b c`) and every
`u ∈ V` some two modified pentagons collide, then
`singleInputDefect a b (Subgroup.closure V) = ⊥`. -/
theorem single_input_twelve_bases_finite_class {G : Type*} [Group G]
    (h5 : IsExponentFive G) (a b : G)
    (hgen : Subgroup.closure ({a, b} : Set G) = ⊤)
    (v : G)
    (hV_fin : Finite ↥{u : G | ∃ g : G, u = g⁻¹ * v * g})
    (hR : ∀ p ∈ twelveBasePairs a b,
      ∀ u ∈ ({u : G | ∃ g : G, u = g⁻¹ * v * g} : Set G),
        ∃ i j : Fin 5, i ≠ j ∧ modifiedPentagon p.1 p.2 i u = modifiedPentagon p.1 p.2 j u) :
    singleInputDefect a b (Subgroup.closure {u : G | ∃ g : G, u = g⁻¹ * v * g}) = ⊥ := by
  let V : Set G := {u : G | ∃ g : G, u = g⁻¹ * v * g}
  have hV_conj : ∀ u ∈ V, ∀ g : G, g⁻¹ * u * g ∈ V := by
    rintro u ⟨k, rfl⟩ g
    exact ⟨k * g, by group⟩
  let N : Subgroup G := Subgroup.closure V
  have hN_norm : N.Normal := by
    refine ⟨fun w hw g ↦ ?_⟩
    refine Subgroup.closure_induction
      (fun u hu ↦ Subgroup.subset_closure (by simpa using hV_conj u hu g⁻¹))
      (by simp)
      (fun x y _ _ ih1 ih2 ↦ by
        rw [show g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) from by group]
        exact N.mul_mem ih1 ih2)
      (fun x _ ih ↦ by
        rw [show g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ from by group]
        exact N.inv_mem ih) hw
  have _ : N.Normal := hN_norm
  have hN_eq_nc : N = Subgroup.normalClosure ({v} : Set G) := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro u ⟨g, rfl⟩
      have hv_nc : v ∈ Subgroup.normalClosure ({v} : Set G) :=
        Subgroup.subset_normalClosure rfl
      simpa using (Subgroup.normalClosure_normal (s := ({v} : Set G))).conj_mem v hv_nc g⁻¹
    · apply Subgroup.normalClosure_le_normal
      rw [Set.singleton_subset_iff]
      exact Subgroup.subset_closure ⟨1, by simp⟩
  have hcent_fi : (Subgroup.centralizer ({v} : Set G)).FiniteIndex := by
    let Cv := Subgroup.centralizer ({v} : Set G)
    let orb : (G ⧸ Cv) → V := fun q ↦
      Quotient.liftOn' q
        (fun g ↦ (⟨g * v * g⁻¹, g⁻¹, by group⟩ : V))
        (fun g₁ g₂ hrel ↦ by
          apply Subtype.ext
          change g₁ * v * g₁⁻¹ = g₂ * v * g₂⁻¹
          have hc : g₁⁻¹ * g₂ ∈ Cv := QuotientGroup.leftRel_apply.mp hrel
          have hcv : v * (g₁⁻¹ * g₂) = (g₁⁻¹ * g₂) * v :=
            (Subgroup.mem_centralizer_iff.mp hc) v rfl
          calc g₁ * v * g₁⁻¹ = g₁ * ((v * (g₁⁻¹ * g₂)) * g₂⁻¹) := by group
            _ = g₁ * (((g₁⁻¹ * g₂) * v) * g₂⁻¹) := by rw [hcv]
            _ = g₂ * v * g₂⁻¹ := by group)
    have horb_inj : Function.Injective orb := by
      intro q₁ q₂
      refine Quotient.inductionOn' q₁ fun g₁ ↦ Quotient.inductionOn' q₂ fun g₂ hq ↦ ?_
      have heq : g₁ * v * g₁⁻¹ = g₂ * v * g₂⁻¹ := congrArg Subtype.val hq
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply, Subgroup.mem_centralizer_iff]
      intro w hw
      have hw_eq : w = v := Set.mem_singleton_iff.mp hw
      subst w
      calc v * (g₁⁻¹ * g₂) = g₁⁻¹ * (g₁ * v * g₁⁻¹) * g₂ := by group
        _ = g₁⁻¹ * (g₂ * v * g₂⁻¹) * g₂ := by rw [heq]
        _ = (g₁⁻¹ * g₂) * v := by group
    have _ : Finite (G ⧸ Cv) := @Finite.of_injective _ _ hV_fin orb horb_inj
    exact Subgroup.finiteIndex_of_finite_quotient
  have hN_fin : Finite ↥N := by
    rw [hN_eq_nc]
    exact @fc_element_normalClosure_finite G _ h5 v hcent_fi
  let D := singleInputDefect a b N
  have hD_le_N : D ≤ N := by
    have _ : N.Normal := hN_norm
    apply Subgroup.normalClosure_le_normal
    rintro z (⟨t, _, u, huN, rfl⟩ | ⟨u, huN, rfl⟩)
    · have heq : paperComm t u = (t⁻¹ * u⁻¹ * t) * u := by dsimp [paperComm, paperConj]; group
      rw [heq]
      exact N.mul_mem (by simpa using hN_norm.conj_mem _ (N.inv_mem huN) t⁻¹) huN
    · let c := commPlus a b
      change paperComm (paperComm c u) c ∈ N
      have hcu : paperComm c u ∈ N := by
        have heq : paperComm c u = (c⁻¹ * u⁻¹ * c) * u := by dsimp [paperComm, paperConj]; group
        rw [heq]
        exact N.mul_mem (by simpa using hN_norm.conj_mem _ (N.inv_mem huN) c⁻¹) huN
      have heq2 : paperComm (paperComm c u) c =
          (paperComm c u)⁻¹ * (c⁻¹ * paperComm c u * c) := rfl
      rw [heq2]
      exact N.mul_mem (N.inv_mem hcu) (by simpa using hN_norm.conj_mem _ hcu c⁻¹)
  have hD_fin : Finite ↥D :=
    @Finite.of_injective _ _ hN_fin (Subgroup.inclusion hD_le_N)
      (Subgroup.inclusion_injective hD_le_N)
  by_contra hD_ne
  let KD : Subgroup G := ⁅D, (⊤ : Subgroup G)⁆
  have hKD_le_D : KD ≤ D := by
    rw [Subgroup.commutator_le]
    intro d hd g _
    have hconj : g * d⁻¹ * g⁻¹ ∈ D :=
      (singleInputDefect_normal a b N).conj_mem _ (D.inv_mem hd) g
    simpa [commutatorElement_def, mul_assoc] using D.mul_mem hd hconj
  have hKD_ne_D : KD ≠ D := by
    intro heq
    exact hD_ne (@finite_normal_eq_commutator_top_eq_bot G _ h5 D _ hD_fin heq)
  have hex_not_KD : ∃ d₀ ∈ D, d₀ ∉ KD := by
    by_contra hall
    push Not at hall
    exact hKD_ne_D (le_antisymm hKD_le_D hall)
  obtain ⟨d₀, hd₀_D, hd₀_not_KD⟩ := hex_not_KD
  -- Pass to `Gbar = G ⧸ KD`:
  let Gbar := G ⧸ KD
  let π₀ : G →* Gbar := QuotientGroup.mk' KD
  have hπ₀_surj : Function.Surjective π₀ := QuotientGroup.mk'_surjective KD
  have h5bar : IsExponentFive Gbar := by
    intro q; obtain ⟨g, rfl⟩ := hπ₀_surj q; rw [← map_pow, h5 g, map_one]
  let abar := π₀ a
  let bbar := π₀ b
  let cbar := commPlus abar bbar
  have hcbar_eq : cbar = π₀ (commPlus a b) := by dsimp [cbar, commPlus, abar, bbar]; simp
  have hgen_bar : Subgroup.closure ({abar, bbar} : Set Gbar) = ⊤ := by
    rw [← Set.image_pair, ← MonoidHom.map_closure, hgen, Subgroup.map_top]
    exact MonoidHom.range_eq_top.mpr hπ₀_surj
  let vbar := π₀ v
  let Vbar : Set Gbar := {u : Gbar | ∃ q : Gbar, u = q⁻¹ * vbar * q}
  have hVbar_eq : Vbar = π₀ '' V := by
    ext u; constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨g, rfl⟩ := hπ₀_surj q
      exact ⟨g⁻¹ * v * g, ⟨g, rfl⟩, by simp [vbar]⟩
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨π₀ g, by simp [vbar]⟩
  have hVbar_fin : Finite ↥Vbar := by
    rw [hVbar_eq]
    refine @Finite.of_surjective _ _ hV_fin (fun x : ↥V ↦ ⟨π₀ x.1, x.1, x.2, rfl⟩) ?_
    rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  have hVbar_conj : ∀ u ∈ Vbar, ∀ q : Gbar, q⁻¹ * u * q ∈ Vbar := by
    rintro u ⟨k, rfl⟩ q; exact ⟨k * q, by group⟩
  let Nbar : Subgroup Gbar := Subgroup.closure Vbar
  have hNbar_map : N.map π₀ = Nbar := by
    dsimp [N, Nbar]; rw [hVbar_eq, MonoidHom.map_closure]
  let Dbar : Subgroup Gbar := D.map π₀
  have hDbar_fin : Finite ↥Dbar :=
    @Finite.of_surjective _ _ hD_fin
      (fun x : ↥D ↦ (⟨π₀ x.1, x.1, x.2, rfl⟩ : ↥Dbar))
      (by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)
  have hDbar_ne : Dbar ≠ ⊥ := by
    intro hbot
    have hm : π₀ d₀ ∈ Dbar := ⟨d₀, hd₀_D, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hm
    exact hd₀_not_KD ((QuotientGroup.eq_one_iff _).mp hm)
  have hDbar_cent : ∀ d ∈ Dbar, ∀ q : Gbar, Commute d q := by
    rintro _ ⟨d, hd, rfl⟩ q
    obtain ⟨g, rfl⟩ := hπ₀_surj q
    have hcm : ⁅d, g⁆ ∈ KD := Subgroup.commutator_mem_commutator hd (Subgroup.mem_top g)
    have h1 : π₀ ⁅d, g⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hcm
    change π₀ (d * g * d⁻¹ * g⁻¹) = 1 at h1
    simp only [map_mul, map_inv] at h1
    rw [commute_iff_eq]
    calc π₀ d * π₀ g = (π₀ d * π₀ g * (π₀ d)⁻¹ * (π₀ g)⁻¹) * (π₀ g * π₀ d) := by group
      _ = π₀ g * π₀ d := by rw [h1, one_mul]
  have hdefect_le_Dbar : singleInputDefect abar bbar Nbar ≤ Dbar := by
    have hDbar_norm : Dbar.Normal := by
      refine ⟨?_⟩
      rintro _ ⟨x, hx, rfl⟩ q
      obtain ⟨g, rfl⟩ := hπ₀_surj q
      exact ⟨g * x * g⁻¹, (singleInputDefect_normal a b N).conj_mem x hx g, by simp⟩
    have _ : Dbar.Normal := hDbar_norm
    apply Subgroup.normalClosure_le_normal
    rintro z (⟨tbar, htbar, ubar, hubar, rfl⟩ | ⟨ubar, hubar, rfl⟩)
    · rw [← map_gammaTerm_surjective π₀ hπ₀_surj 3] at htbar
      rcases htbar with ⟨t, ht, rfl⟩
      rw [← hNbar_map] at hubar
      rcases hubar with ⟨u, hu, rfl⟩
      refine ⟨paperComm t u,
        Subgroup.subset_normalClosure (Or.inl ⟨t, ht, u, hu, rfl⟩), ?_⟩
      dsimp [paperComm, paperConj]; simp
    · rw [← hNbar_map] at hubar
      rcases hubar with ⟨u, hu, rfl⟩
      refine ⟨paperComm (paperComm (commPlus a b) u) (commPlus a b),
        Subgroup.subset_normalClosure (Or.inr ⟨u, hu, rfl⟩), ?_⟩
      dsimp [cbar, commPlus, paperComm, paperConj, abar, bbar]; simp
  have hDbar_le_defect : Dbar ≤ singleInputDefect abar bbar Nbar := by
    rw [Subgroup.map_le_iff_le_comap]
    apply Subgroup.normalClosure_le_normal
    rintro z (⟨t, ht, u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · change π₀ (paperComm t u) ∈ singleInputDefect abar bbar Nbar
      have ht' : π₀ t ∈ gammaTerm Gbar 3 := by
        rw [← map_gammaTerm_surjective π₀ hπ₀_surj 3]; exact ⟨t, ht, rfl⟩
      have hu' : π₀ u ∈ Nbar := by rw [← hNbar_map]; exact ⟨u, hu, rfl⟩
      have hmap : π₀ (paperComm t u) = paperComm (π₀ t) (π₀ u) := by
        dsimp [paperComm, paperConj]; simp
      rw [hmap]
      exact Subgroup.subset_normalClosure (Or.inl ⟨π₀ t, ht', π₀ u, hu', rfl⟩)
    · change π₀ (paperComm (paperComm (commPlus a b) u) (commPlus a b)) ∈
        singleInputDefect abar bbar Nbar
      have hu' : π₀ u ∈ Nbar := by rw [← hNbar_map]; exact ⟨u, hu, rfl⟩
      have hmap : π₀ (paperComm (paperComm (commPlus a b) u) (commPlus a b)) =
          paperComm (paperComm cbar (π₀ u)) cbar := by
        dsimp [cbar, commPlus, paperComm, paperConj, abar, bbar]; simp
      rw [hmap]
      exact Subgroup.subset_normalClosure (Or.inr ⟨π₀ u, hu', rfl⟩)
  have hR_bar : ∀ p ∈ twelveBasePairs abar bbar, ∀ ubar ∈ Vbar,
      ∃ i j : Fin 5, i ≠ j ∧ modifiedPentagon p.1 p.2 i ubar = modifiedPentagon p.1 p.2 j ubar := by
    have hmap_pairs : twelveBasePairs abar bbar =
        (twelveBasePairs a b).map (fun p ↦ (π₀ p.1, π₀ p.2)) := by
      dsimp [twelveBasePairs, threeIterates, commPlus, abar, bbar]
      simp
    rw [hmap_pairs, hVbar_eq]
    intro q hq ubar hubar
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    rcases hubar with ⟨u, hu, rfl⟩
    obtain ⟨i, j, hij, heq⟩ := hR p hp u hu
    refine ⟨i, j, hij, ?_⟩
    have hmod_map : ∀ k : Fin 5,
        modifiedPentagon (π₀ p.1) (π₀ p.2) k (π₀ u) = π₀ (modifiedPentagon p.1 p.2 k u) := by
      intro k
      fin_cases k <;>
        (dsimp [modifiedPentagon, pentagonCell, pentagonConj, commPlus, paperConj]; simp)
    rw [hmod_map i, hmod_map j, heq]
  -- Build the `5`-torsion module `WV` using `CentralSubgroupElem` (zero `letI` / `haveI`):
  let Dab := CentralSubgroupElem Dbar hDbar_cent
  have hDab_fin : Finite Dab :=
    @Finite.of_injective _ _ hDbar_fin (fun x : Dab ↦ x.val)
      (fun x y h ↦ by cases x; cases y; congr)
  let WV := ↥Vbar → Additive Dab
  have hWV_fin : Finite WV :=
    @Pi.finite ↥Vbar (fun _ ↦ Additive Dab) hVbar_fin (fun _ ↦ hDab_fin)
  have h5_WV : ∀ w : WV, w + w + w + w + w = 0 := by
    intro w; funext u
    change w u + w u + w u + w u + w u = 0
    let d : Dab := Additive.toMul (w u)
    have hwu : w u = Additive.ofMul d := rfl
    rw [hwu, ← ofMul_mul, ← ofMul_mul, ← ofMul_mul, ← ofMul_mul]
    have hpow : d * d * d * d * d = 1 := by
      cases d with | mk dv =>
      change (⟨dv * dv * dv * dv * dv⟩ : Dab) = ⟨1⟩
      congr 1; apply Subtype.ext
      calc dv.1 * dv.1 * dv.1 * dv.1 * dv.1 = dv.1 ^ 5 := by
            simp only [pow_succ, pow_zero, one_mul]
        _ = 1 := h5bar dv.1
    rw [hpow]; rfl
  have hcomm_in_Dbar : ∀ t ∈ gammaTerm Gbar 3, ∀ u ∈ Nbar, paperComm t u ∈ Dbar :=
    fun t ht u hu ↦ hdefect_le_Dbar (Subgroup.subset_normalClosure (Or.inl ⟨t, ht, u, hu, rfl⟩))
  let Λa : ↥(gammaTerm Gbar 3) → WV := fun t u ↦
    Additive.ofMul ⟨⟨paperComm t.1 u.1, hcomm_in_Dbar t.1 t.2 u.1 (Subgroup.subset_closure u.2)⟩⟩
  have hΛa_one : Λa 1 = 0 := by
    funext u
    have hmem1 : paperComm (1 : Gbar) u.1 ∈ Dbar :=
      hcomm_in_Dbar 1 (gammaTerm Gbar 3).one_mem u.1 (Subgroup.subset_closure u.2)
    change Additive.ofMul (⟨⟨paperComm 1 u.1, hmem1⟩⟩ : Dab) = 0
    have h1 : paperComm (1 : Gbar) u.1 = 1 := by dsimp [paperComm, paperConj]; group
    have hsub : (⟨⟨paperComm 1 u.1, hmem1⟩⟩ : Dab) = 1 := by
      change (⟨⟨paperComm 1 u.1, hmem1⟩⟩ : Dab) = ⟨1⟩
      congr 1; exact Subtype.ext h1
    rw [hsub]; rfl
  have hΛa_mul : ∀ t₁ t₂ : ↥(gammaTerm Gbar 3), Λa (t₁ * t₂) = Λa t₁ + Λa t₂ := by
    intro t₁ t₂; funext u
    change Λa (t₁ * t₂) u = Λa t₁ u + Λa t₂ u
    dsimp only [Λa]
    have hc : Commute (paperComm t₁.1 u.1) t₂.1 :=
      hDbar_cent _ (hcomm_in_Dbar t₁.1 t₁.2 u.1 (Subgroup.subset_closure u.2)) t₂.1
    have hmul_eq : paperComm (t₁.1 * t₂.1) u.1 = paperComm t₁.1 u.1 * paperComm t₂.1 u.1 := by
      calc paperComm (t₁.1 * t₂.1) u.1
          = (t₂.1⁻¹ * (paperComm t₁.1 u.1 * t₂.1)) * paperComm t₂.1 u.1 := by
            dsimp [paperComm, paperConj]; group
        _ = (t₂.1⁻¹ * (t₂.1 * paperComm t₁.1 u.1)) * paperComm t₂.1 u.1 := by rw [hc.eq]
        _ = paperComm t₁.1 u.1 * paperComm t₂.1 u.1 := by group
    rw [← ofMul_mul]
    congr 1
    change (⟨⟨paperComm (t₁.1 * t₂.1) u.1, _⟩⟩ : Dab) =
      ⟨⟨paperComm t₁.1 u.1 * paperComm t₂.1 u.1, _⟩⟩
    congr 1
    exact Subtype.ext hmul_eq
  have hΛa_inv : ∀ t : ↥(gammaTerm Gbar 3), Λa t⁻¹ = -Λa t := by
    intro t
    apply eq_neg_of_add_eq_zero_left
    rw [← hΛa_mul t⁻¹ t, inv_mul_cancel, hΛa_one]
  let ρ : Gbar → (WV →+ WV) := fun g ↦
    { toFun := fun w u ↦ w ⟨g * u.1 * g⁻¹, by simpa using hVbar_conj u.1 u.2 g⁻¹⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hρ_mul : ∀ (g₁ g₂ : Gbar) (w : WV), ρ (g₁ * g₂) w = ρ g₂ (ρ g₁ w) := by
    intro g₁ g₂ w; funext u
    dsimp [ρ]; congr 1; apply Subtype.ext; group
  have hρ_one : ∀ w : WV, ρ 1 w = w := by
    intro w; funext u; dsimp [ρ]; congr 1; apply Subtype.ext; group
  have hρ5 : ∀ (g : Gbar) (w : WV), ρ g (ρ g (ρ g (ρ g (ρ g w)))) = w := by
    intro g w
    have h1 : ρ g (ρ g (ρ g (ρ g (ρ g w)))) = ρ (g ^ 5) w := by
      simp only [pow_succ, pow_zero, one_mul, hρ_mul]
    rw [h1, h5bar g, hρ_one]
  have hΛa_conj : ∀ (t : ↥(gammaTerm Gbar 3)) (g : Gbar),
      Λa ⟨g⁻¹ * t.1 * g, by simpa using (gammaTerm_normal Gbar 3).conj_mem t.1 t.2 g⁻¹⟩ =
        ρ g (Λa t) := by
    intro t g; funext u
    dsimp [Λa, ρ]
    congr 1; congr 1; apply Subtype.ext
    have hcent_g : Commute g (paperComm t.1 (g * u.1 * g⁻¹)) :=
      (hDbar_cent _ (hcomm_in_Dbar t.1 t.2 (g * u.1 * g⁻¹)
        (Subgroup.subset_closure (by simpa using hVbar_conj u.1 u.2 g⁻¹))) g).symm
    calc paperComm (g⁻¹ * t.1 * g) u.1
        = g⁻¹ * (paperComm t.1 (g * u.1 * g⁻¹) * g) := by dsimp [paperComm, paperConj]; group
      _ = g⁻¹ * (g * paperComm t.1 (g * u.1 * g⁻¹)) := by rw [hcent_g.symm.eq]
      _ = paperComm t.1 (g * u.1 * g⁻¹) := by group
  have hγ3_triv_on_Λ : ∀ (t z : ↥(gammaTerm Gbar 3)), ρ z.1 (Λa t) = Λa t := by
    intro t z
    rw [← hΛa_conj t z.1]
    let tz : ↥(gammaTerm Gbar 3) :=
      ⟨z.1⁻¹ * t.1 * z.1, by simpa using (gammaTerm_normal Gbar 3).conj_mem t.1 t.2 z.1⁻¹⟩
    have hcomm_tz : tz = t * (t⁻¹ * tz) := by group
    have hbr_zero : Λa (t⁻¹ * tz) = 0 := by
      have heq : t⁻¹ * tz = t⁻¹ * z⁻¹ * t * z := by
        apply Subtype.ext; dsimp [tz]; group
      rw [heq, hΛa_mul, hΛa_mul, hΛa_mul, hΛa_inv, hΛa_inv]; abel
    change Λa tz = Λa t
    rw [hcomm_tz, hΛa_mul, hbr_zero, add_zero]
  have hnorm_zero : ∀ (t : ↥(gammaTerm Gbar 3)) (y : Gbar),
      Λa t + ρ y⁻¹ (Λa t) + ρ y⁻¹ (ρ y⁻¹ (Λa t)) +
        ρ y⁻¹ (ρ y⁻¹ (ρ y⁻¹ (Λa t))) + ρ y⁻¹ (ρ y⁻¹ (ρ y⁻¹ (ρ y⁻¹ (Λa t)))) = 0 := by
    intro t y
    let t0 : ↥(gammaTerm Gbar 3) := t
    let t1 : ↥(gammaTerm Gbar 3) :=
      ⟨y * t.1 * y⁻¹, (gammaTerm_normal Gbar 3).conj_mem t.1 t.2 y⟩
    let t2 : ↥(gammaTerm Gbar 3) :=
      ⟨y * t1.1 * y⁻¹, (gammaTerm_normal Gbar 3).conj_mem t1.1 t1.2 y⟩
    let t3 : ↥(gammaTerm Gbar 3) :=
      ⟨y * t2.1 * y⁻¹, (gammaTerm_normal Gbar 3).conj_mem t2.1 t2.2 y⟩
    let t4 : ↥(gammaTerm Gbar 3) :=
      ⟨y * t3.1 * y⁻¹, (gammaTerm_normal Gbar 3).conj_mem t3.1 t3.2 y⟩
    have hprod1 : t0 * t1 * t2 * t3 * t4 = 1 := by
      apply Subtype.ext
      change t.1 * (y * t.1 * y⁻¹) * (y * (y * t.1 * y⁻¹) * y⁻¹) *
        (y * (y * (y * t.1 * y⁻¹) * y⁻¹) * y⁻¹) *
        (y * (y * (y * (y * t.1 * y⁻¹) * y⁻¹) * y⁻¹) * y⁻¹) = 1
      calc _ = (t.1 * y) ^ 5 * (y ^ 5)⁻¹ := by simp only [pow_succ, pow_zero, one_mul]; group
        _ = 1 := by rw [h5bar (t.1 * y), h5bar y, inv_one, mul_one]
    have hsum := congrArg Λa hprod1
    rw [hΛa_one, hΛa_mul, hΛa_mul, hΛa_mul, hΛa_mul] at hsum
    have he1 : Λa t1 = ρ y⁻¹ (Λa t0) := by simpa [t1, t0] using hΛa_conj t0 y⁻¹
    have he2 : Λa t2 = ρ y⁻¹ (Λa t1) := by simpa [t2] using hΛa_conj t1 y⁻¹
    have he3 : Λa t3 = ρ y⁻¹ (Λa t2) := by simpa [t3] using hΛa_conj t2 y⁻¹
    have he4 : Λa t4 = ρ y⁻¹ (Λa t3) := by simpa [t4] using hΛa_conj t3 y⁻¹
    rwa [he4, he3, he2, he1] at hsum
  -- Three-iterate descent lemma:
  have hchain_descent : ∀ (x y : Gbar) (hp0 : commPlus x y ∈ gammaTerm Gbar 3),
      (x, y) ∈ twelveBasePairs abar bbar →
      (commPlus x y, y) ∈ twelveBasePairs abar bbar →
      (commPlus (commPlus x y) y, y) ∈ twelveBasePairs abar bbar →
      Λa ⟨commPlus (commPlus x y) y,
        gammaTerm_succ_le 2 (Subgroup.commutator_mem_commutator hp0 (Subgroup.mem_top y))⟩ = 0 := by
    intro x y hp0 hmem0 hmem1 hmem2
    let f : WV →+ WV := ρ y⁻¹
    have hf5 : ∀ z : WV, f (f (f (f (f z)))) = z := hρ5 y⁻¹
    let p0 : ↥(gammaTerm Gbar 3) := ⟨commPlus x y, hp0⟩
    have hp1_mem : commPlus p0.1 y ∈ gammaTerm Gbar 3 :=
      gammaTerm_succ_le 2 (Subgroup.commutator_mem_commutator p0.2 (Subgroup.mem_top y))
    let p1 : ↥(gammaTerm Gbar 3) := ⟨commPlus p0.1 y, hp1_mem⟩
    have hp2_mem : commPlus p1.1 y ∈ gammaTerm Gbar 3 :=
      gammaTerm_succ_le 2 (Subgroup.commutator_mem_commutator p1.2 (Subgroup.mem_top y))
    let p2 : ↥(gammaTerm Gbar 3) := ⟨commPlus p1.1 y, hp2_mem⟩
    have hΛ_comm_y : ∀ t : ↥(gammaTerm Gbar 3),
        ∀ ht' : commPlus t.1 y ∈ gammaTerm Gbar 3,
        Λa ⟨commPlus t.1 y, ht'⟩ = Λa t - f (Λa t) := by
      intro t ht'
      have hdecomp : (⟨commPlus t.1 y, ht'⟩ : ↥(gammaTerm Gbar 3)) =
          t * ⟨y * t.1⁻¹ * y⁻¹,
            (gammaTerm_normal Gbar 3).conj_mem _ ((gammaTerm Gbar 3).inv_mem t.2) y⟩ := by
        apply Subtype.ext; dsimp [commPlus]; group
      rw [hdecomp, hΛa_mul]
      have hconj_inv :
          Λa ⟨y * t.1⁻¹ * y⁻¹,
            (gammaTerm_normal Gbar 3).conj_mem _ ((gammaTerm Gbar 3).inv_mem t.2) y⟩ =
          -f (Λa t) := by
        have h1 := hΛa_conj t⁻¹ y⁻¹
        rw [hΛa_inv, map_neg] at h1
        simpa using h1
      rw [hconj_inv, sub_eq_add_neg]
    have hΛp1 : Λa p1 = Λa p0 - f (Λa p0) := hΛ_comm_y p0 hp1_mem
    have hΛp2 : Λa p2 = Λa p1 - f (Λa p1) := hΛ_comm_y p1 hp2_mem
    have hd4_p0 : ((Λa p2 - f (Λa p2)) - f (Λa p2 - f (Λa p2))) = 0 := by
      have hn := hnorm_zero p0 y
      have h5_0 := h5_WV (f (Λa p0))
      have h5_1 := h5_WV (f (f (Λa p0)))
      have h5_2 := h5_WV (f (f (f (Λa p0))))
      rw [hΛp2, hΛp1]
      simp only [map_sub]
      calc (Λa p0 - f (Λa p0) - (f (Λa p0) - f (f (Λa p0))) -
              (f (Λa p0) - f (f (Λa p0)) - (f (f (Λa p0)) - f (f (f (Λa p0))))) -
            (f (Λa p0) - f (f (Λa p0)) - (f (f (Λa p0)) - f (f (f (Λa p0)))) -
              (f (f (Λa p0)) - f (f (f (Λa p0))) -
                (f (f (f (Λa p0))) - f (f (f (f (Λa p0))))))))
          = (Λa p0 + f (Λa p0) + f (f (Λa p0)) + f (f (f (Λa p0))) + f (f (f (f (Λa p0))))) -
              (f (Λa p0) + f (Λa p0) + f (Λa p0) + f (Λa p0) + f (Λa p0)) +
              (f (f (Λa p0)) + f (f (Λa p0)) + f (f (Λa p0)) + f (f (Λa p0)) + f (f (Λa p0))) -
              (f (f (f (Λa p0))) + f (f (f (Λa p0))) + f (f (f (Λa p0))) +
                f (f (f (Λa p0))) + f (f (f (Λa p0)))) := by abel
        _ = 0 := by
            change Λa p0 + f (Λa p0) + f (f (Λa p0)) + f (f (f (Λa p0))) +
              f (f (f (f (Λa p0)))) = 0 at hn
            rw [hn, h5_0, h5_1, h5_2]; abel
    have hcell_Λ : ∀ (x' : Gbar) (t' : ↥(gammaTerm Gbar 3)),
        commPlus x' y = t'.1 →
        ∀ k : Fin 5,
          ∃ hcell : pentagonCell x' y k ∈ gammaTerm Gbar 3,
            Λa ⟨pentagonCell x' y k, hcell⟩ =
              homIter f (2 * k.1) (ρ x'⁻¹ (Λa t')) := by
      intro x' t' hcp' k
      have hcell : pentagonCell x' y k ∈ gammaTerm Gbar 3 := by
        dsimp [pentagonCell]; rw [hcp']
        exact (gammaTerm_normal Gbar 3).conj_mem t'.1 t'.2 (pentagonConj x' y k)
      refine ⟨hcell, ?_⟩
      let pk := pentagonConj x' y k
      have heq_sub : (⟨pentagonCell x' y k, hcell⟩ : ↥(gammaTerm Gbar 3)) =
          ⟨(pk⁻¹)⁻¹ * t'.1 * pk⁻¹,
            by simpa using (gammaTerm_normal Gbar 3).conj_mem t'.1 t'.2 (pk⁻¹)⁻¹⟩ := by
        apply Subtype.ext; dsimp [pentagonCell, pk]; rw [hcp']; simp
      rw [heq_sub, hΛa_conj t' pk⁻¹]
      have hinv_conj : pk⁻¹ = (y ^ (3 * k.1))⁻¹ * x'⁻¹ * y ^ k.1 := by
        dsimp [pk, pentagonConj]; group
      rw [hinv_conj, hρ_mul, hρ_mul]
      have hcomm_xy_Λ : ∀ w₀ : ↥(gammaTerm Gbar 3),
          ρ (y ^ k.1) (ρ x'⁻¹ (Λa w₀)) = ρ x'⁻¹ (ρ (y ^ k.1) (Λa w₀)) := by
        have hstep_y : ∀ w₀ : ↥(gammaTerm Gbar 3),
            ρ y (ρ x'⁻¹ (Λa w₀)) = ρ x'⁻¹ (ρ y (Λa w₀)) := by
          intro w₀
          rw [← hρ_mul, ← hρ_mul]
          let z' : Gbar := x' * y⁻¹ * x'⁻¹ * y
          have hz'_γ3 : z' ∈ gammaTerm Gbar 3 := by
            have heq : z' = y⁻¹ * (commPlus x' y)⁻¹ * y := by dsimp [z', commPlus]; group
            rw [heq, hcp']
            simpa using (gammaTerm_normal Gbar 3).conj_mem _
              ((gammaTerm Gbar 3).inv_mem t'.2) y⁻¹
          have hfac : x'⁻¹ * y = (y * x'⁻¹) * z' := by dsimp [z']; group
          rw [hfac, hρ_mul, ← hΛa_conj w₀ (y * x'⁻¹)]
          exact hγ3_triv_on_Λ _ ⟨z', hz'_γ3⟩
        intro w₀
        have hind : ∀ (m : ℕ) (w₁ : ↥(gammaTerm Gbar 3)),
            ρ (y ^ m) (ρ x'⁻¹ (Λa w₁)) = ρ x'⁻¹ (ρ (y ^ m) (Λa w₁)) := by
          intro m
          induction m with
          | zero => intro w₁; simp [hρ_one]
          | succ m ihm =>
            intro w₁
            rw [pow_succ, hρ_mul, ihm w₁, ← hΛa_conj w₁ (y ^ m), hstep_y, hΛa_conj,
              ← hρ_mul (y ^ m) y]
        exact hind k.1 w₀
      rw [← hΛa_conj t' (y ^ (3 * k.1))⁻¹, hcomm_xy_Λ, hΛa_conj]
      have h3k : ρ (y ^ k.1) (ρ (y ^ (3 * k.1))⁻¹ (Λa t')) =
          homIter f (2 * k.1) (Λa t') := by
        rw [← hρ_mul]
        have hpow_eq : (y ^ (3 * k.1))⁻¹ * y ^ k.1 = (y⁻¹) ^ (2 * k.1) := by
          calc (y ^ (3 * k.1))⁻¹ * y ^ k.1
              = (y⁻¹) ^ (3 * k.1) * y ^ k.1 := by rw [inv_pow]
            _ = (y⁻¹) ^ (2 * k.1) * ((y⁻¹) ^ k.1 * y ^ k.1) := by
                rw [show 3 * k.1 = 2 * k.1 + k.1 from by omega, pow_add]; group
            _ = (y⁻¹) ^ (2 * k.1) := by rw [inv_pow y k.1, inv_mul_cancel, mul_one]
        rw [hpow_eq]
        have hiter_f : ∀ m : ℕ, ρ ((y⁻¹) ^ m) (Λa t') = homIter f m (Λa t') := by
          intro m
          induction m with
          | zero => simp [hρ_one, homIter]
          | succ m ihm =>
            rw [pow_succ', hρ_mul, homIter, AddMonoidHom.comp_apply, ← ihm,
              ← hρ_mul, ← hρ_mul, (Commute.pow_right (Commute.refl y⁻¹) m).eq]
        exact hiter_f (2 * k.1)
      have hcomm_f : ∀ (m : ℕ) (w₁ : ↥(gammaTerm Gbar 3)),
          ρ x'⁻¹ (homIter f m (Λa w₁)) = homIter f m (ρ x'⁻¹ (Λa w₁)) := by
        have h1f : ∀ w₁ : ↥(gammaTerm Gbar 3),
            ρ x'⁻¹ (f (Λa w₁)) = f (ρ x'⁻¹ (Λa w₁)) := by
          intro w₁
          dsimp [f]
          rw [← hρ_mul, ← hρ_mul]
          let z'' : Gbar := (commPlus x' y)⁻¹
          have hz''_γ3 : z'' ∈ gammaTerm Gbar 3 := by
            dsimp [z'']; rw [hcp']; exact (gammaTerm Gbar 3).inv_mem t'.2
          have hfac : y⁻¹ * x'⁻¹ = (x'⁻¹ * y⁻¹) * z'' := by dsimp [z'', commPlus]; group
          rw [hfac, hρ_mul, ← hΛa_conj w₁ (x'⁻¹ * y⁻¹), hγ3_triv_on_Λ _ ⟨z'', hz''_γ3⟩]
        intro m
        induction m with
        | zero => intro w₁; rfl
        | succ m ihm =>
          intro w₁
          have hprev : ∃ w₂ : ↥(gammaTerm Gbar 3), homIter f m (Λa w₁) = Λa w₂ := by
            clear ihm
            induction m with
            | zero => exact ⟨w₁, rfl⟩
            | succ m ih2 =>
              obtain ⟨w₂, hw₂⟩ := ih2
              refine ⟨⟨y * w₂.1 * y⁻¹, (gammaTerm_normal Gbar 3).conj_mem w₂.1 w₂.2 y⟩, ?_⟩
              change f (homIter f m (Λa w₁)) = _
              rw [hw₂]
              simpa [f] using (hΛa_conj w₂ y⁻¹).symm
          obtain ⟨w₂, hw₂⟩ := hprev
          change ρ x'⁻¹ (f (homIter f m (Λa w₁))) = f (homIter f m (ρ x'⁻¹ (Λa w₁)))
          rw [← ihm w₁, hw₂, h1f w₂]
      rw [h3k, hcomm_f (2 * k.1) t']
    have hmod_coll_to_Λ : ∀ (x' : Gbar) (t' : ↥(gammaTerm Gbar 3)),
        commPlus x' y = t'.1 →
        (x', y) ∈ twelveBasePairs abar bbar →
        ∀ u : ↥Vbar, ∃ i j : Fin 5, i ≠ j ∧
          (homIter f (2 * i.1) (ρ x'⁻¹ (Λa t'))) u =
            (homIter f (2 * j.1) (ρ x'⁻¹ (Λa t'))) u := by
      intro x' t' hcp' hmem' u
      obtain ⟨i, j, hij, hm_eq⟩ := hR_bar (x', y) hmem' u.1 u.2
      refine ⟨i, j, hij, ?_⟩
      have hdiff := congrArg ((j2Pentagon x' y)⁻¹ * ·) hm_eq
      rw [modifiedPentagon_diff_eq, modifiedPentagon_diff_eq] at hdiff
      obtain ⟨hci, hΛi⟩ := hcell_Λ x' t' hcp' i
      obtain ⟨hcj, hΛj⟩ := hcell_Λ x' t' hcp' j
      have hcent_i : paperConj (paperComm (pentagonCell x' y i) u.1) (pentagonSuffix x' y i) =
          paperComm (pentagonCell x' y i) u.1 := by
        have hc := hDbar_cent _ (hcomm_in_Dbar _ hci u.1 (Subgroup.subset_closure u.2))
          (pentagonSuffix x' y i)
        dsimp [paperConj]
        calc (pentagonSuffix x' y i)⁻¹ * paperComm (pentagonCell x' y i) u.1 *
              pentagonSuffix x' y i
            = (pentagonSuffix x' y i)⁻¹ * (paperComm (pentagonCell x' y i) u.1 *
                pentagonSuffix x' y i) := by group
          _ = (pentagonSuffix x' y i)⁻¹ * (pentagonSuffix x' y i *
                paperComm (pentagonCell x' y i) u.1) := by rw [hc.eq]
          _ = paperComm (pentagonCell x' y i) u.1 := by group
      have hcent_j : paperConj (paperComm (pentagonCell x' y j) u.1) (pentagonSuffix x' y j) =
          paperComm (pentagonCell x' y j) u.1 := by
        have hc := hDbar_cent _ (hcomm_in_Dbar _ hcj u.1 (Subgroup.subset_closure u.2))
          (pentagonSuffix x' y j)
        dsimp [paperConj]
        calc (pentagonSuffix x' y j)⁻¹ * paperComm (pentagonCell x' y j) u.1 *
              pentagonSuffix x' y j
            = (pentagonSuffix x' y j)⁻¹ * (paperComm (pentagonCell x' y j) u.1 *
                pentagonSuffix x' y j) := by group
          _ = (pentagonSuffix x' y j)⁻¹ * (pentagonSuffix x' y j *
                paperComm (pentagonCell x' y j) u.1) := by rw [hc.eq]
          _ = paperComm (pentagonCell x' y j) u.1 := by group
      rw [hcent_i, hcent_j] at hdiff
      rw [← hΛi, ← hΛj]
      dsimp [Λa]
      congr 1; congr 1; exact Subtype.ext hdiff
    have hd_p2 : Λa p2 - f (Λa p2) = 0 := by
      funext u
      obtain ⟨i, j, hij, hu_eq⟩ := hmod_coll_to_Λ p1.1 p2 rfl hmem2 u
      have hx_triv : ρ p1.1⁻¹ (Λa p2) = Λa p2 :=
        hγ3_triv_on_Λ p2 ⟨p1.1⁻¹, (gammaTerm Gbar 3).inv_mem p1.2⟩
      rw [hx_triv] at hu_eq
      have hnorm_p2 := hnorm_zero p2 y
      have hsep := five_torsion_norm_sq_zero_sep h5_WV f hf5 (Λa p2) hnorm_p2 hd4_p0 i j hij
      have hsub_u : (homIter f (2 * i.1) (Λa p2) - homIter f (2 * j.1) (Λa p2)) u = 0 :=
        sub_eq_zero.mpr hu_eq
      rw [hsep] at hsub_u
      exact zsmul_unit_mod_five_eq_zero
        (fun z : Additive Dab ↦ congrFun (h5_WV (fun _ ↦ z)) u)
        ((Λa p2 - f (Λa p2)) u) i j hij hsub_u
    have hd2_p1 : (Λa p1 - f (Λa p1)) - f (Λa p1 - f (Λa p1)) = 0 := by
      rwa [← hΛp2]
    have hd_p1 : Λa p1 - f (Λa p1) = 0 := by
      funext u
      obtain ⟨i, j, hij, hu_eq⟩ := hmod_coll_to_Λ p0.1 p1 rfl hmem1 u
      have hx_triv : ρ p0.1⁻¹ (Λa p1) = Λa p1 :=
        hγ3_triv_on_Λ p1 ⟨p0.1⁻¹, (gammaTerm Gbar 3).inv_mem p0.2⟩
      rw [hx_triv] at hu_eq
      have hnorm_p1 := hnorm_zero p1 y
      have hsep := five_torsion_norm_sq_zero_sep h5_WV f hf5 (Λa p1) hnorm_p1 hd2_p1 i j hij
      have hsub_u : (homIter f (2 * i.1) (Λa p1) - homIter f (2 * j.1) (Λa p1)) u = 0 :=
        sub_eq_zero.mpr hu_eq
      rw [hsep] at hsub_u
      exact zsmul_unit_mod_five_eq_zero
        (fun z : Additive Dab ↦ congrFun (h5_WV (fun _ ↦ z)) u)
        ((Λa p1 - f (Λa p1)) u) i j hij hsub_u
    let w0_sub : ↥(gammaTerm Gbar 3) :=
      ⟨x * p0.1 * x⁻¹, (gammaTerm_normal Gbar 3).conj_mem p0.1 p0.2 x⟩
    have hw0_eq : Λa w0_sub = ρ x⁻¹ (Λa p0) := by simpa [w0_sub] using hΛa_conj p0 x⁻¹
    have hfx_comm : ∀ t : ↥(gammaTerm Gbar 3), ρ x⁻¹ (f (Λa t)) = f (ρ x⁻¹ (Λa t)) := by
      intro t; dsimp [f]; rw [← hρ_mul, ← hρ_mul]
      let z'' : Gbar := (commPlus x y)⁻¹
      have hz''_γ3 : z'' ∈ gammaTerm Gbar 3 := (gammaTerm Gbar 3).inv_mem hp0
      have hfac : y⁻¹ * x⁻¹ = (x⁻¹ * y⁻¹) * z'' := by dsimp [z'', commPlus]; group
      rw [hfac, hρ_mul, ← hΛa_conj t (x⁻¹ * y⁻¹), hγ3_triv_on_Λ _ ⟨z'', hz''_γ3⟩]
    have hd2_w0 : (Λa w0_sub - f (Λa w0_sub)) - f (Λa w0_sub - f (Λa w0_sub)) = 0 := by
      rw [hw0_eq, ← hfx_comm p0, ← map_sub (ρ x⁻¹), ← hΛp1, ← hfx_comm p1,
        ← map_sub (ρ x⁻¹), hd_p1, map_zero]
    have hd_w0 : Λa w0_sub - f (Λa w0_sub) = 0 := by
      funext u
      obtain ⟨i, j, hij, hu_eq⟩ := hmod_coll_to_Λ x p0 rfl hmem0 u
      rw [← hw0_eq] at hu_eq
      have hnorm_w0 := hnorm_zero w0_sub y
      have hsep := five_torsion_norm_sq_zero_sep h5_WV f hf5 (Λa w0_sub) hnorm_w0 hd2_w0 i j hij
      have hsub_u : (homIter f (2 * i.1) (Λa w0_sub) - homIter f (2 * j.1) (Λa w0_sub)) u = 0 :=
        sub_eq_zero.mpr hu_eq
      rw [hsep] at hsub_u
      exact zsmul_unit_mod_five_eq_zero
        (fun z : Additive Dab ↦ congrFun (h5_WV (fun _ ↦ z)) u)
        ((Λa w0_sub - f (Λa w0_sub)) u) i j hij hsub_u
    rw [hw0_eq, ← hfx_comm p0, ← map_sub (ρ x⁻¹), ← hΛp1] at hd_w0
    have hρx := congrArg (ρ x) hd_w0
    rw [map_zero, ← hρ_mul, inv_mul_cancel, hρ_one] at hρx
    exact hρx
  -- Apply `hchain_descent` to the `3` chains `(c, a)`, `(c, b)`, `(c, a * b)`:
  have hcp_c_left : ∀ y : Gbar, commPlus cbar y ∈ gammaTerm Gbar 3 :=
    fun y ↦ Subgroup.commutator_mem_commutator (commPlus_mem_gamma2 abar bbar) (Subgroup.mem_top y)
  let Cbar : Subgroup Gbar :=
    { carrier := {t : Gbar | ∃ ht : t ∈ gammaTerm Gbar 3, Λa ⟨t, ht⟩ = 0}
      one_mem' := ⟨(gammaTerm Gbar 3).one_mem, hΛa_one⟩
      mul_mem' := fun ⟨ht1, h1⟩ ⟨ht2, h2⟩ ↦
        ⟨(gammaTerm Gbar 3).mul_mem ht1 ht2,
          by change Λa (⟨_, ht1⟩ * ⟨_, ht2⟩) = 0; rw [hΛa_mul, h1, h2, add_zero]⟩
      inv_mem' := fun ⟨ht, h1⟩ ↦
        ⟨(gammaTerm Gbar 3).inv_mem ht,
          by change Λa (⟨_, ht⟩)⁻¹ = 0; rw [hΛa_inv, h1, neg_zero]⟩ }
  have hCbar_comm : ∀ t ∈ Cbar, ∀ u ∈ Vbar, Commute t u := by
    rintro t ⟨ht, h0⟩ u hu
    have hu0 := congrFun h0 ⟨u, hu⟩
    dsimp [Λa] at hu0
    have h1 : paperComm t u = 1 :=
      congrArg (fun d : Dab ↦ d.val.1) (Additive.ofMul.injective hu0)
    exact (paperComm_eq_one_iff_commute t u).mp h1
  have hCbar_norm : Cbar.Normal := by
    refine ⟨?_⟩
    rintro t ⟨ht, h0⟩ g
    have hgt : g * t * g⁻¹ ∈ gammaTerm Gbar 3 := (gammaTerm_normal Gbar 3).conj_mem t ht g
    refine ⟨hgt, ?_⟩
    have h1 := hΛa_conj ⟨t, ht⟩ g⁻¹
    rw [h0, map_zero] at h1
    simpa using h1
  have _ : Cbar.Normal := hCbar_norm
  have hchain_ca : commPlus (commPlus cbar abar) abar ∈ Cbar :=
    ⟨_, hchain_descent cbar abar (hcp_c_left abar)
      (by simp [twelveBasePairs, threeIterates, cbar])
      (by simp [twelveBasePairs, threeIterates, cbar])
      (by simp [twelveBasePairs, threeIterates, cbar])⟩
  have hchain_cb : commPlus (commPlus cbar bbar) bbar ∈ Cbar :=
    ⟨_, hchain_descent cbar bbar (hcp_c_left bbar)
      (by simp [twelveBasePairs, threeIterates, cbar])
      (by simp [twelveBasePairs, threeIterates, cbar])
      (by simp [twelveBasePairs, threeIterates, cbar])⟩
  have hchain_cab : commPlus (commPlus cbar (abar * bbar)) (abar * bbar) ∈ Cbar :=
    ⟨_, hchain_descent cbar (abar * bbar) (hcp_c_left (abar * bbar))
      (by simp [twelveBasePairs, threeIterates, cbar])
      (by simp [twelveBasePairs, threeIterates, cbar])
      (by simp [twelveBasePairs, threeIterates, cbar])⟩
  -- Work in `Q = Gbar ⧸ Cbar`:
  let Q := Gbar ⧸ Cbar
  let πC : Gbar →* Q := QuotientGroup.mk' Cbar
  have hπC_surj : Function.Surjective πC := QuotientGroup.mk'_surjective Cbar
  have h5Q : IsExponentFive Q := by
    intro q; obtain ⟨g, rfl⟩ := hπC_surj q; rw [← map_pow, h5bar g, map_one]
  let aQ := πC abar
  let bQ := πC bbar
  have hcQ_map : πC cbar = commPlus aQ bQ := by
    dsimp [commPlus, aQ, bQ, cbar]; simp only [map_mul, map_inv]
  have hgen_Q : Subgroup.closure ({aQ, bQ} : Set Q) = ⊤ := by
    rw [← Set.image_pair, ← MonoidHom.map_closure, hgen_bar, Subgroup.map_top]
    exact MonoidHom.range_eq_top.mpr hπC_surj
  have hγ3_Gbar_der_le_Cbar : ⁅gammaTerm Gbar 3, gammaTerm Gbar 3⁆ ≤ Cbar := by
    rw [Subgroup.commutator_le]
    intro t₁ ht₁ t₂ ht₂
    have hcm : ⁅t₁, t₂⁆ ∈ gammaTerm Gbar 3 :=
      (gammaTerm Gbar 3).mul_mem
        ((gammaTerm Gbar 3).mul_mem ((gammaTerm Gbar 3).mul_mem ht₁ ht₂)
          ((gammaTerm Gbar 3).inv_mem ht₁))
        ((gammaTerm Gbar 3).inv_mem ht₂)
    refine ⟨hcm, ?_⟩
    have hsub : (⟨⁅t₁, t₂⁆, hcm⟩ : ↥(gammaTerm Gbar 3)) =
        ⟨t₁, ht₁⟩ * ⟨t₂, ht₂⟩ * ⟨t₁, ht₁⟩⁻¹ * ⟨t₂, ht₂⟩⁻¹ := by
      apply Subtype.ext; rfl
    rw [hsub, hΛa_mul, hΛa_mul, hΛa_mul, hΛa_inv, hΛa_inv]; abel
  have hγ3Q_eq : gammaTerm Q 3 = (gammaTerm Gbar 3).map πC :=
    (map_gammaTerm_surjective πC hπC_surj 3).symm
  have hγ3Q_abel : ∀ x ∈ gammaTerm Q 3, ∀ y ∈ gammaTerm Q 3, Commute x y := by
    rw [hγ3Q_eq]
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
    have h1 : πC ⁅t₁, t₂⁆ = 1 :=
      (QuotientGroup.eq_one_iff _).mpr
        (hγ3_Gbar_der_le_Cbar (Subgroup.commutator_mem_commutator ht₁ ht₂))
    change πC (t₁ * t₂ * t₁⁻¹ * t₂⁻¹) = 1 at h1
    simp only [map_mul, map_inv] at h1
    rw [commute_iff_eq]
    calc πC t₁ * πC t₂
        = (πC t₁ * πC t₂ * (πC t₁)⁻¹ * (πC t₂)⁻¹) * (πC t₂ * πC t₁) := by group
      _ = πC t₂ * πC t₁ := by rw [h1, one_mul]
  have hca_Q : commPlus (commPlus (commPlus aQ bQ) aQ) aQ = 1 := by
    have h1 : πC (commPlus (commPlus cbar abar) abar) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hchain_ca
    have hmap : πC (commPlus (commPlus cbar abar) abar) =
        commPlus (commPlus (commPlus aQ bQ) aQ) aQ := by
      dsimp [commPlus, cbar, aQ, bQ]; simp only [map_mul, map_inv]
    rwa [hmap] at h1
  have hcb_Q : commPlus (commPlus (commPlus aQ bQ) bQ) bQ = 1 := by
    have h1 : πC (commPlus (commPlus cbar bbar) bbar) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hchain_cb
    have hmap : πC (commPlus (commPlus cbar bbar) bbar) =
        commPlus (commPlus (commPlus aQ bQ) bQ) bQ := by
      dsimp [commPlus, cbar, aQ, bQ]; simp only [map_mul, map_inv]
    rwa [hmap] at h1
  have hcab_Q : commPlus (commPlus (commPlus aQ bQ) (aQ * bQ)) (aQ * bQ) = 1 := by
    have h1 : πC (commPlus (commPlus cbar (abar * bbar)) (abar * bbar)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hchain_cab
    have hmap : πC (commPlus (commPlus cbar (abar * bbar)) (abar * bbar)) =
        commPlus (commPlus (commPlus aQ bQ) (aQ * bQ)) (aQ * bQ) := by
      dsimp [commPlus, cbar, aQ, bQ]; simp only [map_mul, map_inv]
    rwa [hmap] at h1
  have hγ4_eq_γ5 : gammaTerm Q 4 = gammaTerm Q 5 :=
    gamma4_eq_gamma5_of_three_c_chains h5Q aQ bQ hgen_Q hγ3Q_abel hca_Q hcb_Q hcab_Q
  have hγ3Q_fin : Finite ↥(gammaTerm Q 3) := by
    have hex_pre : ∀ x : ↥(gammaTerm Q 3), ∃ t : ↥(gammaTerm Gbar 3), πC t.1 = x.1 := by
      rintro ⟨q, hq⟩
      rw [hγ3Q_eq] at hq
      rcases hq with ⟨t, ht, htx⟩
      exact ⟨⟨t, ht⟩, htx⟩
    choose f_pre hf_pre using hex_pre
    let injQ : ↥(gammaTerm Q 3) → WV := fun x ↦ Λa (f_pre x)
    have hinjQ : Function.Injective injQ := by
      intro x₁ x₂ heq
      change Λa (f_pre x₁) = Λa (f_pre x₂) at heq
      have hdiff : Λa ((f_pre x₁)⁻¹ * f_pre x₂) = 0 := by
        rw [hΛa_mul, hΛa_inv, heq, neg_add_cancel]
      have hmemC : (f_pre x₁).1⁻¹ * (f_pre x₂).1 ∈ Cbar :=
        ⟨((f_pre x₁)⁻¹ * f_pre x₂).2, hdiff⟩
      have hπ_eq : πC ((f_pre x₁).1⁻¹ * (f_pre x₂).1) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hmemC
      rw [map_mul, map_inv, hf_pre x₁, hf_pre x₂, inv_mul_eq_one] at hπ_eq
      exact Subtype.ext hπ_eq
    exact @Finite.of_injective _ _ hWV_fin injQ hinjQ
  have hγ4Q_fin : Finite ↥(gammaTerm Q 4) :=
    @Finite.of_injective _ _ hγ3Q_fin (Subgroup.inclusion (gammaTerm_succ_le 2))
      (Subgroup.inclusion_injective (gammaTerm_succ_le 2))
  have hγ4Q_bot : gammaTerm Q 4 = ⊥ :=
    @finite_normal_eq_commutator_top_eq_bot Q _ h5Q (gammaTerm Q 4) _ hγ4Q_fin hγ4_eq_γ5.symm
  have hγ4_le_Cbar : gammaTerm Gbar 4 ≤ Cbar := by
    intro w hw
    have hwQ : πC w ∈ gammaTerm Q 4 := by
      rw [← map_gammaTerm_surjective πC hπC_surj 4]
      exact ⟨w, hw, rfl⟩
    rw [hγ4Q_bot, Subgroup.mem_bot] at hwQ
    exact (QuotientGroup.eq_one_iff _).mp hwQ
  have hDbar_bot : Dbar = ⊥ :=
    three_mark_pairs_kill_defect h5bar abar bbar hgen_bar Vbar hVbar_conj Dbar hDbar_cent
      hdefect_le_Dbar hDbar_le_defect
      (fun w hw u hu ↦ hCbar_comm w (hγ4_le_Cbar hw) u hu)
      (fun u hu ↦ hR_bar (abar, bbar) (by simp [twelveBasePairs]) u hu)
      (fun u hu ↦ hR_bar (abar⁻¹, bbar) (by simp [twelveBasePairs]) u hu)
      (fun u hu ↦ hR_bar (bbar, abar) (by simp [twelveBasePairs]) u hu)
  exact hDbar_ne hDbar_bot

/-- **18-Base-Pair Finite-Class Descent (`SingleInput.md` §1, Kostrikin-free):** Immediate
corollary of `single_input_twelve_bases_finite_class` since `twelveBasePairs a b` is a sublist of
`eighteenBasePairs a b`. -/
theorem single_input_eighteen_bases_finite_class {G : Type*} [Group G]
    (h5 : IsExponentFive G) (a b : G)
    (hgen : Subgroup.closure ({a, b} : Set G) = ⊤)
    (v : G)
    (hV_fin : Finite ↥{u : G | ∃ g : G, u = g⁻¹ * v * g})
    (hR : ∀ p ∈ eighteenBasePairs a b,
      ∀ u ∈ ({u : G | ∃ g : G, u = g⁻¹ * v * g} : Set G),
        ∃ i j : Fin 5, i ≠ j ∧ modifiedPentagon p.1 p.2 i u = modifiedPentagon p.1 p.2 j u) :
    singleInputDefect a b (Subgroup.closure {u : G | ∃ g : G, u = g⁻¹ * v * g}) = ⊥ := by
  refine single_input_twelve_bases_finite_class h5 a b hgen v hV_fin (fun p hp ↦ hR p ?_)
  simp only [twelveBasePairs, eighteenBasePairs, List.mem_append] at hp ⊢
  rcases hp with ((h | h) | h) | h
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

/-! ### Section 2B: `SingleInput.md` §3 — External-Input Coordinate Separation (Traustason-Free) -/

/-- **Trivial Orbit Centralizer in a Simple Coordinate (`SingleInput.md` §3):** If `T ≤ H` is simple
(`IsSimpleGroup ↥T`) and `v : H` acts nontrivially on `T` (`∃ t₀ ∈ T, ¬ Commute t₀ v`), then no
nonidentity element of `T` centralizes the `T`-conjugacy orbit `v^T = {t⁻¹ * v * t ∣ t ∈ T}`. -/
theorem simple_coord_orbit_centralizer_trivial {H : Type*} [Group H]
    (T : Subgroup H) [IsSimpleGroup ↥T] (v : H) (hact : ∃ t₀ ∈ T, ¬ Commute t₀ v) :
    ∀ x ∈ T, (∀ u ∈ ({u : H | ∃ t ∈ T, u = t⁻¹ * v * t} : Set H), Commute x u) → x = 1 := by
  let VT : Set H := {u : H | ∃ t ∈ T, u = t⁻¹ * v * t}
  let M : Subgroup ↥T :=
    { carrier := {x : ↥T | ∀ u ∈ VT, Commute x.1 u}
      one_mem' := fun u _ ↦ Commute.one_left u
      mul_mem' := fun h1 h2 u hu ↦ (h1 u hu).mul_left (h2 u hu)
      inv_mem' := fun h1 u hu ↦ (h1 u hu).inv_left }
  have hM_norm : M.Normal := by
    refine ⟨fun x hx g u hu ↦ ?_⟩
    rcases hu with ⟨t, ht, rfl⟩
    have hu' : (t * g.1)⁻¹ * v * (t * g.1) ∈ VT := ⟨t * g.1, T.mul_mem ht g.2, rfl⟩
    have hc := hx _ hu'
    rw [commute_iff_eq] at hc ⊢
    calc (g.1 * x.1 * g.1⁻¹) * (t⁻¹ * v * t)
        = g.1 * (x.1 * ((t * g.1)⁻¹ * v * (t * g.1))) * g.1⁻¹ := by group
      _ = g.1 * (((t * g.1)⁻¹ * v * (t * g.1)) * x.1) * g.1⁻¹ := by rw [hc]
      _ = (t⁻¹ * v * t) * (g.1 * x.1 * g.1⁻¹) := by group
  have _ : M.Normal := hM_norm
  intro x hx hcomm
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal M with hbot | htop
  · have hm : (⟨x, hx⟩ : ↥T) ∈ M := hcomm
    rw [hbot, Subgroup.mem_bot] at hm
    exact congrArg Subtype.val hm
  · exfalso
    obtain ⟨t₀, ht₀, hnc⟩ := hact
    have hm : (⟨t₀, ht₀⟩ : ↥T) ∈ M := by rw [htop]; trivial
    have hv_in : v ∈ VT := ⟨1, T.one_mem, by simp⟩
    exact hnc (hm v hv_in)

/-- **External-Input Single-Coordinate Pentagon Separation (`SingleInput.md` §3, Kostrikin-free &
Traustason-free):** Let `H` be a group of exponent dividing `5`, `T ≤ H` be an infinite simple
subgroup (`Infinite ↥T`, `IsSimpleGroup ↥T`), and `v : H` be any element (possibly outside `T`)
that does not centralize `T` (`∃ t₀ ∈ T, ¬ Commute t₀ v`). Then for every distinct pair of indices
`i₀ ≠ j₀ : Fin 5`, there exist marks `x ∈ T` and `y ∈ T` such that
`modifiedPentagon x y i₀ v ≠ modifiedPentagon x y j₀ v`. -/
theorem single_input_external_coord_separation {H : Type*} [Group H]
    (h5 : IsExponentFive H) (T : Subgroup H) [Infinite ↥T] [IsSimpleGroup ↥T]
    (v : H) (hact : ∃ t₀ ∈ T, ¬ Commute t₀ v)
    (i₀ j₀ : Fin 5) (hij₀ : i₀ ≠ j₀) :
    ∃ x ∈ T, ∃ y ∈ T, modifiedPentagon x y i₀ v ≠ modifiedPentagon x y j₀ v := by
  by_contra hall
  push Not at hall
  let VT : Set H := {u : H | ∃ t ∈ T, u = t⁻¹ * v * t}
  have hVT_conj : ∀ u ∈ VT, ∀ t ∈ T, t⁻¹ * u * t ∈ VT := by
    rintro u ⟨s, hs, rfl⟩ t ht
    exact ⟨s * t, T.mul_mem hs ht, by group⟩
  -- Simultaneous conjugation gives `modifiedPentagon x y i₀ u = modifiedPentagon x y j₀ u` for all
  -- `x, y ∈ T` and `u ∈ VT`:
  have hfix0 : ∀ x ∈ T, ∀ y ∈ T, ∀ u ∈ VT,
      modifiedPentagon x y i₀ u = modifiedPentagon x y j₀ u := by
    rintro x hx y hy _ ⟨t, ht, rfl⟩
    have htx : t * x * t⁻¹ ∈ T := T.mul_mem (T.mul_mem ht hx) (T.inv_mem ht)
    have hty : t * y * t⁻¹ ∈ T := T.mul_mem (T.mul_mem ht hy) (T.inv_mem ht)
    have heq := hall (t * x * t⁻¹) htx (t * y * t⁻¹) hty
    have hconj_mod : ∀ k : Fin 5,
        t⁻¹ * modifiedPentagon (t * x * t⁻¹) (t * y * t⁻¹) k v * t =
          modifiedPentagon x y k (t⁻¹ * v * t) := by
      have hconj_pow : ∀ m : ℕ, (t * y * t⁻¹) ^ m = t * y ^ m * t⁻¹ := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ, ih, pow_succ]; group
      have hconj_cell : ∀ k : Fin 5,
          t⁻¹ * pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) k * t = pentagonCell x y k := by
        intro k
        dsimp [pentagonCell, pentagonConj, commPlus]
        rw [hconj_pow k.1, hconj_pow (3 * k.1)]; group
      intro k
      fin_cases k
      · dsimp [modifiedPentagon, paperConj]
        calc t⁻¹ * (v⁻¹ * pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 0 * v *
              pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 1 *
              pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 2 *
              pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 3 *
              pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 4) * t
            = (t⁻¹ * v * t)⁻¹ * (t⁻¹ * pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 0 * t) *
                (t⁻¹ * v * t) *
                (t⁻¹ * pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 1 * t) *
                (t⁻¹ * pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 2 * t) *
                (t⁻¹ * pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 3 * t) *
                (t⁻¹ * pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 4 * t) := by group
          _ = _ := by rw [hconj_cell 0, hconj_cell 1, hconj_cell 2, hconj_cell 3, hconj_cell 4]
      · dsimp [modifiedPentagon, paperConj]
        calc t⁻¹ * (pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 0 *
              (v⁻¹ * pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 1 * v) *
              pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 2 *
              pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 3 *
              pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 4) * t
            = (t⁻¹ * pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 0 * t) *
                ((t⁻¹ * v * t)⁻¹ * (t⁻¹ * pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 1 * t) *
                  (t⁻¹ * v * t)) *
                (t⁻¹ * pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 2 * t) *
                (t⁻¹ * pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 3 * t) *
                (t⁻¹ * pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 4 * t) := by group
          _ = _ := by rw [hconj_cell 0, hconj_cell 1, hconj_cell 2, hconj_cell 3, hconj_cell 4]
      · dsimp [modifiedPentagon, paperConj]
        calc t⁻¹ * (pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 0 *
              pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 1 *
              (v⁻¹ * pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 2 * v) *
              pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 3 *
              pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 4) * t
            = (t⁻¹ * pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 0 * t) *
                (t⁻¹ * pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 1 * t) *
                ((t⁻¹ * v * t)⁻¹ * (t⁻¹ * pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 2 * t) *
                  (t⁻¹ * v * t)) *
                (t⁻¹ * pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 3 * t) *
                (t⁻¹ * pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 4 * t) := by group
          _ = _ := by rw [hconj_cell 0, hconj_cell 1, hconj_cell 2, hconj_cell 3, hconj_cell 4]
      · dsimp [modifiedPentagon, paperConj]
        calc t⁻¹ * (pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 0 *
              pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 1 *
              pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 2 *
              (v⁻¹ * pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 3 * v) *
              pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 4) * t
            = (t⁻¹ * pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 0 * t) *
                (t⁻¹ * pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 1 * t) *
                (t⁻¹ * pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 2 * t) *
                ((t⁻¹ * v * t)⁻¹ * (t⁻¹ * pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 3 * t) *
                  (t⁻¹ * v * t)) *
                (t⁻¹ * pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 4 * t) := by group
          _ = _ := by rw [hconj_cell 0, hconj_cell 1, hconj_cell 2, hconj_cell 3, hconj_cell 4]
      · dsimp [modifiedPentagon, paperConj]
        calc t⁻¹ * (pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 0 *
              pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 1 *
              pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 2 *
              pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 3 *
              (v⁻¹ * pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 4 * v)) * t
            = (t⁻¹ * pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 0 * t) *
                (t⁻¹ * pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 1 * t) *
                (t⁻¹ * pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 2 * t) *
                (t⁻¹ * pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 3 * t) *
                ((t⁻¹ * v * t)⁻¹ * (t⁻¹ * pentagonCell (t * x * t⁻¹) (t * y * t⁻¹) 4 * t) *
                  (t⁻¹ * v * t)) := by group
          _ = _ := by rw [hconj_cell 0, hconj_cell 1, hconj_cell 2, hconj_cell 3, hconj_cell 4]
    rw [← hconj_mod i₀, ← hconj_mod j₀, heq]
  -- Arrange `i < j` and deduce `[P_k(x, y), u] = ([P_{k+1}(x, y)⁻¹, u])⁻¹` for all `x, y ∈ T`:
  have hij_ord : ∃ i j : Fin 5, i.1 < j.1 ∧
      ∀ x ∈ T, ∀ y ∈ T, ∀ u ∈ VT, modifiedPentagon x y i u = modifiedPentagon x y j u := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij₀) with hlt | hgt
    · exact ⟨i₀, j₀, hlt, hfix0⟩
    · exact ⟨j₀, i₀, hgt, fun x hx y hy u hu ↦ (hfix0 x hx y hy u hu).symm⟩
  obtain ⟨i, j, hij_lt, hfix⟩ := hij_ord
  let d : Fin 5 := j - i
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr (ne_of_gt hij_lt)
  have hstep1 : ∀ x ∈ T, ∀ y ∈ T, ∀ (k : Fin 5) (u : H), u ∈ VT →
      paperComm (pentagonCell x y k) u = (paperComm (pentagonCell x y (k + 1))⁻¹ u)⁻¹ := by
    intro x hx y hy k u hu
    have hdiff_ij : ∀ x' ∈ T, ∀ y' ∈ T, ∀ u' ∈ VT,
        paperComm (pentagonCell x' y' j) u' =
          paperConj (paperComm (pentagonCell x' y' i) u')
            (cycleStepProd (pentagonCell x' y') i d.1) := by
      intro x' hx' y' hy' u' hu'
      have hm := congrArg ((j2Pentagon x' y')⁻¹ * ·) (hfix x' hx' y' hy' u' hu')
      rw [modifiedPentagon_diff_eq, modifiedPentagon_diff_eq] at hm
      have hsuf : pentagonSuffix x' y' i =
          cycleStepProd (pentagonCell x' y') i (j - i).1 * pentagonSuffix x' y' j := by
        revert hij_lt
        fin_cases i <;> fin_cases j <;> intro hij_lt
        all_goals
          first
          | exact absurd hij_lt (by decide)
          | (dsimp [pentagonSuffix, cycleStepProd]; group)
      rw [hsuf, ← paperConj_mul] at hm
      dsimp only [paperConj] at hm ⊢
      calc paperComm (pentagonCell x' y' j) u'
          = pentagonSuffix x' y' j *
              ((pentagonSuffix x' y' j)⁻¹ * paperComm (pentagonCell x' y' j) u' *
                pentagonSuffix x' y' j) * (pentagonSuffix x' y' j)⁻¹ := by group
        _ = pentagonSuffix x' y' j *
              ((pentagonSuffix x' y' j)⁻¹ *
                ((cycleStepProd (pentagonCell x' y') i d.1)⁻¹ *
                  paperComm (pentagonCell x' y' i) u' *
                  cycleStepProd (pentagonCell x' y') i d.1) *
                pentagonSuffix x' y' j) * (pentagonSuffix x' y' j)⁻¹ := by rw [← hm]
        _ = (cycleStepProd (pentagonCell x' y') i d.1)⁻¹ *
              paperComm (pentagonCell x' y' i) u' *
              cycleStepProd (pentagonCell x' y') i d.1 := by group
    have hstep_all : ∀ m : Fin 5,
        paperComm (pentagonCell x y (m + d)) u =
          paperConj (paperComm (pentagonCell x y m) u)
            (cycleStepProd (pentagonCell x y) m d.1) := by
      intro m
      let h : Fin 5 := m - i
      have hih : i + h = m := add_sub_cancel i m
      have hjh : j + h = m + d := by dsimp [h, d]; abel
      let yh := y ^ h.1
      have hyh_T : yh ∈ T := T.pow_mem hy h.1
      have hu' : yh * u * yh⁻¹ ∈ VT := by simpa using hVT_conj u hu yh⁻¹ (T.inv_mem hyh_T)
      have hx' : x * y ^ (3 * h.1) ∈ T := T.mul_mem hx (T.pow_mem hy (3 * h.1))
      have hsh := hdiff_ij (x * y ^ (3 * h.1)) hx' y hy (yh * u * yh⁻¹) hu'
      rw [pentagonCell_shear_shift x y (h5 y) j h,
        pentagonCell_shear_shift x y (h5 y) i h, hih, hjh] at hsh
      have hprod_sh :
          cycleStepProd (pentagonCell (x * y ^ (3 * h.1)) y) i d.1 =
            yh * cycleStepProd (pentagonCell x y) m d.1 * yh⁻¹ := by
        have hgen_sh : ∀ r : ℕ,
            cycleStepProd (pentagonCell (x * y ^ (3 * h.1)) y) i r =
              yh * cycleStepProd (pentagonCell x y) m r * yh⁻¹ := by
          intro r
          induction r with
          | zero => dsimp [cycleStepProd]; group
          | succ r ihr =>
            dsimp [cycleStepProd]
            rw [ihr, pentagonCell_shear_shift x y (h5 y) _ h]
            have hidx : i + ⟨(r + 1) % 5, Nat.mod_lt _ (by decide)⟩ + h =
                m + ⟨(r + 1) % 5, Nat.mod_lt _ (by decide)⟩ := by
              rw [← hih]; abel
            rw [hidx]; dsimp only [yh]; group
        exact hgen_sh d.1
      rw [hprod_sh] at hsh
      have hcomm_conj : ∀ w : H,
          paperComm (yh * w * yh⁻¹) (yh * u * yh⁻¹) = yh * paperComm w u * yh⁻¹ := by
        intro w; dsimp [paperComm, paperConj]; group
      rw [hcomm_conj, hcomm_conj] at hsh
      have hrhs : paperConj (yh * paperComm (pentagonCell x y m) u * yh⁻¹)
          (yh * cycleStepProd (pentagonCell x y) m d.1 * yh⁻¹) =
            yh * paperConj (paperComm (pentagonCell x y m) u)
              (cycleStepProd (pentagonCell x y) m d.1) * yh⁻¹ := by
        dsimp [paperConj]; group
      rw [hrhs] at hsh
      have hinj := congrArg (fun z ↦ yh⁻¹ * z * yh) hsh
      calc paperComm (pentagonCell x y (m + d)) u
          = yh⁻¹ * (yh * paperComm (pentagonCell x y (m + d)) u * yh⁻¹) * yh := by group
        _ = yh⁻¹ * (yh * paperConj (paperComm (pentagonCell x y m) u)
              (cycleStepProd (pentagonCell x y) m d.1) * yh⁻¹) * yh := by rw [hinj]
        _ = paperConj (paperComm (pentagonCell x y m) u)
              (cycleStepProd (pentagonCell x y) m d.1) := by group
    exact (defect_step_one_of_step_d h5 (pentagonCell x y) u d hd_ne hstep_all k).2
  -- Because `C_T(VT) = 1` (`simple_coord_orbit_centralizer_trivial`), equal commutators against
  -- `VT` force literal equality inside `T`!
  have heq_in_T_of_comm : ∀ s₁ ∈ T, ∀ s₂ ∈ T,
      (∀ u ∈ VT, paperComm s₁ u = paperComm s₂ u) → s₁ = s₂ := by
    intro s₁ hs₁ s₂ hs₂ hcomm
    have hcent : ∀ u ∈ VT, Commute (s₂ * s₁⁻¹) u := by
      intro u hu
      have hv1 := hcomm u hu
      dsimp [paperComm, paperConj] at hv1
      have hv_inv : (s₂ * s₁⁻¹) * u⁻¹ = u⁻¹ * (s₂ * s₁⁻¹) := by
        calc (s₂ * s₁⁻¹) * u⁻¹ = s₂ * (s₁⁻¹ * (u⁻¹ * s₁ * u)) * u⁻¹ * s₁⁻¹ := by group
          _ = s₂ * (s₂⁻¹ * (u⁻¹ * s₂ * u)) * u⁻¹ * s₁⁻¹ := by rw [hv1]
          _ = u⁻¹ * (s₂ * s₁⁻¹) := by group
      rw [commute_iff_eq]
      calc (s₂ * s₁⁻¹) * u = u * ((u⁻¹ * (s₂ * s₁⁻¹)) * u) := by group
        _ = u * (((s₂ * s₁⁻¹) * u⁻¹) * u) := by rw [← hv_inv]
        _ = u * (s₂ * s₁⁻¹) := by group
    have h1 := simple_coord_orbit_centralizer_trivial T v hact
      (s₂ * s₁⁻¹) (T.mul_mem hs₂ (T.inv_mem hs₁)) hcent
    exact (mul_inv_eq_one.mp h1).symm
  -- Now prove `↥T` is `2`-Engel (`∀ x₀ y₀ : ↥T, Commute x₀ ⁅x₀, y₀⁆`) by applying
  -- `law_tuples_step_words_generate` on each pair subgroup `A = ⟨x₀, y₀⟩ ≤ T`!
  have h5T : IsExponentFive ↥T := fun x ↦ Subtype.ext (h5 x.1)
  have h2engel : ∀ x₀ y₀ : ↥T, Commute x₀ ⁅x₀, y₀⁆ := by
    intro x₀ y₀
    let A : Subgroup ↥T := Subgroup.closure ({x₀, y₀} : Set ↥T)
    let aA : ↥A := ⟨x₀, Subgroup.subset_closure (by simp)⟩
    let bA : ↥A := ⟨y₀, Subgroup.subset_closure (by simp)⟩
    have hgenA : Subgroup.closure ({aA, bA} : Set ↥A) = ⊤ := by
      rw [eq_top_iff]
      intro w _
      rcases w with ⟨w, hw⟩
      have hmap : w ∈ (Subgroup.closure ({aA, bA} : Set ↥A)).map A.subtype := by
        rw [MonoidHom.map_closure, Set.image_pair]
        exact hw
      rcases hmap with ⟨w', hw', hval⟩
      have heq_w : w' = ⟨w, hw⟩ := Subtype.ext hval
      rwa [← heq_w]
    have h5A : IsExponentFive ↥A := fun g ↦ Subtype.ext (h5T g.1)
    let cA : ↥A := commPlus aA bA
    let SuccRelA : ↥A → ↥A → Prop := fun w₁ w₂ ↦
      ∀ u ∈ VT, paperComm w₁.1.1 u = (paperComm w₂.1.1⁻¹ u)⁻¹
    have hSucc_unique : ∀ {w w₁ w₂ : ↥A}, SuccRelA w w₁ → SuccRelA w w₂ → w₁ = w₂ := by
      intro w w₁ w₂ h1 h2
      have hcomm_inv : ∀ u ∈ VT, paperComm w₁.1.1⁻¹ u = paperComm w₂.1.1⁻¹ u := by
        intro u hu
        exact inv_injective ((h1 u hu).symm.trans (h2 u hu))
      have hinv_eq : w₁.1.1⁻¹ = w₂.1.1⁻¹ :=
        heq_in_T_of_comm _ (T.inv_mem w₁.1.2) _ (T.inv_mem w₂.1.2) hcomm_inv
      exact Subtype.ext (Subtype.ext (inv_injective hinv_eq))
    have hSucc_conj : ∀ {w₁ w₂ : ↥A}, SuccRelA w₁ w₂ → ∀ g : ↥A,
        SuccRelA (g⁻¹ * w₁ * g) (g⁻¹ * w₂ * g) := by
      intro w₁ w₂ hrel g u hu
      have hgu : g.1.1 * u * g.1.1⁻¹ ∈ VT := by
        simpa using hVT_conj u hu g.1.1⁻¹ (T.inv_mem g.1.2)
      have h1 := hrel (g.1.1 * u * g.1.1⁻¹) hgu
      have hl : paperComm (g⁻¹ * w₁ * g).1.1 u =
          g.1.1⁻¹ * paperComm w₁.1.1 (g.1.1 * u * g.1.1⁻¹) * g.1.1 := by
        change paperComm (g.1.1⁻¹ * w₁.1.1 * g.1.1) u = _
        dsimp [paperComm, paperConj]; group
      have hr : (paperComm (g⁻¹ * w₂ * g).1.1⁻¹ u)⁻¹ =
          g.1.1⁻¹ * (paperComm w₂.1.1⁻¹ (g.1.1 * u * g.1.1⁻¹))⁻¹ * g.1.1 := by
        change (paperComm (g.1.1⁻¹ * w₂.1.1 * g.1.1)⁻¹ u)⁻¹ = _
        dsimp [paperComm, paperConj]; group
      rw [hl, hr, h1]
    let z : Fin 5 → ↥A := fun k ↦ aA⁻¹ * pentagonCell aA bA k * aA
    have hz0 : z 0 = cA := by
      dsimp [z, pentagonCell, pentagonConj]
      change aA⁻¹ * ((bA ^ (0 : ℕ))⁻¹ * aA * bA ^ (0 : ℕ) * commPlus aA bA *
        ((bA ^ (0 : ℕ))⁻¹ * aA * bA ^ (0 : ℕ))⁻¹) * aA = cA
      dsimp [cA]
      simp only [pow_zero, inv_one, one_mul, mul_one]
      group
    have hcell_val : ∀ (x' y' : ↥A) (k : Fin 5),
        (pentagonCell x' y' k).1.1 = pentagonCell x'.1.1 y'.1.1 k :=
      fun _ _ _ ↦ rfl
    have hz_succ : ∀ k : Fin 5, SuccRelA (z k) (z (k + 1)) := by
      intro k u hu
      have hau : aA.1.1 * u * aA.1.1⁻¹ ∈ VT := by
        simpa using hVT_conj u hu aA.1.1⁻¹ (T.inv_mem aA.1.2)
      have h1 := hstep1 aA.1.1 aA.1.2 bA.1.1 bA.1.2 k (aA.1.1 * u * aA.1.1⁻¹) hau
      have hzk : (z k).1.1 = aA.1.1⁻¹ * pentagonCell aA.1.1 bA.1.1 k * aA.1.1 := by
        change aA.1.1⁻¹ * (pentagonCell aA bA k).1.1 * aA.1.1 = _
        rw [hcell_val]
      have hzk1 : (z (k + 1)).1.1 = aA.1.1⁻¹ * pentagonCell aA.1.1 bA.1.1 (k + 1) * aA.1.1 := by
        change aA.1.1⁻¹ * (pentagonCell aA bA (k + 1)).1.1 * aA.1.1 = _
        rw [hcell_val]
      rw [hzk, hzk1]
      calc paperComm (aA.1.1⁻¹ * pentagonCell aA.1.1 bA.1.1 k * aA.1.1) u
          = aA.1.1⁻¹ * paperComm (pentagonCell aA.1.1 bA.1.1 k) (aA.1.1 * u * aA.1.1⁻¹) *
              aA.1.1 := by dsimp [paperComm, paperConj]; group
        _ = aA.1.1⁻¹ *
              (paperComm (pentagonCell aA.1.1 bA.1.1 (k + 1))⁻¹ (aA.1.1 * u * aA.1.1⁻¹))⁻¹ *
              aA.1.1 := by rw [h1]
        _ = (paperComm (aA.1.1⁻¹ * pentagonCell aA.1.1 bA.1.1 (k + 1) * aA.1.1)⁻¹ u)⁻¹ := by
            dsimp [paperComm, paperConj]; group
    have hstep_z0 : ∀ x' y' : ↥A, commPlus x' y' = cA →
        SuccRelA (z 0) ((lawTupleStepWord x' y')⁻¹ * z 0 * lawTupleStepWord x' y') := by
      intro x' y' hcp u hu
      have hP0 : x'⁻¹ * pentagonCell x' y' 0 * x' = z 0 := by
        rw [hz0]; dsimp [pentagonCell, pentagonConj]; rw [hcp]; simp; group
      have hP1 : x'⁻¹ * pentagonCell x' y' 1 * x' =
          (lawTupleStepWord x' y')⁻¹ * z 0 * lawTupleStepWord x' y' := by
        rw [hz0]; dsimp [pentagonCell, pentagonConj, lawTupleStepWord]; rw [hcp]
        have hy3 : y' ^ (3 * 1) = (y' ^ 2)⁻¹ := by
          apply mul_left_cancel (a := y' ^ 2)
          rw [mul_inv_cancel, ← pow_add, show 2 + 3 * 1 = 5 from rfl, h5A y']
        rw [pow_one, hy3]; group
      rw [← hP1, ← hP0]
      have hxu : x'.1.1 * u * x'.1.1⁻¹ ∈ VT := by
        simpa using hVT_conj u hu x'.1.1⁻¹ (T.inv_mem x'.1.2)
      have h1 := hstep1 x'.1.1 x'.1.2 y'.1.1 y'.1.2 0 (x'.1.1 * u * x'.1.1⁻¹) hxu
      rw [show (0 : Fin 5) + 1 = 1 from rfl] at h1
      have hv0 : (x'⁻¹ * pentagonCell x' y' 0 * x').1.1 =
          x'.1.1⁻¹ * pentagonCell x'.1.1 y'.1.1 0 * x'.1.1 := by
        change x'.1.1⁻¹ * (pentagonCell x' y' 0).1.1 * x'.1.1 = _; rw [hcell_val]
      have hv1 : (x'⁻¹ * pentagonCell x' y' 1 * x').1.1 =
          x'.1.1⁻¹ * pentagonCell x'.1.1 y'.1.1 1 * x'.1.1 := by
        change x'.1.1⁻¹ * (pentagonCell x' y' 1).1.1 * x'.1.1 = _; rw [hcell_val]
      rw [hv0, hv1]
      calc paperComm (x'.1.1⁻¹ * pentagonCell x'.1.1 y'.1.1 0 * x'.1.1) u
          = x'.1.1⁻¹ * paperComm (pentagonCell x'.1.1 y'.1.1 0) (x'.1.1 * u * x'.1.1⁻¹) *
              x'.1.1 := by dsimp [paperComm, paperConj]; group
        _ = x'.1.1⁻¹ *
              (paperComm (pentagonCell x'.1.1 y'.1.1 1)⁻¹ (x'.1.1 * u * x'.1.1⁻¹))⁻¹ *
              x'.1.1 := by rw [h1]
        _ = (paperComm (x'.1.1⁻¹ * pentagonCell x'.1.1 y'.1.1 1 * x'.1.1)⁻¹ u)⁻¹ := by
            dsimp [paperComm, paperConj]; group
    have hstep_all_z : ∀ x' y' : ↥A, commPlus x' y' = cA → ∀ k : Fin 5,
        (lawTupleStepWord x' y')⁻¹ * z k * lawTupleStepWord x' y' = z (k + 1) := by
      intro x' y' hcp
      let h := lawTupleStepWord x' y'
      have hstep_next : ∀ k : Fin 5,
          h⁻¹ * z k * h = z (k + 1) → h⁻¹ * z (k + 1) * h = z (k + 1 + 1) := by
        intro k hk
        have hrel := hSucc_conj (hz_succ k) h
        rw [hk] at hrel
        exact (hSucc_unique (hz_succ (k + 1)) hrel).symm
      have h0 : h⁻¹ * z 0 * h = z (0 + 1) := (hSucc_unique (hz_succ 0) (hstep_z0 x' y' hcp)).symm
      have h1 : h⁻¹ * z 1 * h = z (1 + 1) := hstep_next 0 h0
      have h2 : h⁻¹ * z 2 * h = z (2 + 1) := hstep_next 1 h1
      have h3 : h⁻¹ * z 3 * h = z (3 + 1) := hstep_next 2 h2
      have h4 : h⁻¹ * z 4 * h = z (4 + 1) := hstep_next 3 h3
      intro k; fin_cases k
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
    let A_shift : Subgroup ↥A :=
      { carrier := {g : ↥A | ∃ s : Fin 5, ∀ k : Fin 5, g⁻¹ * z k * g = z (k + s)}
        one_mem' := ⟨0, fun k ↦ by simp⟩
        mul_mem' := by
          rintro g₁ g₂ ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
          refine ⟨s₁ + s₂, fun k ↦ ?_⟩
          calc (g₁ * g₂)⁻¹ * z k * (g₁ * g₂)
              = g₂⁻¹ * (g₁⁻¹ * z k * g₁) * g₂ := by group
            _ = g₂⁻¹ * z (k + s₁) * g₂ := by rw [hs₁ k]
            _ = z (k + (s₁ + s₂)) := by rw [hs₂ (k + s₁), add_assoc]
        inv_mem' := by
          rintro g ⟨s, hs⟩
          refine ⟨-s, fun k ↦ ?_⟩
          have h1 := hs (k - s)
          rw [sub_add_cancel] at h1
          calc (g⁻¹)⁻¹ * z k * g⁻¹ = g * (g⁻¹ * z (k - s) * g) * g⁻¹ := by rw [h1]; simp
            _ = z (k + -s) := by rw [← sub_eq_add_neg]; group }
    have hA_shift_top : A_shift = ⊤ :=
      law_tuples_step_words_generate h5A aA bA hgenA A_shift
        (fun x' y' _ hcp ↦ ⟨1, hstep_all_z x' y' hcp⟩)
    have hz01 : z 0 = z 1 := by
      by_contra hne01
      have hdist : Function.Injective z := by
        have hstep_det : ∀ p q : Fin 5, z p = z q → z (p + 1) = z (q + 1) := by
          intro p q hpq
          exact hSucc_unique (hz_succ p) (hpq ▸ hz_succ q)
        have hne40 : z 4 ≠ z 0 := fun h ↦ hne01 (hstep_det 4 0 h)
        have hne34 : z 3 ≠ z 4 := fun h ↦ hne40 (hstep_det 3 4 h)
        have hne23 : z 2 ≠ z 3 := fun h ↦ hne34 (hstep_det 2 3 h)
        have hne12 : z 1 ≠ z 2 := fun h ↦ hne23 (hstep_det 1 2 h)
        have hstep2_det : ∀ p q : Fin 5, z p = z q → z (p + 2) = z (q + 2) := by
          intro p q hpq
          have h1 := hstep_det (p + 1) (q + 1) (hstep_det p q hpq)
          rwa [show p + 1 + 1 = p + 2 from by abel, show q + 1 + 1 = q + 2 from by abel] at h1
        have hne_step1 : ∀ p : Fin 5, z p ≠ z (p + 1) := by
          intro p; fin_cases p
          · exact hne01
          · exact hne12
          · exact hne23
          · exact hne34
          · exact hne40
        have hne_step2 : ∀ p : Fin 5, z p ≠ z (p + 2) := by
          intro p hp
          have hp2 : z (p + 2) = z (p + 2 + 2) := hstep2_det p (p + 2) hp
          have hp4 : z (p + 2 + 2) = z (p + 2 + 2 + 2) := hstep2_det (p + 2) (p + 2 + 2) hp2
          have h6 : p + 2 + 2 + 2 = p + 1 := by fin_cases p <;> rfl
          rw [h6] at hp4
          exact hne_step1 p (hp.trans (hp2.trans hp4))
        intro p q hpq
        fin_cases p <;> fin_cases q <;> first
          | rfl
          | exact (hne_step1 _ hpq).elim
          | exact (hne_step1 _ hpq.symm).elim
          | exact (hne_step2 _ hpq).elim
          | exact (hne_step2 _ hpq.symm).elim
      have hex_sh : ∀ g : ↥A, ∃ s : Fin 5, ∀ k : Fin 5, g⁻¹ * z k * g = z (k + s) := by
        intro g; have hgA : g ∈ A_shift := by rw [hA_shift_top]; trivial
        exact hgA
      obtain ⟨α, hα⟩ := hex_sh aA
      obtain ⟨β, hβ⟩ := hex_sh bA
      have hsh_of : ∀ {g : ↥A} {s : Fin 5},
          (∀ k, g⁻¹ * z k * g = z (k + s)) → (∀ k, (g⁻¹)⁻¹ * z k * g⁻¹ = z (k + (-s))) := by
        intro g s hs k
        have h1 := hs (k - s)
        rw [sub_add_cancel] at h1
        calc (g⁻¹)⁻¹ * z k * g⁻¹ = g * (g⁻¹ * z (k - s) * g) * g⁻¹ := by rw [h1]; simp
          _ = z (k + -s) := by rw [← sub_eq_add_neg]; group
      have hsh_mul : ∀ {g₁ g₂ : ↥A} {s₁ s₂ : Fin 5},
          (∀ k, g₁⁻¹ * z k * g₁ = z (k + s₁)) → (∀ k, g₂⁻¹ * z k * g₂ = z (k + s₂)) →
          (∀ k, (g₁ * g₂)⁻¹ * z k * (g₁ * g₂) = z (k + (s₁ + s₂))) := by
        intro g₁ g₂ s₁ s₂ h1 h2 k
        calc (g₁ * g₂)⁻¹ * z k * (g₁ * g₂) = g₂⁻¹ * (g₁⁻¹ * z k * g₁) * g₂ := by group
          _ = g₂⁻¹ * z (k + s₁) * g₂ := by rw [h1 k]
          _ = z (k + (s₁ + s₂)) := by rw [h2 (k + s₁), add_assoc]
      have h1_pair : β + β + (-α) + β + α = (1 : Fin 5) := by
        have hw1 : ∀ k, (lawTupleStepWord aA bA)⁻¹ * z k * lawTupleStepWord aA bA =
            z (k + (β + β + (-α) + β + α)) := by
          dsimp [lawTupleStepWord]; rw [sq]
          exact hsh_mul (hsh_mul (hsh_mul (hsh_mul hβ hβ) (hsh_of hα)) hβ) hα
        simpa using hdist ((hw1 0).symm.trans (hstep_all_z aA bA rfl 0))
      have hcp2 : commPlus (aA * bA * aA⁻¹) aA⁻¹ = cA := by dsimp [commPlus, cA]; group
      have hw2_eq : lawTupleStepWord (aA * bA * aA⁻¹) aA⁻¹ = aA⁻¹ * bA⁻¹ * aA⁻¹ * bA * aA⁻¹ := by
        dsimp [lawTupleStepWord]; rw [sq]; group
      have h2_pair : (-α) + (-β) + (-α) + β + (-α) = (1 : Fin 5) := by
        have hw2 : ∀ k,
            (lawTupleStepWord (aA * bA * aA⁻¹) aA⁻¹)⁻¹ * z k *
              lawTupleStepWord (aA * bA * aA⁻¹) aA⁻¹ =
              z (k + ((-α) + (-β) + (-α) + β + (-α))) := by
          rw [hw2_eq]
          exact hsh_mul (hsh_mul (hsh_mul (hsh_mul (hsh_of hα) (hsh_of hβ)) (hsh_of hα)) hβ)
            (hsh_of hα)
        simpa using hdist ((hw2 0).symm.trans (hstep_all_z (aA * bA * aA⁻¹) aA⁻¹ hcp2 0))
      let uA := aA * bA
      have hcp3 : commPlus (uA * bA * uA⁻¹) uA⁻¹ = cA := by dsimp [commPlus, uA, cA]; group
      have hw3_eq : lawTupleStepWord (uA * bA * uA⁻¹) uA⁻¹ = uA⁻¹ * bA⁻¹ * uA⁻¹ * bA * uA⁻¹ := by
        dsimp [lawTupleStepWord]; rw [sq]; group
      have hu_sh : ∀ k, uA⁻¹ * z k * uA = z (k + (α + β)) := hsh_mul hα hβ
      have h3_pair : (-(α + β)) + (-β) + (-(α + β)) + β + (-(α + β)) = (1 : Fin 5) := by
        have hw3 : ∀ k,
            (lawTupleStepWord (uA * bA * uA⁻¹) uA⁻¹)⁻¹ * z k *
              lawTupleStepWord (uA * bA * uA⁻¹) uA⁻¹ =
              z (k + ((-(α + β)) + (-β) + (-(α + β)) + β + (-(α + β)))) := by
          rw [hw3_eq]
          exact hsh_mul (hsh_mul (hsh_mul (hsh_mul (hsh_of hu_sh) (hsh_of hβ))
            (hsh_of hu_sh)) hβ) (hsh_of hu_sh)
        simpa using hdist ((hw3 0).symm.trans (hstep_all_z (uA * bA * uA⁻¹) uA⁻¹ hcp3 0))
      revert h1_pair h2_pair h3_pair
      fin_cases α <;> fin_cases β <;> decide
    have hz_const : ∀ k : Fin 5, z k = z 0 := by
      have h0rel : SuccRelA (z 0) (z 0) := by
        have hr := hz_succ 0
        rwa [show (0 : Fin 5) + 1 = 1 from rfl, ← hz01] at hr
      have hz1 : z 1 = z 0 := hz01.symm
      have hz2 : z 2 = z 0 := hSucc_unique (hz1 ▸ hz_succ 1) h0rel
      have hz3 : z 3 = z 0 := hSucc_unique (hz2 ▸ hz_succ 2) h0rel
      have hz4 : z 4 = z 0 := hSucc_unique (hz3 ▸ hz_succ 3) h0rel
      intro k; fin_cases k
      · rfl
      · exact hz1
      · exact hz2
      · exact hz3
      · exact hz4
    have haA_in : aA ∈ A_shift := by rw [hA_shift_top]; trivial
    rcases haA_in with ⟨s, hs⟩
    have h0 := hs 0
    rw [hz_const (0 + s), hz0] at h0
    have hcommA : Commute aA cA := by
      rw [commute_iff_eq]
      calc aA * cA = aA * (aA⁻¹ * cA * aA) := by rw [h0]
        _ = cA * aA := by group
    exact Commute.map hcommA A.subtype
  -- Apply Levi's `2`-Engel class-`2` theorem (`two_engel_class_two_of_exp_five`, no Traustason!):
  have hclass2 : ⁅(⊤ : Subgroup ↥T), (⊤ : Subgroup ↥T)⁆ ≤ Subgroup.center ↥T := by
    rw [Subgroup.commutator_le]
    intro x _ y _
    rw [Subgroup.mem_center_iff]
    intro z
    have h1 : ⁅x, y⁆ * z * ⁅x, y⁆⁻¹ * z⁻¹ = 1 := two_engel_class_two_of_exp_five h5T h2engel x y z
    calc z * ⁅x, y⁆ = 1 * (z * ⁅x, y⁆) := (one_mul _).symm
      _ = (⁅x, y⁆ * z * ⁅x, y⁆⁻¹ * z⁻¹) * (z * ⁅x, y⁆) := by rw [h1]
      _ = ⁅x, y⁆ * z := by group
  -- An infinite simple group of exponent dividing `5` cannot have nilpotency class `≤ 2`:
  have hZ_top : Subgroup.center ↥T = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center ↥T) with hbot | htop
    · rw [hbot] at hclass2
      rw [eq_top_iff]
      intro y _
      rw [Subgroup.mem_center_iff]
      intro x
      have hcm : ⁅x, y⁆ ∈ (⊥ : Subgroup ↥T) :=
        hclass2 (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))
      rw [Subgroup.mem_bot] at hcm
      change x * y * x⁻¹ * y⁻¹ = 1 at hcm
      calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
        _ = y * x := by rw [hcm, one_mul]
    · exact htop
  -- Since `Subgroup.center ↥T = ⊤`, `↥T` is abelian; any `1 ≠ x ∈ ↥T` generates a normal subgroup
  -- of size `≤ 5`, which must equal `⊤` by simplicity, contradicting `Infinite ↥T`!
  obtain ⟨x₁, hx₁_ne⟩ := exists_ne (1 : ↥T)
  let PowX : Subgroup ↥T :=
    { carrier := {y : ↥T | ∃ k : Fin 5, y = x₁ ^ k.1}
      one_mem' := ⟨0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
        refine ⟨⟨(k₁.1 + k₂.1) % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
        rw [← pow_add]
        exact pow_mod_five_eq x₁ (h5T x₁) (k₁.1 + k₂.1)
      inv_mem' := by
        rintro _ ⟨k, rfl⟩
        refine ⟨⟨(4 * k.1) % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
        rw [← pow_mod_five_eq x₁ (h5T x₁) (4 * k.1)]
        apply mul_left_cancel (a := x₁ ^ k.1)
        rw [mul_inv_cancel, ← pow_add, show k.1 + 4 * k.1 = 5 * k.1 from by omega,
          pow_mul, h5T x₁, one_pow] }
  have hPowX_norm : PowX.Normal := by
    refine ⟨fun y hy g ↦ ?_⟩
    have hgZ : y ∈ Subgroup.center ↥T := by rw [hZ_top]; trivial
    have hgy : g * y = y * g := Subgroup.mem_center_iff.mp hgZ g
    have hconj : g * y * g⁻¹ = y := by
      calc g * y * g⁻¹ = (y * g) * g⁻¹ := by rw [hgy]
        _ = y := by group
    rwa [hconj]
  have _ : PowX.Normal := hPowX_norm
  have hPowX_top : PowX = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal PowX with hbot | htop
    · exfalso
      have hx_in : x₁ ∈ PowX := ⟨1, (pow_one x₁).symm⟩
      rw [hbot, Subgroup.mem_bot] at hx_in
      exact hx₁_ne hx_in
    · exact htop
  have hT_fin : Finite ↥T := by
    refine Finite.of_surjective (fun k : Fin 5 ↦ x₁ ^ k.1) ?_
    intro y
    have hy : y ∈ PowX := by rw [hPowX_top]; trivial
    rcases hy with ⟨k, rfl⟩
    exact ⟨k, rfl⟩
  exact @not_finite ↥T _ hT_fin

/-- **4-Coordinate Refinement Obstruction (`SingleInput.md` §3):** Let `K ≤ G` surject jointly onto
`4` infinite simple subgroups `T m ≤ H m` (`m : Fin 4`) along homomorphisms `π m : G →* H m` into
groups `H m` of exponent dividing `5`. If `v : G` acts nontrivially on all four simple coordinates
(`∀ m : Fin 4, ∃ t₀ ∈ T m, ¬ Commute t₀ (π m v)`), then there exist marks `x ∈ K` and `y ∈ K`
making all five modified pentagons `modifiedPentagon x y i v` (`i : Fin 5`) pairwise distinct. -/
theorem single_input_at_most_three_simple_coords {G : Type*} [Group G]
    (K : Subgroup G)
    (H : Fin 4 → Type*) [∀ m, Group (H m)]
    (h5H : ∀ m, IsExponentFive (H m))
    (π : ∀ m : Fin 4, G →* H m)
    (T : ∀ m : Fin 4, Subgroup (H m))
    [∀ m, Infinite ↥(T m)] [∀ m, IsSimpleGroup ↥(T m)]
    (hsurj : ∀ target : (m : Fin 4) → ↥(T m), ∃ k ∈ K, ∀ m : Fin 4, π m k = (target m).1)
    (v : G)
    (hact : ∀ m : Fin 4, ∃ t₀ ∈ T m, ¬ Commute t₀ (π m v)) :
    ∃ x ∈ K, ∃ y ∈ K, Function.Injective (fun i : Fin 5 ↦ modifiedPentagon x y i v) := by
  classical
  -- Inductively refine the equivalence classes of `Fin 5` across `r = 0, 1, 2, 3, 4` coordinates:
  let prof : (r : ℕ) → (hr : r ≤ 4) → ((m : Fin 4) → ↥(T m)) → ((m : Fin 4) → ↥(T m)) →
      Fin 5 → ((m : Fin r) → H ⟨m.1, Nat.lt_of_lt_of_le m.2 hr⟩) :=
    fun r hr xs ys i m ↦
      let m4 : Fin 4 := ⟨m.1, Nat.lt_of_lt_of_le m.2 hr⟩
      modifiedPentagon (xs m4).1 (ys m4).1 i (π m4 v)
  have hrefine : ∀ (r : ℕ) (hr : r ≤ 4),
      ∃ xs ys : (m : Fin 4) → ↥(T m),
        r + 1 ≤ (Finset.univ.image (prof r hr xs ys)).card := by
    intro r
    induction r with
    | zero =>
      intro hr
      refine ⟨fun _ ↦ 1, fun _ ↦ 1, ?_⟩
      have hne : (Finset.univ.image (prof 0 hr (fun _ ↦ 1) (fun _ ↦ 1))).Nonempty :=
        Finset.Nonempty.image Finset.univ_nonempty _
      exact Finset.Nonempty.card_pos hne
    | succ r ih =>
      intro hr1
      have hr : r ≤ 4 := Nat.le_of_succ_le hr1
      obtain ⟨xs, ys, hcard⟩ := ih hr
      let Im_r := Finset.univ.image (prof r hr xs ys)
      have hIm_le : Im_r.card ≤ 5 := by
        calc Im_r.card ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_image_le
          _ = 5 := by simp
      by_cases h5_already : Im_r.card = 5
      · -- Already `5` distinct profiles on `< r`, so keeping `xs, ys` keeps `5` distinct profiles!
        refine ⟨xs, ys, ?_⟩
        let proj : ((m : Fin (r + 1)) → H ⟨m.1, Nat.lt_of_lt_of_le m.2 hr1⟩) →
            ((m : Fin r) → H ⟨m.1, Nat.lt_of_lt_of_le m.2 hr⟩) :=
          fun f m ↦ f ⟨m.1, Nat.lt_succ_of_lt m.2⟩
        have hproj_comp : proj ∘ prof (r + 1) hr1 xs ys = prof r hr xs ys := by
          funext i m; rfl
        have himg_eq : Im_r = (Finset.univ.image (prof (r + 1) hr1 xs ys)).image proj := by
          dsimp [Im_r]; rw [Finset.image_image, hproj_comp]
        have hle_next : Im_r.card ≤ (Finset.univ.image (prof (r + 1) hr1 xs ys)).card := by
          rw [himg_eq]; exact Finset.card_image_le
        omega
      · -- Since `Im_r.card < 5 = Finset.univ.card`, some `i₀ ≠ j₀` have the same `r`-profile!
        have hlt5 : Im_r.card < (Finset.univ : Finset (Fin 5)).card := by
          simp; omega
        have hnot_inj : ¬ Set.InjOn (prof r hr xs ys) ↑(Finset.univ : Finset (Fin 5)) := by
          intro hinj
          have heq := Finset.card_image_of_injOn hinj
          change Im_r.card = _ at heq
          omega
        rw [Set.InjOn] at hnot_inj
        push Not at hnot_inj
        obtain ⟨i₀, _, j₀, _, hprof_eq, hij₀⟩ := hnot_inj
        let m₀ : Fin 4 := ⟨r, hr1⟩
        obtain ⟨xr, hxr, yr, hyr, hsep⟩ :=
          single_input_external_coord_separation (h5H m₀) (T m₀) (π m₀ v) (hact m₀) i₀ j₀ hij₀
        let xs' : (m : Fin 4) → ↥(T m) :=
          fun m ↦ if hm : m = m₀ then hm ▸ ⟨xr, hxr⟩ else xs m
        let ys' : (m : Fin 4) → ↥(T m) :=
          fun m ↦ if hm : m = m₀ then hm ▸ ⟨yr, hyr⟩ else ys m
        refine ⟨xs', ys', ?_⟩
        let proj : ((m : Fin (r + 1)) → H ⟨m.1, Nat.lt_of_lt_of_le m.2 hr1⟩) →
            ((m : Fin r) → H ⟨m.1, Nat.lt_of_lt_of_le m.2 hr⟩) :=
          fun f m ↦ f ⟨m.1, Nat.lt_succ_of_lt m.2⟩
        have hproj_comp : proj ∘ prof (r + 1) hr1 xs' ys' = prof r hr xs ys := by
          funext i m
          let m4 : Fin 4 := ⟨m.1, Nat.lt_of_lt_of_le m.2 hr⟩
          have hne_m : m4 ≠ m₀ := by
            intro heq
            have hv := congrArg Fin.val heq
            dsimp [m4, m₀] at hv
            exact Nat.ne_of_lt m.2 hv
          have hxs_m : xs' m4 = xs m4 := by
            dsimp [xs']; split_ifs with hm
            · exact (hne_m hm).elim
            · rfl
          have hys_m : ys' m4 = ys m4 := by
            dsimp [ys']; split_ifs with hm
            · exact (hne_m hm).elim
            · rfl
          change modifiedPentagon (xs' m4).1 (ys' m4).1 i (π m4 v) =
            modifiedPentagon (xs m4).1 (ys m4).1 i (π m4 v)
          rw [hxs_m, hys_m]
        let Im_next := Finset.univ.image (prof (r + 1) hr1 xs' ys')
        have himg_eq : Im_r = Im_next.image proj := by
          dsimp [Im_r, Im_next]; rw [Finset.image_image, hproj_comp]
        -- `proj` collapses two distinct elements `prof (r+1) i₀ ≠ prof (r+1) j₀` of `Im_next`:
        have hnot_inj_proj : ¬ Set.InjOn proj ↑Im_next := by
          intro hinj
          have hi_mem : prof (r + 1) hr1 xs' ys' i₀ ∈ (↑Im_next : Set _) :=
            Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i₀))
          have hj_mem : prof (r + 1) hr1 xs' ys' j₀ ∈ (↑Im_next : Set _) :=
            Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ j₀))
          have hproj_ij : proj (prof (r + 1) hr1 xs' ys' i₀) =
              proj (prof (r + 1) hr1 xs' ys' j₀) := by
            change (proj ∘ prof (r + 1) hr1 xs' ys') i₀ = (proj ∘ prof (r + 1) hr1 xs' ys') j₀
            rw [hproj_comp]
            exact hprof_eq
          have heq_next := hinj hi_mem hj_mem hproj_ij
          have hcoord_r := congrFun heq_next ⟨r, Nat.lt_succ_self r⟩
          change modifiedPentagon (xs' m₀).1 (ys' m₀).1 i₀ (π m₀ v) =
            modifiedPentagon (xs' m₀).1 (ys' m₀).1 j₀ (π m₀ v) at hcoord_r
          have hxs0 : xs' m₀ = ⟨xr, hxr⟩ := by
            dsimp [xs']; split_ifs with hm
            · cases hm; rfl
            · exact (hm rfl).elim
          have hys0 : ys' m₀ = ⟨yr, hyr⟩ := by
            dsimp [ys']; split_ifs with hm
            · cases hm; rfl
            · exact (hm rfl).elim
          rw [hxs0, hys0] at hcoord_r
          exact hsep hcoord_r
        have hcard_lt : (Im_next.image proj).card < Im_next.card :=
          lt_of_le_of_ne Finset.card_image_le
            (fun h ↦ hnot_inj_proj (Finset.card_image_iff.mp h))
        rw [← himg_eq] at hcard_lt
        change r + 1 ≤ Im_r.card at hcard
        change r + 1 + 1 ≤ Im_next.card
        omega
  obtain ⟨xs, ys, hcard4⟩ := hrefine 4 le_rfl
  obtain ⟨x, hxK, hx_map⟩ := hsurj xs
  obtain ⟨y, hyK, hy_map⟩ := hsurj ys
  refine ⟨x, hxK, y, hyK, ?_⟩
  have hprof_map : ∀ i : Fin 5,
      prof 4 le_rfl xs ys i = fun m : Fin 4 ↦ π m (modifiedPentagon x y i v) := by
    intro i; funext m
    change modifiedPentagon (xs m).1 (ys m).1 i (π m v) = π m (modifiedPentagon x y i v)
    rw [← hx_map m, ← hy_map m]
    fin_cases i <;>
      (dsimp [modifiedPentagon, pentagonCell, pentagonConj, commPlus, paperConj]; simp)
  have hinj_prof : Function.Injective (prof 4 le_rfl xs ys) := by
    have hle5 : (Finset.univ.image (prof 4 le_rfl xs ys)).card ≤
        (Finset.univ : Finset (Fin 5)).card := Finset.card_image_le
    have hcard_eq : (Finset.univ.image (prof 4 le_rfl xs ys)).card =
        (Finset.univ : Finset (Fin 5)).card := by
      have h5 : (Finset.univ : Finset (Fin 5)).card = 5 := Fintype.card_fin 5
      omega
    have hinj_on := Finset.card_image_iff.mp hcard_eq
    intro i j hij
    exact hinj_on (Finset.mem_coe.mpr (Finset.mem_univ i))
      (Finset.mem_coe.mpr (Finset.mem_univ j)) hij
  intro i j hij
  dsimp only at hij
  apply hinj_prof
  rw [hprof_map i, hprof_map j, hij]

end SingleInputFormalization


end BurnsideFrontier
/-! ## Axiom Audit -/

#print axioms BurnsideFrontier.modifiedPentagon_diff_eq
#print axioms BurnsideFrontier.pentagonCell_shear_shift
#print axioms BurnsideFrontier.defect_step_one_of_step_d
#print axioms BurnsideFrontier.law_tuples_step_words_generate
#print axioms BurnsideFrontier.collision_action_W_normal
#print axioms BurnsideFrontier.collision_action_fixed_iff
#print axioms BurnsideFrontier.finite_normal_eq_commutator_top_eq_bot
#print axioms BurnsideFrontier.single_input_twelve_bases_finite_class
#print axioms BurnsideFrontier.single_input_eighteen_bases_finite_class
#print axioms BurnsideFrontier.simple_coord_orbit_centralizer_trivial
#print axioms BurnsideFrontier.single_input_external_coord_separation
#print axioms BurnsideFrontier.single_input_at_most_three_simple_coords
